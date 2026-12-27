import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8560172037099036901396) (lf 57349)) (node (lf 6509797401) (lf 12885450816) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 94568603549726) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 137998239137806) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3391869) (lf 140750776483888) (lf 1006739467)) (node (lf 11745468587) (lf 1008892088102420508) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 1008906383364194358) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15638257833) (lf 1130512369127571492) (lf 15638257833) (lf 15638257833))) (node (node (lf 7748434236364146507923) (lf 92369916755996) (lf 9076861042636729712710) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1008922874427998292) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 100067638165556) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 891820486613844036) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 819749701120606252) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973658265) (lf 9298122867041077215256) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 14227767368) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 140753998143606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1153040261929697302) (lf 1597579)) (node (lf 99517413531813) (lf 1135019269370642508) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7527136360068471586846) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 140747891392526) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121271134789636) (lf 98966986424372) (lf 7305793459875714990136) (lf 9887797121271134789636)) (node (lf 90673421238057828838834188) (lf 94569275457580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61029271330887) (lf 6641611587432091074604) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726061) (lf 1130512369261789222) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 10469269532) (lf 1153056759033544792) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 85772107743256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 117659824472116) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 140754334285892) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893717) (lf 11544059948) (lf 5972893717) (lf 5972893717)) (node (lf 1548443) (lf 1008898685977493532) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 15033172046) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 8560172032700990390284) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 8707836070477622345764) (lf 13221601413)) (node (lf 56628540203047) (lf 14362894422) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1008893184392675358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 1062934734143586324) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 1179715) (lf 9003074058645175894072) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 864786795630952494) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 11543314476) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 138001997414448) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 954849988058832926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 94568200896536) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 116560447045686) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007731) (lf 1130531064315183192) (lf 1007731) (lf 1007731))) (node (node (lf 221195) (lf 864790088998453300) (lf 221195) (lf 221195)) (node (lf 8389140541) (lf 105563585773596) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 1130484879725854732) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 9002686725987477143566) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 9076861025044543668262) (lf 10134610055)) (node (lf 8486322024707362447522) (lf 83572547977240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 94569274867756) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1130531059885998102) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 918823944382414872) (lf 8707908145663846449220) (lf 96217938911367)) (node (lf 167130062790700) (lf 918839886764146752) (lf 167130062790700) (lf 167130062790700)) (node (lf 134704738771155) (lf 864786791201767470) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 882806692436803640) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 100066832859171) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655861) (lf 7896071238244798824472) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 963875879145553984) (lf 6510288969) (lf 6510288969)) (node (lf 17249050849) (lf 140754334580840) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 138548935098396) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 1062934733606715404) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 9076842997451894620174) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 8707908119275567382548) (lf 77978150488493595035746308)) (node (lf 303139) (lf 117660831105096) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 8264925058224903012382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 891797947900542990) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3506557) (lf 1098997064119550000) (lf 13624254603)) (node (lf 15772016811) (lf 774706006990356510) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601103884) (lf 1008911880922333248) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960235) (lf 1130531060825522212) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801122323) (lf 878297595318222876) (lf 1153055658313941062) (lf 46732801122323)) (node (lf 93091568025198314593222676) (lf 1135030261064368224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 9298023803242437673012) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041811574325428) (lf 972885279906660420) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551489900690) (lf 878307491996762156) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864792845495992472) (lf 756691609286066204) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 15033172040) (lf 680011) (lf 680011)) (node (lf 3326217) (lf 8707529812508821061644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3375445) (lf 9076897045045469675542) (lf 1089541)) (node (lf 125906229469349) (lf 123151745400899) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 8265006123018195828766) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130485979774369812) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 10939924552) (lf 1153029269094957112) (lf 95118293049483)) (node (lf 130304812884133) (lf 11275468872) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423038629232654) (lf 7527082324569524437036) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980484301) (lf 1062940781927301158) (lf 16980484301) (lf 16980484301))) (node (node (lf 117108525703317) (lf 92369916772382) (lf 9076897090125446414440) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 7526983234382605828120) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 864791188845625398) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986683961) (lf 1130531063107223622) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462613) (lf 107214061240366) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 94568469331996) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 123159530176596) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 1153030365653811212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882795696851353733) (lf 3408225) (lf 1153056755543883812) (lf 882795696851353733)) (node (lf 88859811120685952352403462) (lf 15033720928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 9298113863140357341214) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 140754333892628) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 734173610880778264) (lf 9076897063737167347768) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 11678122030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 11543363628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958125) (lf 138004279394352) (lf 1958125) (lf 1958125))) (node (node (lf 30238247673875) (lf 1008913529518686238) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 6715425574329711493144) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 138550679928886) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1130537661385048152) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 954870335466537012) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 747682759690207244) (lf 16980386013) (lf 16980386013)) (node (lf 3309863) (lf 972855590743572494) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3244399) (lf 1153055656166457382) (lf 13355901063)) (node (lf 101716168335525) (lf 1134990678645768216) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286981) (lf 11544100908) (lf 5973286981) (lf 5973286981)) (node (lf 16577798375) (lf 1130534358420930582) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908614) (lf 954870333587488792) (lf 1153051260133146692) (lf 783713206245908614)) (node (lf 7717953587) (lf 1135012668878323776) (lf 7717953587) (lf 7717953587)) (node (lf 121510599237829) (lf 112161863598126) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 1130522266074546232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 112161461657676) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542169) (lf 1008889885857742872) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 7896161332227578953792) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157438144) (lf 1130537662727225452) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 855771350710796430) (lf 918839888039215168) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 819747501761806366) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1098955282677194764) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 9076897040647423164430) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1153051256911921172) (lf 1335429)) (node (lf 1400995) (lf 1597512) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 8264952079822667284510) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1130531059349127182) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 89620667826204) (lf 140753058463792) (lf 1155085)) (node (lf 26941055131685) (lf 864777999537930270) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 1008918477992099916) (lf 14832738501) (lf 14832738501)) (node (lf 9224444023324234301610) (lf 1130534359360454692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 864776894858919964) (lf 9076843038133824847960) (lf 46732801187861)) (node (lf 103916265447589) (lf 6346382606463792283672) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 7822338320538517733428) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1062957274601717828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 94568939372588) (lf 1253401) (lf 1253401)) (node (lf 499739) (lf 7526983236581629083676) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 9298113888429124780108) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 565253) (lf 3490133) (lf 891802890870849572) (lf 565253)) (node (lf 125905692565637) (lf 1597518) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 918821190637289502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 85222083657748) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 117660831580246) (lf 9076689898154307928120) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 138549740568700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679505) (lf 100067101294636) (lf 1679505) (lf 1679505)) (node (lf 9298226494919463764140) (lf 1130538757541249062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 810737553727979550) (lf 9076897092324469669996) (lf 99516339626117)) (node (lf 65424767508519) (lf 9297870665461944008728) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 105565330604086) (lf 135804116066455) (lf 135804116066455)) (node (lf 7047159865) (lf 1130534361642156102) (lf 7047159865) (lf 7047159865))) (node (node (lf 101165338640532) (lf 107214061289518) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 8264952078723155656732) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 138552827412566) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 9076770938758344933388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 319495) (lf 3539297) (lf 1153029267886997542) (lf 319495)) (node (lf 100616656707719) (lf 16913031292) (lf 100616656707719) (lf 100616656707719)) (node (lf 126458200121538) (lf 117658348077086) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892455) (lf 137998776008726) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863866925062) (lf 774708756306296856) (lf 8560181070686570725444) (lf 9961593105863866925062)) (node (lf 1071952929991475342) (lf 954862086713409588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 123156845821996) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248919785) (lf 138004682096688) (lf 17248919785) (lf 17248919785))) (node (node (lf 30238650327059) (lf 1135014319085289502) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 7822230218754297856024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 1135012667535720512) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050138345532) (lf 1130533264412213352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6241361933) (lf 1135006070465912884) (lf 6241361933) (lf 6241361933)) (node (lf 12953559213) (lf 10469621788) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 828747552983023628) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 9002839848374808018958) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899151877) (lf 3375481) (lf 1107986671322202160) (lf 4899151877)) (node (lf 101166412513444) (lf 774704907478728732) (lf 101166412513444) (lf 101166412513444)) (node (lf 5302214667) (lf 819754099502661684) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 1008913529116033048) (lf 8560262136579375169606) (lf 1204243)) (node (lf 12282388627) (lf 116557896908872) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 116559910174766) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 1071957876786708536) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 138551552704636) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 9298077831044803428376) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687700) (lf 8265105220901695832128) (lf 123159866687700) (lf 123159866687700)) (node (lf 3219847) (lf 1130538762238869612) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 11275583518) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 8707601874500905631764) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 9002893895968383074326) (lf 1335431)) (node (lf 55528894341157) (lf 1008918477656555596) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441906360) (lf 7822239229252087496734) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 11275624592) (lf 140753461166128) (lf 42334217805837)) (node (lf 59926672416781) (lf 954849992085504030) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 1135023665605214292) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 1130504672680280102) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 83418980840616371656237060) (lf 1008895937198424092) (lf 9076870059731589120088) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 702645109585575960) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 12080234548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 1130537660042870852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3825410071) (lf 1008900880973979692) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 123158993305676) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 972854491231944716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1107975676205858852) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 1135023667417153620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 9298077834343338311710) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 891797948303196180) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 138549405024380) (lf 9076770962947600744504) (lf 95118293049477)) (node (lf 1433647) (lf 94567664255020) (lf 1433647) (lf 1433647)) (node (lf 7718215763) (lf 105564659515436) (lf 7718215763) (lf 7718215763)) (node (lf 13503516619794991923246) (lf 138001057775664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 878307491057238046) (lf 1153055660998295662) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 6641602569237720039448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 8265060179407863906358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 1130538759688732742) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118759605084308) (lf 11678277678) (lf 118759605084308) (lf 118759605084308)) (node (lf 9224227824150015983770) (lf 864776895194464284) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 129752774959212) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 1153051256375050252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 9002983976757023670310) (lf 4764852231)) (node (lf 127005875364007) (lf 783709907710230552) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 783720904437121068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1130511268676403222) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 8707836088069808390212) (lf 87420906365063)) (node (lf 35737416622125) (lf 100065222393910) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974708232082422267924) (lf 98967723868206) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753462198504) (lf 135248185573424) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 47830836371463) (lf 94569275613228) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 7084369463003828371480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 7896125303430559924288) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131196) (lf 1130537662458789992) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990878240020267148) (lf 13087703092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 116558702215196) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 972862741059141644) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3244337) (lf 8707836058382994440206) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989885655072772) (lf 3539321) (lf 140750642249776) (lf 1188989885655072772)) (node (lf 127555698237606) (lf 85771571232796) (lf 127555698237606) (lf 127555698237606)) (node (lf 1679437) (lf 1135006073419169844) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1130504672546062372) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 10201096216) (lf 1153040265150922822) (lf 12013707411)) (node (lf 1482805) (lf 1179720) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 123156980039726) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1107986671658254392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532435) (lf 783720897659125804) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 7896161310237346398232) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866687640) (lf 123158187999296) (lf 123159866687640) (lf 123159866687640)) (node (lf 3482023) (lf 140754334629998) (lf 3482023) (lf 3482023))) (node (node (lf 4362330137) (lf 1135012667535679552) (lf 4362330137) (lf 4362330137)) (node (lf 12819292335) (lf 7822194193255813709854) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 738675560569667598) (lf 15101305049) (lf 15101305049)) (node (lf 3408193) (lf 1062930883168043028) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 8707754996888236507156) (lf 155653)) (node (lf 6510092317) (lf 13087801408) (lf 6510092317) (lf 6510092317)) (node (lf 4362592305) (lf 7084333437505344225310) (lf 4362592305) (lf 4362592305)) (node (lf 876647) (lf 882790748645785614) (lf 876647) (lf 876647))) (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 1044953867785797680) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 1134992877669023772) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 12215189558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638241449) (lf 972867689868099620) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 774708756574732316) (lf 1153051260267364422) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1135023663994601556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 7527136372163099492404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980596) (lf 1130512371275055172) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 819749694678155308) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288604825) (lf 117657945423896) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 1008923970718318664) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 140754334695542) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3359055) (lf 9076843001849941131286) (lf 1335443)) (node (lf 95119098552453) (lf 13690830915) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 864777995108745246) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 140747018821646) (lf 1990819) (lf 1990819))) (node (node (lf 86321394720907) (lf 98965710725172) (lf 7969876246530466807864) (lf 86321394720907)) (node (lf 95119232770189) (lf 95668787085358) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 7084333445201925619756) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 1130522264866586662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 10940022812) (lf 9076861061328427384936) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 6641539518842936737816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9298167918430513791028) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 972886381565771846) (lf 7986913337) (lf 7986913337))) (node (node (lf 466969) (lf 11543273516) (lf 466969) (lf 466969)) (node (lf 2056381) (lf 11275567132) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 16912449614) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 8707745985290935238668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 1153040262869221412) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1135030262339436640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276495052932) (lf 1134993975838097438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 1597584) (lf 9076861034940148318264) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 95667175882798) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 7822338316140471222316) (lf 14430134419) (lf 14430134419)) (node (lf 131407344877742) (lf 118757658394672) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309060) (lf 954870333990141982) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 6715398552731947221016) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 8265105215404137693238) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 1062968269717995608) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 918833290969448500) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 954848888547246108) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 698140415009931276) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 1153003977508569102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 1153051258119880742) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 918817896531591192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 918828893258481708) (lf 5973286983) (lf 5973286983)) (node (lf 7986798631) (lf 1062934734277804054) (lf 7986798631) (lf 7986798631))) (node (node (lf 711647915559436422) (lf 918817891968114712) (lf 9076843027138708570180) (lf 711647915559436422)) (node (lf 1466419) (lf 105562780581952) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 7822284274044454305838) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 1130511270958104632) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546408279781031942) (lf 100066833752118) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558553) (lf 8265006119719660945432) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287234073) (lf 1008911876090347584) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050817) (lf 1071986464089030764) (lf 17249050817) (lf 17249050817))) (node (node (lf 2080563215) (lf 12214362166) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808193998979228) (lf 774711505488019486) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054863) (lf 1130533258238197772) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 1153049057485979662) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 9076843000750429503508) (lf 1106053)) (node (lf 319523) (lf 123156241842248) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 95668115193886) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 1130512367651176462) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3539325) (lf 1108004263508508720) (lf 11476787339)) (node (lf 15771984011) (lf 783713206245113886) (lf 15771984011) (lf 15771984011)) (node (lf 13758980293) (lf 12886278208) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 1062939682415673380) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 1153056757825585222) (lf 29139004497941)) (node (lf 101716973740197) (lf 15033565280) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 105565196386356) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1130522266879852612) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 107213927022636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 6420178592157042720796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1007699) (lf 16912449608) (lf 1007699) (lf 1007699)) (node (lf 3391755) (lf 1153002877862707212) (lf 3391755) (lf 3391755)))) (node (node (node (lf 106501) (lf 3391829) (lf 1153055655092715542) (lf 106501)) (node (lf 125905424130181) (lf 138546787237955) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 9298023791147809767454) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 738675560972320788) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 13087408200) (lf 7969885253729721565240) (lf 112710479093899)) (node (lf 130303739076749) (lf 112161461502028) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 98967589650476) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484269) (lf 1130533259983028262) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190661) (lf 774708756708950046) (lf 1153055660595642472) (lf 99516071190661)) (node (lf 1499191) (lf 7822131139562495524888) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 7527136373262611120182) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852597337) (lf 1062958374113345606) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507029) (lf 918829986595848227) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 7084333436405832597532) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 138552693194836) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 8560262104693537964044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3440993) (lf 972868784883105830) (lf 1105927)) (node (lf 100617059377319) (lf 15033172035) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435608825863) (lf 116558836432926) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 711652308504789016) (lf 1153055657374416952) (lf 25840603750411)) (node (lf 131403384938639) (lf 864790094165835828) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 7896161321232462676012) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248936169) (lf 129752774836272) (lf 17248936169) (lf 17248936169))) (node (node (lf 30238650343447) (lf 1134993975837745182) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7084360455804573614104) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 954868679756546112) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347548) (lf 1130538760896692312) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 7896125283639350624284) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1130494775330652172) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 140747018207246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1153056755678101542) (lf 13356032135)) (node (lf 128104447402149) (lf 10201727000) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028805) (lf 819750800967778350) (lf 7047028805) (lf 7047028805)) (node (lf 15638257863) (lf 1130537656955863062) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 963859940656201752) (lf 1153052359644790852) (lf 783713206178758790)) (node (lf 12282405043) (lf 12886081600) (lf 12282405043) (lf 12282405043)) (node (lf 134705007239381) (lf 963865983540903982) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 1130531062167699512) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 112163273637964) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 10201137176) (lf 4362543157) (lf 4362543157)) (node (lf 119311441764505) (lf 8265096213702441074752) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 1108015258624950299) (lf 3162371) (lf 3162371))) (node (node (lf 999886538786652302) (lf 918839882200670272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 864783498035593246) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1098963530625744908) (lf 15101321375) (lf 15101321375)) (node (lf 3506487) (lf 1153056754067488782) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1153055654958497812) (lf 1597573)) (node (lf 1466531) (lf 112163272900684) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 9297969747952281223198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1062927584632987662) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932939) (lf 107212853870620) (lf 1071986461069115440) (lf 42333143932939)) (node (lf 59926403964965) (lf 86871082860574) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480325) (lf 13691584588) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 140754334023716) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122309) (lf 878307490923020316) (lf 1153049062452035672) (lf 46732801122309)) (node (lf 103916265447573) (lf 6641530511643681980440) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 8265060178308352278580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 1130533261996294212) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1677910037) (lf 107213927071788) (lf 1677910037) (lf 1677910037)) (node (lf 1007677) (lf 711654508266242076) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 116561923440716) (lf 1810643) (lf 1810643)) (node (lf 3260685) (lf 7969732107153134878732) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 972867685371478052) (lf 2483134469)) (node (lf 125906229436549) (lf 1008922871206674499) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 7822338308443889827870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 137998641790996) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 123154966773795) (lf 1153030368606601272) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 1376400) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843345) (lf 864785691690139692) (lf 1843345) (lf 1843345)) (node (lf 1957999) (lf 140754334040102) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 810734798842003486) (lf 1153055660864077932) (lf 117108525670533)) (node (lf 65424767508503) (lf 86871619387416) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 963870381587365942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862825560) (lf 1098987171132375110) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118757524684948) (lf 1008901984982138926) (lf 118757524684948) (lf 118757524684948)) (node (lf 1400987) (lf 98966515908636) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 138553498501216) (lf 6510321741) (lf 6510321741)) (node (lf 3178785) (lf 1153049057351761932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3162467) (lf 1153030367398641702) (lf 581639)) (node (lf 127005875314855) (lf 702645114417414168) (lf 127005875314855) (lf 127005875314855)) (node (lf 117661100425350) (lf 9298167906335885885470) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449944167) (lf 1130504671606538262) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105864873598982) (lf 878296495538143256) (lf 8707755023276515573828) (lf 9961593105864873598982)) (node (lf 1071961176664260750) (lf 1135006071808557108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 138550008840236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941737) (lf 134150821412912) (lf 1941737) (lf 1941737))) (node (node (lf 47830836371475) (lf 10940039198) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 8264952076524132401176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 12885491776) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 1071984265065775208) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 1135014320561684532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 7896161312436369653788) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 882790748511567884) (lf 16980353229) (lf 16980353229)) (node (lf 3359023) (lf 9076626824669780443150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 145137145528324) (lf 3408249) (lf 891820483057057840) (lf 145137145528324)) (node (lf 1044936279962468516) (lf 783712106733486108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 98967321378868) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 90170355744804) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 1134996726496591896) (lf 8707836089169320017990) (lf 1543675923)) (node (lf 16308953267) (lf 117657408553032) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 8265105211006091182126) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 1130534360702631992) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879239) (lf 1376419) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974313) (lf 112160387203096) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 9298122889031309770816) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 140754334613612) (lf 3293443) (lf 3293443))) (node (node (lf 2080612377) (lf 1008911876090257472) (lf 2080612377) (lf 2080612377)) (node (lf 12953575607) (lf 6641602572536254922782) (lf 12953575607) (lf 12953575607)) (node (lf 6510338137) (lf 140754333827084) (lf 6510338137) (lf 6510338137)) (node (lf 3522875) (lf 9002749779680795328532) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 8560181045397803286550) (lf 1597575)) (node (lf 10773132750418740527108) (lf 1008918473160097859) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997285959254020) (lf 13087604880) (lf 1108019656671526960) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 1008893187614048286) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1135030262674980960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 882796796832153638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657363) (lf 1008913529384468508) (lf 1153052360986968152) (lf 86321931657363)) (node (lf 134702591025301) (lf 7526974227183351070744) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 8265096207105371308084) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 1107993270875504708) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972893719) (lf 1008913530458210348) (lf 5972893719) (lf 5972893719)) (node (lf 1564861) (lf 86871887822876) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 138552156323916) (lf 1827027) (lf 1827027)) (node (lf 3195157) (lf 140746883989516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 140748494602276) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 14227767363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 112160789856286) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1130522263658627092) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 138548129792067) (lf 1153040264211398712) (lf 112710479093893)) (node (lf 26941189349415) (lf 954857688666898476) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430150867) (lf 918828887084433452) (lf 14430150867) (lf 14430150867)) (node (lf 1648378493627121710) (lf 107762541953072) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 7822122132367603810436) (lf 107212987498526) (lf 1153056760509939822) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 774702703623634968) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 112162400469046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 140750777180230) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269787) (lf 11677491246) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7527136358968959959068) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 130852286586990) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 1153055654421626892) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 9076770953051996094502) (lf 2617434119)) (node (lf 127005338427527) (lf 810731505474502680) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 810742502201393196) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 891797948437413910) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387271) (lf 864774695835664408) (lf 9002983993249698086980) (lf 96216999387271)) (node (lf 1369129474381430828) (lf 1008906381753581622) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 8264961095818015064110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 138005219033136) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 107213927809068) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 8264961083723387158552) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 8265060184905422045248) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 1108013062084804712) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873428) (lf 918834384642531382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091061) (lf 8265105201110486532124) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1130522263121756172) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 8781623034677966864398) (lf 3309873) (lf 3309873)))) (node (node (node (lf 145140366901254) (lf 3187075) (lf 972886377069330480) (lf 145140366901254)) (node (lf 127555698237604) (lf 918820095554846748) (lf 127555698237604) (lf 127555698237604)) (node (lf 59928551710789) (lf 12080971828) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 13087473688) (lf 8707908146763358076998) (lf 14161191059)) (node (lf 29140480991253) (lf 13691387980) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 138550143057966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 1130538758749208632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107875993) (lf 8265096191712208519192) (lf 101717107875993) (lf 101717107875993)) (node (lf 123159866671256) (lf 138551351017536) (lf 123159866671256) (lf 123159866671256)) (node (lf 3514795) (lf 1108019659154571380) (lf 3514795) (lf 3514795))) (node (node (lf 6509813785) (lf 1135014321366990912) (lf 6509813785) (lf 6509813785)) (node (lf 12819292319) (lf 7895981169550786134046) (lf 12819292319) (lf 12819292319)) (node (lf 17248821469) (lf 1130493675953225742) (lf 17248821469) (lf 17248821469)) (node (lf 3440961) (lf 140747420860436) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 8707836061681529323540) (lf 90119)) (node (lf 6510092313) (lf 112163272884296) (lf 6510092313) (lf 6510092313)) (node (lf 4362575921) (lf 783713201815928862) (lf 4362575921) (lf 4362575921)) (node (lf 843843) (lf 882783600545136654) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3441021) (lf 1062968266563715120) (lf 9597722763)) (node (lf 15772000427) (lf 10470162460) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 105564391145536) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108541542568) (lf 1130522264732368932) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944596496403) (lf 878296495806578716) (lf 1153052359779008582) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 14228258900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 7822284277342989189172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513849524) (lf 972885277557686299) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084382990303170461848) (lf 123155503644696) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778323) (lf 14362001480) (lf 778323) (lf 778323)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1153049058022850582) (lf 1597587)) (node (lf 125905692598437) (lf 13691805772) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 140754333843470) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 107214464483380) (lf 8560172056890246201400) (lf 95117487743115)) (node (lf 130303739125925) (lf 98967321968692) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 7527055302971760164908) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 1044926383417786406) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321931657349) (lf 10469531676) (lf 1153051262549065832) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7084261376612771282968) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 123157382692916) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 1130522267014070342) (lf 7986815065) (lf 7986815065))) (node (node (lf 729113) (lf 13087637548) (lf 729113) (lf 729113)) (node (lf 1564851) (lf 6641602571436743295004) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1153029266142167052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9076861023945032040484) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1135030259721961539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 10603839518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 734172511369134104) (lf 9003083065844430651448) (lf 7527046286980775231620)) (node (lf 34637770711055) (lf 954858788178526254) (lf 34637770711055) (lf 34637770711055)) (node (lf 8929188018558074372242) (lf 9298077842039919706156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040960233) (lf 138003205521456) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 7895990173451506008088) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 117659958689846) (lf 5973401685) (lf 5973401685)) (node (lf 2056435) (lf 1130533263338471512) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 918833285130903604) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 1008892084880998428) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 738675560435449868) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 7969741115451901263886) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 1153052357631524902) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 83572548026392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 94569274916908) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 1130533258909286422) (lf 6912794663) (lf 6912794663))) (node (node (lf 783705509597364358) (lf 918841536568459288) (lf 1153049061109858372) (lf 783705509597364358)) (node (lf 3691421747) (lf 954868683783176256) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 105564793733166) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 891813891691561016) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 105564391891008) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 105563317338136) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 1135012667535769664) (lf 6510288921) (lf 6510288921)) (node (lf 141304224555201) (lf 1130534364192292972) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 86441664369572064459407374) (lf 13087719478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 783718704742776862) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1071941932861472780) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 9076861011850404134926) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 9003074038853966594068) (lf 1138821)) (node (lf 1351843) (lf 138551552344136) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 7084360459103108497438) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 972862741193359374) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3383707) (lf 140751984590896) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 810734804009386014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 123156577386568) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 1130533259848810532) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 8707908156658962727000) (lf 46731190542357)) (node (lf 101716973740181) (lf 16912613500) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1008905279020531764) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 1044942876092203076) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 918828892922937388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495894168) (lf 7084261378811794538524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679963) (lf 1008918473160114252) (lf 679963) (lf 679963)) (node (lf 3178765) (lf 738667307924226060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 172037) (lf 3424597) (lf 1153056754604359702) (lf 172037)) (node (lf 99517413499013) (lf 138551552344142) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 105563719991326) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 747682760227078164) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 112159850332227) (lf 8560181064089500958776) (lf 86321394720901)) (node (lf 846771849111306380) (lf 116559508013140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843405) (lf 7527091331768779194412) (lf 1843405) (lf 1843405)) (node (lf 15906480301) (lf 1071947981182058534) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235077) (lf 774706001822973982) (lf 1153056760107286632) (lf 117108257235077)) (node (lf 31339772796951) (lf 7895918115857467949080) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 864791189248278582) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597305) (lf 1130533262130511942) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 918829986596020270) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 95667980976156) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 9298167937122211463254) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 8707836057283482812428) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122887) (lf 3490145) (lf 140748628820006) (lf 122887)) (node (lf 96218610196615) (lf 15033983072) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 8265105202209998159902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1130494776001740822) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 1153056756886061112) (lf 43433863667727)) (node (lf 855780147877691534) (lf 98965710766132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 116559775957036) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958121) (lf 138004547862576) (lf 1958121) (lf 1958121))) (node (node (lf 47830836387863) (lf 1134996726899245086) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 7527082313574408159256) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 963875879145504832) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 140754334449752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1946329101) (lf 1008905279020490804) (lf 1946329101) (lf 1946329101)) (node (lf 8389107741) (lf 8265060165114212745244) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 85221546786828) (lf 14832804045) (lf 14832804045)) (node (lf 3440941) (lf 7969822180245194080270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 891803995751956615) (lf 3482023) (lf 972878680487821360) (lf 891803995751956615)) (node (lf 128105521160359) (lf 711654512695427100) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047159881) (lf 95668786495534) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 1130538756467507222) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956877) (lf 963877532842246168) (lf 1153055658179723332) (lf 9731956877)) (node (lf 12148170899) (lf 112159850332232) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1008901980485697582) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566549) (lf 1062950677531951160) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985504407) (lf 123156577935456) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 7822338305145354944536) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 9298113881832055013440) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 1108015261108060268) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 918841539252813888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 1008898686111711262) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1130537656284774412) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 8707538824106122330132) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1153056754470141972) (lf 1138823)) (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 98966650126366) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887))) (node (node (lf 42334217674763) (lf 86871082819614) (lf 1108015258624950320) (lf 42334217674763)) (node (lf 26941055082509) (lf 918821195066474526) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931085) (lf 123156577386574) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478765) (lf 91269867372582) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83418980840616371656237074) (lf 918841536836894748) (lf 8781713147352444665944) (lf 83418980840616371656237074)) (node (lf 134702859493557) (lf 6715317487938654404632) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 112162266251316) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259766) (lf 1071964473856475204) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677910037) (lf 954857684640227372) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 7822131141761518780444) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 8707601870102859120652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 1044925280483147812) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 1135023665269669972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 7896125284738862252062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 882790749048438804) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 123156242235488) (lf 8560262128882793775160) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 783720902826508332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034056848) (lf 7896071249239915102252) (lf 15034056848) (lf 15034056848)) (node (lf 61030076637231) (lf 101165472088112) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 1153056760375722092) (lf 117110136348821)) (node (lf 65424633258007) (lf 92369177870360) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 1008906378532159542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862694456) (lf 1130537660177088582) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850667668) (lf 1008901980485607470) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 7527091322972686172188) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 85221547401228) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 9003074034455920082956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 8707836071577133973542) (lf 1543626759)) (node (lf 127004935774343) (lf 711652313672171544) (lf 127004935774343) (lf 127004935774343)) (node (lf 126457193447558) (lf 123155906297886) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986815079) (lf 882790749182656534) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 1153030369411907652) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 12080775220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 7527082325669036064814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2105581) (lf 138005084799024) (lf 2105581) (lf 2105581))) (node (node (lf 47832446984211) (lf 10603749406) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 9297969744653746339864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 918839882334961728) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 1130534363923857512) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 8265096193911231774748) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1130511268005314572) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 1153030365788028942) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989885655072772) (lf 3424633) (lf 972885277557686320) (lf 1188989885655072772)) (node (lf 127554691580068) (lf 810733704497758236) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772246155) (lf 954862088324022324) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 137999715532836) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422740499) (lf 1135014318682636312) (lf 9002983994349209714758) (lf 3422740499)) (node (lf 16308920467) (lf 123154966773832) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 9298122879135705120814) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 1098979472403497016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 783720896249823267) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 963853888912998424) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905638552) (lf 117660629778496) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 1130537662861443182) (lf 3350935) (lf 3350935))) (node (node (lf 4362330141) (lf 1008913531800387648) (lf 4362330141) (lf 4362330141)) (node (lf 12953575599) (lf 7084324430306089467934) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 698139315632504846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 1153011674492731412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 8707836062781040951318) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1008918479804039244) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 100066161770526) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130538755930636302) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474035109892) (lf 94567664214060) (lf 140753863868464) (lf 9887797112474035109892)) (node (lf 90671650296583557193433100) (lf 1134993977180651550) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197556295) (lf 15033761888) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429720636300764741676) (lf 1130511269750145062) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516071190675) (lf 1134996726765027356) (lf 9076897081329353392216) (lf 99516071190675)) (node (lf 134702322458773) (lf 7895909108658213191704) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 116560312827956) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 1130538759554515012) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 204821) (lf 1135001675037114412) (lf 204821) (lf 204821)) (node (lf 1548467) (lf 783718704608559132) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 14227767374) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 1153022669072302092) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 8707755005684329529380) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 14228676692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 954849988058923038) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 138551552508028) (lf 9003056044246666379320) (lf 112711552966797)) (node (lf 26941189316623) (lf 1008900884195442732) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 954857684640268332) (lf 16309199059) (lf 16309199059)) (node (lf 1648378493358686254) (lf 138001863180336) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7822230220957885309074) (lf 918821190502998046) (lf 1153056760912593012) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 7527046284777389129752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1008906378532208694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 140754334302278) (lf 2056315) (lf 2056315))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7896071240443822080028) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 698136016963354636) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 666610813397794830) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 1153040263003439142) (lf 4764917767)) (node (lf 127005875298439) (lf 819738704729260056) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 819749701456150572) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130522263792844822) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938927759) (lf 878307490654584856) (lf 9076770969544670511172) (lf 96217938927759)) (node (lf 167129056133164) (lf 12214992950) (lf 167129056133164) (lf 167129056133164)) (node (lf 102762974726248130400518164) (lf 100067235512366) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 17181138992) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984199) (lf 95668787241006) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 100065759117336) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 9298077853035035983936) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445872513899808129212) (lf 1130538761970434152) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 954863182198366262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 117658213859356) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1044920335097200652) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 9076770939857856561166) (lf 3375413) (lf 3375413)))) (node (node (node (lf 145140366901252) (lf 3219847) (lf 1044943972181000240) (lf 145140366901252)) (node (lf 1400875) (lf 85771571281948) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 100066833006646) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 1130511269615927332) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 734173611149213724) (lf 9076843028238220197958) (lf 12013723795)) (node (lf 31339638464533) (lf 123154966773838) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 7084369478396991160372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 140754334187576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703145) (lf 9298113859841822457880) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 954875276826345544) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 1130538762775740532) (lf 3547567) (lf 3547567))) (node (node (lf 6510092319) (lf 12885426211) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 8264916051025648255006) (lf 12819226783) (lf 12819226783)) (node (lf 17248821465) (lf 747682759824424974) (lf 17248821465) (lf 17248821465)) (node (lf 3506497) (lf 7231952420594004721684) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 9002983966861419020308) (lf 155655)) (node (lf 1297089473536049180) (lf 116561319460936) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362543153) (lf 7822203200455068467230) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 1130511268139532302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3473789) (lf 1071975465952673840) (lf 11476770955)) (node (lf 11745452171) (lf 92369581113374) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 918839888374759488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1044925283906158628) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 783715955829489692) (lf 9076897071433748742214) (lf 29139004465171)) (node (lf 93091568025196665124454420) (lf 14362476630) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 1103514964915290292) (lf 972885282054144068) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 864785690951942188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992488) (lf 138548666662936) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778315) (lf 1135030259721961544) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 9076861016248450646038) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 117653516173379) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 7896071241543333707806) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 698140415546802196) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 105564056191040) (lf 9002893914660080746552) (lf 112709673787531)) (node (lf 103915460010125) (lf 105564391735360) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 810742495758942252) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906676909) (lf 1130531060959739942) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 13087506460) (lf 1153052362060709992) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 711652308840333336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 138550545711156) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 1044943975603830854) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155865) (lf 864786796906020910) (lf 5973155865) (lf 5973155865)) (node (lf 1564843) (lf 7527046286976412385308) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 9298167936022699835476) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 8707754992490189996044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 1153055656032239652) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 7896161313535881281566) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130538756333289492) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 878287699444989976) (lf 1153052358839484472) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 1008901983707070510) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 112161729380396) (lf 1744981) (lf 1744981)) (node (lf 17248936173) (lf 127553751547952) (lf 17248936173) (lf 17248936173))) (node (node (lf 17044108140563) (lf 1008893184392585246) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 95667712540696) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 123157516910646) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 1130534362850115672) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 954862087988478004) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 10469572636) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 1153012773601722382) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3162479) (lf 9076897053841562697766) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 954846693550620696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1008900885806055468) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 1071941933532561430) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 954852741401444376) (lf 9076861041537218084932) (lf 783713206245908618)) (node (lf 3557187603) (lf 1008911879311720512) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 11677532206) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 1130512370469748792) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834835) (lf 13087604808) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 963853888912949272) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 12885540928) (lf 5973286937) (lf 5973286937)) (node (lf 17248821441) (lf 1099008061853302892) (lf 17248821441) (lf 17248821441))) (node (node (lf 105014031999119) (lf 107215269199936) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592311) (lf 810740302507048990) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1130534357749841932) (lf 6375989279) (lf 6375989279)) (node (lf 3359031) (lf 1153052356020912142) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 9076861015148939018260) (lf 1204357)) (node (lf 1368227) (lf 1335368) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 7527082316872943042590) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 107212585435160) (lf 1099005860212703280) (lf 7453250302387237781643)) (node (lf 1417261) (lf 819742003264143390) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1376328) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1071946881670430756) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 864780749122306076) (lf 9003056061838852423768) (lf 46732801155093)) (node (lf 134702591025331) (lf 5829873772398985314328) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 12080185396) (lf 47834326425623) (lf 47834326425623)) (node (lf 65427854778423) (lf 1130531062973005892) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 7896026205551422750854) (lf 918841537910636588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845361676440) (lf 711654507863588892) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 104576584825608356753915930) (lf 13690847308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 303109) (lf 3473749) (lf 882795691481890852) (lf 303109)) (node (lf 125906229502117) (lf 639043) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 10603790366) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1130494775867523092) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 116557896908867) (lf 9002902921859335503928) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 123156577779808) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101173905) (lf 8264961094718503436332) (lf 15101173905) (lf 15101173905)) (node (lf 139104127590573) (lf 1130537658029604902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 878296495940796446) (lf 9076870070726705397868) (lf 117110136316053)) (node (lf 31339772698647) (lf 8264852997332330070040) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 8265006136212335362102) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852466233) (lf 1071965573368102982) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 918841538044854318) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 810733699665920028) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 9002983962463372509196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3514795) (lf 9002839861568947552294) (lf 188423)) (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 9298122870339612098590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 85222217875478) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448981879698046982) (lf 92369916723224) (lf 7969885260326791331908) (lf 9961448981879698046982)) (node (lf 1071961176664260774) (lf 98965710815284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 117659287601196) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105583) (lf 130852286480432) (lf 2105583) (lf 2105583))) (node (node (lf 47832447000599) (lf 1134993975838007326) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 810731501045317656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1008911876090298432) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 1062977065811017832) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4093878285) (lf 1135006073083625524) (lf 4093878285) (lf 4093878285)) (node (lf 12953559221) (lf 112160655638556) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 137998104920076) (lf 16980353237) (lf 16980353237)) (node (lf 3457325) (lf 8560117990604973473806) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899151879) (lf 3252619) (lf 1098979471933243440) (lf 4899151879)) (node (lf 128105521160357) (lf 92369446895644) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 1008901985317683246) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 140754333909014) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948684) (lf 1008895936929988632) (lf 1153056757691367492) (lf 9731948684)) (node (lf 16308936883) (lf 9664315464) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 11677581358) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 1130533261190987832) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 138549740724348) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 7896125281440327368728) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493337) (lf 116561118134336) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195139) (lf 1108015258960576620) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 954868679756505152) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 1134999475678314526) (lf 4228309023) (lf 4228309023)) (node (lf 123160269340830) (lf 1107970729880502284) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359035) (lf 738671705970737172) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 7305793441184017317910) (lf 1204359)) (node (lf 29140078338053) (lf 954875284275494988) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922744) (lf 7084369466302363254814) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 1130533258372415502) (lf 1892547) (lf 1892547))) (node (node (lf 42334217674757) (lf 107212988088350) (lf 140753326932016) (lf 42334217674757)) (node (lf 59926672416805) (lf 86871082909726) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480269) (lf 1008922876038611028) (lf 15906480269) (lf 15906480269)) (node (lf 59930564993069) (lf 137999849750566) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83418980840614172431630340) (lf 107212853329948) (lf 9076861052532334362712) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 7084252369413516525592) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1008905279020580916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928128694) (lf 1130534361507938372) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 204823) (lf 1008900885470511148) (lf 204823) (lf 204823)) (node (lf 1007667) (lf 7895918118056491204636) (lf 1007667) (lf 1007667)) (node (lf 2056413) (lf 117661435084876) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 891789696731316236) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 1098968476816900132) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 1135023662652096579) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 8265060166213724373022) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 123154966773827) (lf 9002983986652628320312) (lf 112711552868493)) (node (lf 1062952877763625100) (lf 864785696119324716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 8265006130714777223212) (lf 5839167571) (lf 5839167571)) (node (lf 61029808201775) (lf 101163324604464) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117110136283269) (lf 864780749256523806) (lf 9076897093423981297774) (lf 117110136283269)) (node (lf 65424633159703) (lf 11275534360) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 12214403126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872483031964266987576) (lf 1107994370387132486) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 118759605084310) (lf 1135014320159031342) (lf 118759605084310) (lf 118759605084310)) (node (lf 2056347) (lf 100066027552796) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 16844718107) (lf 6510321693) (lf 6510321693)) (node (lf 3195173) (lf 9076861010750892507148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 8781623047872106397734) (lf 2617368583)) (node (lf 100617059360903) (lf 774702708455473176) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 138549069316126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 882787998591647766) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 819744752580083736) (lf 8560262135479863541828) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 864791193677463606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 8264952088618760306734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105577) (lf 135250333057072) (lf 2105577) (lf 2105577))) (node (node (lf 30238650327047) (lf 13087522846) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651826838) (lf 98966247473176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 7822338327135587500096) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131228) (lf 1099005862830047336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 846763051944411276) (lf 12080144436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 9298113862040845713436) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 891797947766325260) (lf 16980353181) (lf 16980353181)) (node (lf 3211569) (lf 8560262105793049591822) (lf 3211569) (lf 3211569)))) (node (node (node (lf 145140366753796) (lf 3449251) (lf 1044942872669356080) (lf 145140366753796)) (node (lf 1044936279962468516) (lf 864776900026302492) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 1008905283852566580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 828752501791981604) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 10939990040) (lf 9076770970644182138950) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 138548129792072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 117659421818926) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1130537659237564472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719529) (lf 10201186328) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311374647448) (lf 9298167925027583557696) (lf 119311374647448) (lf 119311374647448)) (node (lf 3449251) (lf 1130538762373087342) (lf 3449251) (lf 3449251))) (node (node (lf 6509813789) (lf 1135012670153392192) (lf 6509813789) (lf 6509813789)) (node (lf 12953575583) (lf 7527046288075924013086) (lf 12953575583) (lf 12953575583)) (node (lf 15101321433) (lf 698140415144149006) (lf 15101321433) (lf 15101321433)) (node (lf 3375425) (lf 828743699055116308) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 9076770944255903072278) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1135019264605519939) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 864777994706092062) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 140747018035214) (lf 1925283) (lf 1925283))) (node (node (lf 9887797121270128132100) (lf 107213927612460) (lf 140753998102576) (lf 9887797121270128132100)) (node (lf 90673421238059478307651596) (lf 10604380190) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 16912810108) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484331) (lf 891803996086911014) (lf 16980484331) (lf 16980484331))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 1153055659521900632) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 8264843990133075312664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 8265105214304626065460) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913385) (lf 140750642962500) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410069) (lf 1135001672419401772) (lf 3825410069) (lf 3825410069)) (node (lf 1548459) (lf 864783497901375516) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 14362001486) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 7969876222341210996748) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 1153030367264423972) (lf 11074117765)) (node (lf 1368103) (lf 14362001475) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 963857187447881758) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241477) (lf 1130531059751780372) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 1335440) (lf 9076843020541638803512) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 11543904300) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 1008900880974020652) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 108862053597232) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230218758660702340) (lf 918841536971112478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 7895981166252251250712) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 12214452278) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1044953871208480856) (lf 1024123) (lf 1024123))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8265006121918684200988) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 698139315498287116) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 7969669057857863204878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 1153049059096592422) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 864774701003046936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 864785697729937452) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 1044920335768289302) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 83567716098072) (lf 1153040265016705092) (lf 96217938911371)) (node (lf 167130062790702) (lf 105562780532800) (lf 167130062790702) (lf 167130062790702)) (node (lf 119311307530437) (lf 7527136368864564609070) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 17181925424) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517438318590189256710) (lf 98967322124340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 864774696171208728) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 112163071557696) (lf 5973385241) (lf 5973385241)) (node (lf 9335178535360133824700) (lf 140753058881640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414155484147122316) (lf 1008906383028650038) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 123155772080156) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1130531059214909452) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 1153040261392826382) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1062958370958917680) (lf 1138699)) (node (lf 3154485291) (lf 954848892573876252) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 963870387090407478) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1621353597059760200) (lf 891802896575283236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 1153049061244076102) (lf 14161207443)) (node (lf 64325255864357) (lf 1179726) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 8264961099116549947444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 891820488761327684) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 810742495423397932) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 116558433779736) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 1008922871206674504) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 140754334679156) (lf 3178761) (lf 3178761))) (node (node (lf 4362313753) (lf 12886237248) (lf 4362313753) (lf 4362313753)) (node (lf 864796144030826654) (lf 9297933719155262193694) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 85221681004558) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 7305739396888977145876) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p30231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x110a8f5c20b0cca091a3c5c66d23d5020e3c58082a433082c0cc832f243201ea948c2bd04894a3e15c80eaa51b204c93e8244a51710743308509089d4a262838716a50f002c00d864909de110a942c80d033221ec3bf8078a50713c409d5281a35e203a93fc4f3063604fa93ec8450f91148630d86c28a3b148428e85ac8a770afc12244cb883618d426584348a7314e42cd853aa4f701ac8e45279897614da93bc6dd0c92189293ac4cd0869455e2119156a4cf0cdc93352738cc21444227478790ba01e41abc8450f0d0d561aa83a506ad49c631e8684a4cf082c933526f84160af4122926d819e49ae3e2879990de1e62934c00f00160612933c65900b6091a228c42508a149960b087c724c721ac3d0432980ca1152192c329073a0c928d6c06b235949860b785ed0a6d497e09485d109fd063629184508313063400b81888e13083401f82348e0b1c243068704a4bb221c3e7c86d0f9d496e37786f11ad949660ec80f722c50b2613f82c8a4af193411e525589ce16b2929c6dd0e05494636e83458c921c0a0f7c3a1073617ac0f74343868a0d0c1dc524f87f20d3a42fc7f510bd0876104803305360872926c0f7027d492e04280c0a49303dc04280268e371d0c3b447178e2e185438d5179838a45e42d6523f824648fa133c67704cd491e1fa91bca48b0e9c15747f3873220043f952438e1a2d72920c4230c9211142e884f9228148fe2e89140a47b1c54389834d0a6907760e181dca477021405f52398392070c05f5237897a1ba291ac08501c548ce1088283004d48260299208a463452c1c18138a45f0cc4123522d87ea103a915c0190c4948a620e844ca44f108c220800d08ed4896912872d0e5642e2912d0c90e624472911c41d00be113a910c2eb077142d639187212169487e1d083b305594876022813aa437082c0cb833700e64866123921781d21dfa07fc0ff0a3a131290ac3a10b59484e0ce8a52a423484456986ed15a1484637786f11605483e03b87b78f6e483643e87808fb321bc3ec520b8cfe091407488588fab21ec3ea5209883a1134903c077240b203443d877ea4071c7c76d520185020b328ffc4d323fb2214416c877105947ee31287450dc616b28fcc3e9081121d644287350eef1ddc43a51f78b6a1d2a8fac41b086547ce43d880c98fb0cc463e4b8f8412087258ccbb9171e07e458c474d8e7e1d328b2d16515bd1d2e39f874a9c4f06740cb8e26a2b31d1436f85ac818f11bc2d984808187030c00680c68df30fec8ac46f58df21bd4312475d87961a6c3a84489909a213c3fe41ed838a07b2241c4830b02122220cc5b10aaa17d20a1c5d30eb904f609e800f0285105e20c839b082d1dc6022843e8edf00243b8876ea3e31a3423b51ef81121234060445980d21094298867508b147b631f843ca3d7083c1a3826d04c947a6317821ca3cf10948eb44f589e615d222bc52308ad139627284f50b5947961a687189fc30bcc1dc4fd7884a19ac22b4fd3808a04fa7e7c0f703153f367e68fe11fba1cc47e94fcd9f9e3f5c3938fcc9f9f1ca43928fce88a7109422951e3884608340238026a3c30a04156479b90fa1e6a433c87b10cd477e70d8e190b5947763268047088120264228808a3b721f43db47198dba1c62229c52508a5476633591d0a3af149422b51d581f20ee23dfc0f700860c7409f47758eea1efa047c1c9011d474e2128452a3a3109422a51cf8ce2473633c82cea39310948e451cb8446009a8e4c67908a9471e33b8264a38b083c13351c381ee06123d4c5cb0f5147061ee81daa37f04cc0918026825b047c0968026a37b0a0416941db8ba2076a8ddc42508b146e6212867908b146960e191a4a36f083c33c8266a36b0f4c20a51b3900e1e464378790a3470f5420a48638386468a411c88d10451e76435879c8fcb21bc431477d8efa1f928d8c7430eb946be43e8804a35b19e4132483590c621bc4034827911a20d23bcc779104d1f2e44187caa357220442451a9906a223443f51a78eee20e28d0c1c3234146962ea91a387a6077205ec5d501791e9e3f088770f4d46862eb91a08e77201443e885a8e671cec1988732a3430f840ee519f8dde0f1c3a7519d8fc221dc442519b85020b3a8ccc6090e29465e3bd8888a32b19bc38a519387a2103a8c1c3c5230546461c1840ea31f0dfc8a4518d86b20eb416b518b817607728c4c21104260ee28c3c281056546160ba81b2a2bb1cfc8ae51838e7e170c377874ea3030f9c8b047a591061e928bfd169081145f611083d7055945ee07081eea2f303fc0f651778ff21f7e44187dea2eb109c21485aca2e7151425b84d6a2e312dc28b516f85d645b614083d7077145ae39f836b0dde10243a6916991021fe28b3c3d9024e45028b2ca6103fe29e28b1c1dd03b20f6409f516185ca0cf28afc37b036d45762e1874ea2b704bc0dc5159838a05b40f651578c92110a429c7b501d321ec3e040e781ce005407447ff8efa1ffa3b6c76d10a6181a8aac171036d1f4e44687d2a2a703dc0135151838a07ba8a7c4bb09fd220644188808f5b22343d6514d81220aca8a5c37d22930f3c207514787ae0aba8a2c60710b221ec42940bd838602f43d4c3dd03b91dee3bd87a8a287186c30583e10bae45040ed875f024e1c1a0edc1c30252076a8a0c1c303b544fe34883b30b59) (ReplayFast.packedGroup 6 0x4ca630491d0a64f05a40805325a3b6216c33f4a71839a29c2991c4cd25b94c86873863f11054c7e336864104ca098c11d84cf04714c76326823aa6370f442079319874e0aca98bc64d04711eee3ce87baa62b17f489a5313824e0f642ea9140a6231e043bf91db01d2087c5c78245048e0f0c17d827f07da0e643f4833ca60f00e498352a98cca017c07492a9048913b616586732389138e27684e2a5b3017496c51e58cee4792408c379081d016602c92c105822042987c2eb063d4c3633b8262a6170a2431240d389f2111202ac05501a54c261fb8414a36718c404080350532027c8d991f481a7078c0695307899a10c2982c5c90ead4c0e1cf81dca573016c95c486d8b8a13f2344c68910d94c0631a92dca5ff18b422652fd87360d6297dc63f0881486e15e921aa5f319a434252f787a6450297ac3f703d14bce1768100a5e319a494a52ef841e19cc132802725db0bc408052eb8baa0762940d281089d4b5e2f581eaa2af13e48ab447388e6023a953ce7f1d0216b28c6c3f923194a8e93f862d0072216c8d792dc96cf152c2b28b66a51b1964122527f8c5a19fa935c057057a091493580d2a4ef191422052738146009a937c767082d49662f59150a47b172c0ec521b81a249ac12251e98b8a140a597cb63165e07d458f519f8cee48f28c5c04f2435460602b926ea2f7070c92c51638386458a226c6590899450e314867ea27f197494650b58e8e44fa446c7472285220e21192a290fb06bc93f487b809a4b5a43bc051252121b6211927690af017c953484f883a49ca426c71f2169211610491e88ebb1cfc3ae48438baa462a3a9c73f0ea5086e104821a843f082410f41d3837a074a218c41b086110de20d843690830d748c041e5837e0792124c20b0491090e1058242889f107422742458416091241fc3fd22f5200639f919e8e9f1cfc3a747518e7e1d423f6c8010fd91eae40087aa8fe3213c3f84831909e213240fc84f10611fd6427881e8f131fd43c44773908a1dca409c84510252076436881c8fc321dc3f0476b91061daa1ccc8830731020e44180829033220c40c483b911a20ea3f3c88d0fcd1e3e43e878e801321ec004460790ae181a2c7c83f0b1d20f6420858e907720ec2c747f19086163a3b5c83d0b1d0e663f8839880131dac00447738ee6002295fc1c3257d4ba63388450a583016496051eb80be47aa945c46325150ca62128328a4af083492b52378e8a48da10ec633043903fe21480fea3e3109c8f841438e86050a3b8c4230ee14b9e1fa919288a701a422951ed884647b28f3c06923cd1ea60e187a88203071c08046e98e8a1ba2146c2110519098e107826284c3083c1304477884e11da0ebc1c303ad07660e181d883bf070c0ef423d841a08f211dc20d047508de10682368473083411c425f841e097a21fc423087d111621184448d231d1c348475b8e861d6a3acc7430eb11d5e3a1875685ef084c17b44c58852131211ac20d046907ae0e281ea83e307140f841e9838a07a23afc7430ebd45761e6915c8883108c220443d884610f28e3c067238d1e2e033878aa36f01ac8db51dd88464772951c495088149d61d683a706a1482e25d8532856f059401342b185620e7c15b516f88ce49d241cc67523a1203633891d0900b191495144cf87f245ba19fc33f077102760e6809c899319bc2909194889b082c15f920a886b023407244338072107442d885910fa21ec402880d086610d4227844d099e13242f1846f0b1e20e428b52e5801a03928e3c20f069a471a0c6c67503194b8e424882b910620aa93ac41b0c5a49d296cc41d25b14b8603591b8a4ab03ec2d644f789ee495296fc20b058e091296ec41b0869091e1058246a573082c32c92b8a51b082c96082c72519099e033820f069a099a96dc02d034201e296cc50b089d14ee105853a907320e443b883ea5af196494852d5811216b2969c62d25a3194c33f52cf805a01da03ec6dd0c9201f2966c6770e25475e212867923ad217e3c4885f0cfd4b2e42f87888a5f485c03945298a5e14a2958c069256121be0cb807289c7138c2d644558cd61094035845490c321f4430479590f61e52434c86f10d14b2614c863108fa4ad2963c19d00e54996029819501e64992962c7c105b94a4e00e80eaa4cb0cdc288926523d50b7e10582de90d718fc3f7c4f125251e8644687ef07311e163d0886b0f094b0e2668039022d4a461059290a58319742529228a35b1b7438a4505841e46b2280c5010b26141238cc6690e31110e2118442902303443cc8810a57f17440ec47d5875a0b3216fc24505be1f063ea87c0a57b05d438952bb87e60d3c1ce840e8f3f21ec3cf52b9865e091a951c42325454ade18d84f30e0d0c36189830d077101ee105807aa56b1a1c34e52b381e60582958c66b23cd4abe25f85aca55b185c30c8026a5570d041dc52a985720392953c41d066e49cc8f5927da4fa204a951c041254514a629485ac88af10943348456a54b19b43425205a40a0002945c05325151b8637083b8a5471264220485590fa21543034265841e0992950c66b0c7e1a12917d20d00e901f627c831b0e0d01ee331922e800301ec000807ca53f106c0188434a53b06a47e7529388464a4a94dc289077148369068804a53300c426552978416198c19b8246a52b1b743895293808a)) (q (ReplayFast.packedGroup 6 0x154891865324fe19fc87386270c561cc4023913121860c64134823a89d313a481384a11ed6012c028805320c2000488091d726913dae25080f12679147e015807689d312840788fb70056013c28f835710ba1dfc07484e9208a013c250912f00aa448c3298f6b222e19fc93f86270c561cc487391312186011c18c823b04d2425429d90609ed70d5c42e84e9208a219e250912f00aa448c329867f24fe189c31590e7226213bc3c6c0470885147e0cb807889f3217c03b44e980aa448c317804f094203c47db802b00ee1e048ed93352129128602a912309f2409c25090450c5e13a2250c4f9204e013c0788fb700aa448c232910108da445c23590e700563dc47b6864d23ba011c24584910886058c278900f032a01cc8e9877f01d2128227cc05522461194880846d08a6445a274c0f11f6e00ac027886f00aa448c23590e708da445c232910101e23edc0158f711eda1e043bf91db01d2087c25084f909d2058c24591d10c12184c91344e9892213a421e87710c92403c180913089430154891912f00d6019425044f980aa448c23291d32201128683084f91fc9058e28f851b0b5903c602a912301e21194236846b2202445c8738041092a49c48ee843f0c4e18243249045098e13c48f39131005e403c8138301032a03cc08bc117043d03c689780552246194c07890450c5e058c33f849d90ba10ce1ab800082c710cc88081a5032e445c229902681e31e340788fe5009a01dc89780552246194c1ab885d24fe19fc873862724e103c6219910100ca03c484a816300a212820b1d12f201e0674000877f01d214ec25040f1807e08343c684332202109489780552246194c7b58fe5010a019401380f7204e013c03b835710ba03c493f867f21ce18ac24e913081e300fc2199101084a08347b58fe500ca021401380f7204e013c3c680770efe1e7c07480f100aa448c91a80e510ce078415c850702be4a340b1819920c20cac86182690a09219e03280e523760ae433c88669ed700fc3c69095009a44bc02a91230ca60b0403b878306ae1f6442e82dd24fe19fc14790e70c56495c18e913089f30b1c94644a1a392418224ec64d09f20c7422280b7047910ce89780552246194c21984a1094a03b47f2443380a644bc02a91230ca63dac7b7849d0052010401e90e7201e18b433f92a310ba13341ab8433032a01e2433d28d20c1127689780552246194c24e8fe5094a12863c69208893b1e34897805300aa448c32988672452128424e844f01223dac7b79157201e067403c8781235e476c90d90e7092a48ec925828f07ba21148a090450ba219342225157a25e0154891865300a6219c22785072452128424e808501223dac7b792d12552445c279915721ce486c405878900f2064498a8574a43718b490d52a980a644bc02a91230ca6069496c8079204e1dfc1ab806101ee21749549061041e009c211927f21cd4b46897805300aa448c32988672452128424e844f22624b443959116a5a3015489191310c5602447b58f6f25a2216c8d7921b21ce4cee24a932189e21dc2968c055224644c431592d1225d219e02988150f1201dc3c6c02f0062411487386038c9a49c222ac63f24e1015602a9095225e3dc47b684552202014c433933b08c6117c7db911721ce00ac435900f26421e043bf91db01d214ec830866d00c6180c8228295266a086c31b82fd0f194c86435900f1f6e00ac9634867a25e1154880865d00a6425443390e70c7e4c8483082bf048a1f241ab9271267b01dc0158fb6a643219c87384552202014c02a8f711eda018c9908603808e180a990c63f24e23edc84a9045005e01dc3c091db05620a5499a821b18c218dc136913121860bf4807931f808a455a938c0411105219e89784552202197402990951ed63dbc018920900ee127425087810efe46bc8ed80e923e614ec227906110ce411431c933524374b748fa85b9096e121440e883c90cf19b4320826b0d091e36861913104da49c2301c26b263d14ee32f853a88ab1eec02ad095225e3f94160860321861e3407487950d7a41843c5902700aa129422a478d8c06430c9a69095009a44bc3bf878d00ee01cc9908fb70102219c807933f032a4404813865d094a1e2c90d906090cf4c847db886721ce117c99e4867a69a18fc02288670882411423c8295013d4c8699d9101267e403c01e932126764cf68808469222e4ac499e534d805200bc0169045201e219e1378641062e08ea301d3571f6e180c014802f0062411487386411105115622a91008c07425489782c1009a4d543bf886726a6180a35ec65f10ed1aee17f934c8c071aec30186bca6af425489782c1009a00ac04093550efe1e549a980d0a6ab01dc03981a70332067c88b9027201e4ac4435910108be439a9a9d095009a44bc25293532202409c8ec819900d601cc830877f0cbe03a443b5353894a44049a8c06923b14d3e31c91f4a68b197c0159344a69b18dc10f534b85d60d4a3ddc66b0651045e3dd8116a693069488b533ba676117c02090e6a68f19ac9385345858e4d0e03b921704894d063358684a67f06540d090272562445a99ec197204d4cee22f932096230734588533989d6147239dd1f50e7619fa99bc40705c14cd60198295171d4cce02d832f048d4cc6416858ea65f192c11d532d8cda49c2995c5910a6d) (ReplayFast.packedGroup 6 0x4fe605a91a0a7ef0f848a053f587c2468424b8142a7cb02d40ec53dd8dde1a6c9e3916b10fe22143d087e105213f460668fd0975f17249f24309a7ba0c245d78c2ea7d30fd4167539f8cee09829cdc09103ad4dc62da8800975f323c6608383273e4fcc9e7937107a60f3c5d753718706103c1d28d0f27d2076c093939b03ae0c7c106822704521c043108af9014606e40d8857102d24dc29cfd39f27e71d9c9ae53f18de60c129cfcd8927e20e0c9cf83e5081d4e7e9f78383279e20446c58ce71a6e09fc172939ea7e30f4c9f453ef87ea46429f6c3d523614ede031825e9a1b4edc4424baf975e07dc68653eb824e075a9f4cbc703ee36229f3c3f5231d4f963b291b0a7c7093412b838aa3870d1c03391c2a7c321d48ae53dd985e4f749efc4b315f14f766c481fb16d54f6e3238236a7b30bec0e95197a78e465c0e9535b8b8a4d6a9ebc4850b0e17d29eac39506054f4e08181d6a7a3092c16753cf8ec6105a9e6c5b10aae17d29e5c64b0c8e1d7a3eec0b52349163618287dd0fc61e8440f858d09ad4f262ab84d6a78f1a6c2df8752a78b0f848d853c38b7e1d729e0c3e103b50a461ca829106054efe08184d4a77b11bc2424517896e151428b53bb8efa21e29dbc82d09ad4ece12b924ea7571c1488f46a18d4e1a843124309861230ba408c3f310214ea637793a89a6b1bb469a91f6a71b0ddc207538384420bb418f4d35910a2224416883109ae16142fa4309a7060c246a94c8d87be3232549c0af15252c66110831e9527029401347378fe22222184cd3516320f7405e8bb9178a172c54988a911562bb48a091c1276e4eac0818af1077a16e4378830915b20b941ae938d060a05140b987dd15e61f9c386884086132c645dc8bc515264edc1ee85cb2282470457886f1017a2bb42dc88a911564eac1de810302e24ecc29f856d15e612dc1b584d7106620ac3be887306120854554825106aa09dc385867d0e6d4ece8aa8a92a74b45fc3a7538d836e0ef429f856d15e612dc378836b09ae0c146c3c77d10652ee60fe8d8896bf09441a74b19a7062c641ad8b5f274a07d40fe93b317724e345b483dd238207748d081d71afe16bc6c38103024e34349dcc2e50de64e729abc5bb0e6a4d5c3a753b787ba2f142e59141024e2b329dac40922d21d429d9d3a515f22f1469a53b1a6aa11fa9d7c46f08fd4eb62e593ab8f52450401e80a90236009a9d4c2e5273b0f1c9ce4c8d8b9232329bcc64908812d7e9c18d5316be2a4c56c837b15512f161ee8bc496bf4e0c5af8d5307ba34d25afd38316322d7c9bc93a4897f12fc08053a784ae036c16653a5a706354a9d1c7ab10654de65e28d3583ea2f1a646c76127012f162e5933c96bf32345af81fd16d12ee69bc8bb903fa2f12646d3a31a6a0dec64653a383fa34a41bd8c84a73f06fc39f85b5078e1e8443f8800a7072be49c1939f096636229d0c5e7019a07929cfd39f1b160f440fb85b5178e076c0598d8103ae040c0938d0f078e1bcc3a788850fc24e8420783a707e60ab469b821505ca0c1a9d0c35b06f20c141728d368477191c11d539fa73e36240fb9395178d4e7e1e885c90eca4e029cec3050fc222143a7539b824e0c8a9ccc22106414e5e25d8534a72b02cc8d053938de21cd29c8c6eb06454e3e05981d6a71b2f140598af4a71717a42b685fea71311bc2555387825e0c8a9c2c063004d4e0e58c8b6aa7031aac8d8537f9112307e41885f4963306440fc81f303f62be460f8b18816f1ab405b82b2964f16ec4004b1996322c9c2e58d4e983f307c6c4537d80d2470a60fcbc701664c02593cb2716324cf456f8a93952607e45304b2787a20f7458ccb19183e07fc0fa8b26983f2d7c0f98c1ea6f717ac37c537983ee07d46a7536187fa4d829bbc67508a146768ce8304a6eb220440053738b761bb43a74135826a45029b8c173004d4dbe41684d28a8710b42a190dca6db0fd420a536b8a9e43da28cc4490a314da62e592f6a6cf0b943d0535b8bd24d6a9b2c3c30b7202649b1c11103a54d8606e9258a6bf17142ff535d8706105a9adc5690bfd4d6606e82d2a6af1ddc44253558fea22229a9c64b046d4d3623b85aca6931a6c3ae8099267f221c40e8484a67b02cc0ee5277808a49da8a4c3f306e24522991c4f30e0908d60218234a62b092c16653018b96218a96dc5cb03b94b6603491d2867f0fcc1bc841285af0fe419f82d6a5a318e499a52a9809a01ca8a9c06122a54a4e3328244a41f483c99a522781f20bda276c06309d948360309293031d45be017920f201d455e032880ca26b00b496d920d22dd20f626893008ef318ac33f4471a35e014410580310c5a1dbc96e91f508e216e42558779107944c61e9840e90df0134437512f835e04f2891c02d08d24c8a88bc03f0471440617e821a8f1b19343c650e78c6e0c0403987b7043d430e2f69150a12b1934441506180ce0d1c1325045906e144a813c041087d403e31793349fcb193402384449f6f0fcc8c7405580aa1b3c89a4f718cae1194017862f09f113a614683b8894300c403c40f18c36182c3834055a25e015489180f11f6e12842749045212a3dbe3178653264a4cd27b5c02b009a01da433c0f7062e04fa274cf6b222e13a41ab885d10cd3dae274877f01d244bc7b5906100a214ec84a4f6b89d20d5c42e84a1225e))) (q (q (ReplayFast.packedGroup 6 0x227e16082dc819750dc74786331bca00a410e87b90f7a1e441ab88090196011472186b98b5616842cc85a7039207140ce92a901d6477a065cde5005216ac2cc81c509363c5423e8ca517ee47d42d585a10b32169c22f846b013e3cbc7a980cb0f76477a24ec23907420ecc15985ab038e070c2cc81c923c6010c24d849d1e2a3794721847d053207345d3449d8b3216ac0e481c723c6126c11c804300520e841d982b30d0e127444f8dd31b7e18c435c8dc904c6194433692a31bb9227e14c889f08fa331a44fc29910d23a6c13186790cda3bfc786846518c121a615f8c58893b010c0e481c723c600a411388690532227c71a849d1d36242615f865f00a20b743e08244893b07240e391e304d209ac7708f0d033e194c484849d228524261d483af08ca11b477f8f07236e46e433c91e70a460d4a44fc299038611f431892c9194a2e9c6548865057e20248fa8437022238b4135846b1c7921a634380430392071c8f180291ba636fc31886b91b9209ac6ee865325451ae60e481c5057e197c02882450f861f143e491af10d20d5c89186b91bb203ac6de84a52552375c0ca84531b8508e61d083b3056616ac0e383a90b320724495889f041a08548f182392862009c24d842512ee242414c94391bca374c6eb8dc9059e0afc22f89a8921310942cc85ab09360ecc0e183a91bc23d8c7888f2b131a0b3c75482bf135e0264484498d8cba00d41358f4f08be014ca20497787420ecc159889f0392071c10680270c1e08f411c81c30752071449794471209227e49583a107660acc0e383a9039226344db943712ee0b3c1078027038624140e2892f113e12cc0fb899a92ef50dc0e381c912ee5124a228f631d160afc754820f287a009aa22c9770392071407581c703922644107802708465112a24c977039207146f2943b858203ac6de5437a87650dc6f049b7931a24ac1d083b3056616ac0e383a90b32072424d8423004e083c167898f132225dca1d89b71bc150ee14a82991d1526464c882c1057a3ab24c8c5ab0b4216642d38dfd057e477a4c7c1c9038a03aa4c6c92b07420ecc15985ab038e0ea42cc81c9038a3b2c6e68ecf1ce6263414d849b0846009c10782cf1d2a25dc16380eb1bfd24ae1d083b3056616ac0e38599039207144c78ecb1b9a50c4739829b131a126c2118027041e18644958e9523a2087475f87b50cca017c0748245057203ac4c880cd1bfd2636739829b038e07244c6847d1d76108c0138611088150c66e68ecb0b56071c2cc81c9041a478c013849b1d76109423e8ebf08be28124dbcdc91b7a371415e829712ed08e60e381c90471263ea1d83a107660acca1881c70392263c14b82991b8a08340138299084a375c0e481c7052e37148f18dd30b3216ac24d8dc907660ea4a2482cd1b7a26dc15e869b135d512602f86650062117c9a149b79b920ecc1d083a90b320b346de82bd0d9e46c44db53438392071407582b9268508e611c820d0c1e009a4c7c3a107660acca1881c703860ea40e481c5131e0834013860f125e24144ad823d288f452c0fa8988931f071c0e4898f004e50fc4ad498fa87e25624c6c1c7039226344c78026a88b07144c9898f125e0334701847d1b7950fe3668274a8770e841d982b32862071c0e48de11d5250ec013820d0c323a2c8e88f2b288a1f0c8ed900f287d51160e481c50cca017c947543b87420ecc15994311bc23aa42128f2b00be19942118f11006a07240e2845f00ee1dfc074928fa52209149478e14a863071c0e4820f004e108c212860f287637847888f2b006a50c4745823904d63d3c23580532887195ca20c62d09f150c614a9431287f1b347a7543d88463c4431c8035084a3cac22f943ca8631094795842328623c42a1dc5990b56108c24d842528720a5c319898f2876374c6eb803b0d9a377432b845d264b4c94422543b88fa50eaa1ec053241d50ee21186cf1e3d50e63078425084650e414c898f08fa39ec77f823904d63c34232898aa873071c0e18dd31bae3714318823904d209ac6e88ddd006211ac02986570cfe216c42e91af06ae4b7403c84c70322067c09d8dbe92ef071c0e4897b12ee009aa1bc2971b8950d60e481c723c6374c329820f2546009c2128dd708ba19fc42e803100a650ce1ab8076a54707240e391e31ba6010c6df846b254619fc268885d1bd60d5c3258001033e3744134942ea86311744c5542f863208daa16c24b06f609e2a15c5d1011a02142d683a303b950a68d0803d27ed509e0bc817f004d50961298274a8470c74a045421850e0b4a9dec5b32779507e37b86fb0c49451634c8697228906061fd85ed030207b2a0ec5dd1ae9506e30a86090e0d50668d085d707c2450401e844524821a943af541787f605b40f454158bda05bc0f554138bda05bc0f6541187f605f40f4540f8c924c7c22180bb03bd4ffe2b593fe94ef29dc0fb8a90a81b07f44665145a28a19faa05c68b08ed4cfe1f0875a977316fc99f93c686130c2461793df1772354a9e2c5d727894fde2eb93f6a8070efc16c9402a813192c11e53fb8bae4feaa03c24d04e10b561bd825104e10b4616a83a705a1501609492bea7d70f649f5475d8b664dfc3ae540384fe0a7a8acd15909895006013861f08ed4ffe09484fca4eb092c93a82cea7270dac9c953fd8b96459a9fdc12727ed) (ReplayFast.packedGroup 6 0x11ac22f8ec726823afa03ac0431c6200a48fa880710161e443c4821b000b01d4002809c8437010c0ce8e30826f16642d5842b0936001c6e68ecb08fa08e41d083b3056604dc0218e3104363ad40cf8b3d086e32a41138c62886f38c40e18ba7085616642d381111976330c235845f09fa15ac7638fd71d7d086e10d864b285e09bc4d78ec6843738c421585990b4e3b4c28187da826f16642d5842b0936001c6e68ecb08fa08e401483a107660acc7398049086e086c09b831b19861d7c4328ed2886f39cc23e8631043a318c3de827b101247d422f82cba3b23afa10dc47d0c62086c0c881af03523b0c7278469009e48bc8fa421b88fa18c40e1813d098e10dc40587750439032e0e28308800f032c1d083b3056608e410d8f111bc200a43b68e8b0086001c7a7846b0c521e0c79582cb1ec64b4c19488590cf203a44c68ea88597263c165892b1d511e0e23581c9038a014c32b807706ae03ac9a1885d1d524b4c1658f628c53032c1d083b3056608e410d8f11005237843b68e8b0086001c7a7846b0c5a390470a804d1ed644d43bf83571e8603a442e887b1d5219fc32a86571eda3cac29191b8800f3c44003845f23b23caa003cf110eda3a2c3208e410c521e043bf91af0f3603a400387831e56217c754826b2549217e0e481c50cca4a3a3c1c6410cd61e0c22b868500aa09ac1378ea900f63bb23c1ce411e22070c2cc85a71e8613f498384cd197a02645e140078c82001c0298051009e3cac7548e630cd609ac83092b1046e3bb47a182f9033e4b0a314c6290e3201dc7a18e6300a64ac4795476da5a21ef41ab876d1e9e4764795805308be01da3b6d2d10f7a0d5c2358f6b00ee3dbc70a80511ec6263c1658ea8843700a40238045286e3a2c720821b0c523d0c38c8e630eda3d3c42287b501d21e0c000807308ca014479591d71d511e0e0e381c50322067c93481871dda0cac29283471e5647ac754476d80521c6473192b11e56014c9634719809e0654039462983420004954846308da385479587bb1e9d086e6f087810efe1e0c8ed80e923e61f645c7821b201e440430086270c6e0be47a78eed1ece1c647a186291e564d1c1368ea905ba014494882b9131e385238cc3a109de10f438286d7028518a6029846303424a2c630844f16763db41bd85070e31027e040809e8197032c314876d101a375a3b6c629019608e401484f90d9a3772314c0cb047200a41d083b3056621844d480530eda13e4707898f05720b2c7528665048a4d0c3e1845f23b63c3410e80471d0d13e6029862908ca195c27c476d80a6107414c80290102217c3b68f0d008e01147438e3d041208743da87b90f7a00243c8835701360414039476d88be1db242fc62908ca195c42f8f6a935300a440682991e4e26a43c087c30fae0b7415c89b7008a38e44c78e0910f64aa474f8195033e19cc8e28e5b068e3b924dbc5ab0b32126c77f847d135f11ac65d49a98c5216ac0e385a10b32169c0e491af23b6087495391e31dfe11f423591f49257014432c9342886710cc3de48658dda3312430c6cd01951f6e2688cc28edb11f48d946db90ca20248fa465b8db61db224ed1db0fad032e1d983a901960b3c16982b9047200a432d9437093a18cc5c787b90fb20b7232dc3b30752032c16782d304720e8415985ab038e16640e491e30936010c0e481c723c60ae401481c50cb624ac4d789a905320b743eb87db10c20d5c96480731c6a06440ca819f1caa3b841a392689353374c22f89a8935f07240e391e300ee1e043c191af0fb20b7414c8dd31b7e18c441e8deb286a3774135932c9257379478a829908fa318c113824b04d232a465683611de1196e0e481c723c6014c4d4892b0cb63cba4d4c65b1bad24ae14c82dd0fae21849648eff0cb719e4194449d805216ac2d085990b4e50dc6e28e8f13520b743eb87db10c20d5c9648e7b008a38ac24e807300a626ba24ec1c7038a06440cf81951cee392c1a38184819708e41d083b305661274a1b80cb0cb624ac4848e709257127432d83a107660acc11c80cb286e00a449589a9238a26dc1368e7714e21e0c3ec933694e300a42d585a10b32169c53880770002014c02781a7254e392c9588e8294e300a42d585a10b32169c53892a900e637e402987bb254d29c60cf81a7033238ac7418e4b008a4ac473d845f1cfd26de01489a904f63a1c1a38e4b009e26dc03b807308d6065473d80451c5526de32986290b5616842cc85a70f060d5c3ec885d113e19fc6fc8465135f0ca495349a98ca219e43368e7f1d0e014c314846509f124ae0e481c518b20b040758df88cb7196c1d083b3056608e424e80cb286e08743dc87e50fb2227c96481c9038a24ac0758e02925750dc11c80450392071407583a107660acc0e18df501de29c232dc3a107660acc11c849d019650dc2cc85a10b56169c85a80291b8a18cc5c787b501d224ac32d8dc9131b014429d465b8d0e37143198029171e476c42d87bd06ae1ed43cf82090022004c4c68ddd0cda09b46e889a91ba6106c32d876d0db61a0c312465b8cb619746f78dd708ae1eec6ec8dbd034e4aa24d4cdd11b8a0e841d780451b7e0c7c17e8caa931b194c33f846b08ca11b46e98dd71bb201148eb91b9236e36fc6e18507065625de0278195256524ae1d083b3056607240e2943b18b1)) (q (ReplayFast.packedGroup 6 0x181400246298c9218a2302c9ad1e9e0ecc0e383a1038607240e2830908d63c448f18041092a18124d7c041092a48e24d6d1d91e56071400384551e22117c18449ab838e0724107806b004d181615780c482a3082c3ca80e9048a090c067860502a200224d4c56d08a1263e0fb8c2092f332245d081f517d925d62e183cd0ea1252676384651d7d2516235846d1e0d24ae0e381c325050d261a48ddc913f2f8c0668c6490d311f46524865857e4b1429d48618f42211a42fcddd052a3a1a3edc7db1ba5201e2d585a10b32169c6eb8295254d200e70782bd1d491f6e14a8e7a8cb723c448d81f3129114be1c0827084671b1c7af40d184da4d0204dc077242e14ea049c0510a5e14ea003c09b000e196c0688ddd1ea6024c3ed91c91d4a014429d87c323b64744119804500863c349688e868fb7024c04d80d1000e377432d8f530766071c1d083a903921e641698e0f05821f6c8f182ad1d0e0a540778ab48fb7001c04d80d10126196c3cc8ddd1c1e3d4c71e8f0d0fb6472475247db88360204026802b04164d1429d84690f863cfc3b7845301e6397a082c0ef1545024e04d80d1000e377432d80050766071c1d083a903923c9c08282cf041e1f6c211864523c6124c01382ad008a024c3148f3f08c6032a3edcf271e1a1f6622f80ca8faf071c0e18043062e06bc09c41058136034432d8f531bba001c3eb820f020a3c3422f8059131e383a082c0071bba00141d981c7074207240e284230c8a478c2498027055a011404986291e7e118c02c80eb1c1d024e71e8e87052a0824029841d00560e840e183af1eae0c9c31b830121ce4cd46548ba5020a1ed404980088faf196c04d80d11ea6197402980071bba00ac1d981c70742072475282bf048a1f241ab807708be3c348f182ad1d0e09d414a88688f8b37247568e9f00b237f23cdc02b0062374a3c7c02f005637123c1c45f101a3c9a35cc0432845196e364800489a3014c903928a81370014364809a85bb11ac232865a8137032c003800507660e843cd82ad08da11ac232809b1bb237146e98dd7005e19142499277087a1e646df84ef1b7a37ac02690e703220654268409b87660ea401587b70f320b4c04d8e8f1e2a403c24992770f7a390c1ab86b881371e643c1809b1d060b7470647839cf60b74701409b8f320e841d786450866124c022843d09de0c9c04d8e2b1bea0b7614a900f093a227a04dc3b307521e64169802b0cfa070c04d82951bf2020402682c10c86026466a82dd02161e0a321c64317390b7604c8107135626b43b7409b80560b743c791db201e37e4040804d0582026c4ba89791942041c3b742dd80561e043eb8719113e0b746fb91d713211ede01585ab0b4216642d392a71dfe3cbc7918295201e19142198493008a10f43dc87bd1c7213bc3ec83571e660b7438c871f05720afc72d8f3704ce3a7a3cdc0cb0392071c8f1800508d61b5478f479987660ea40e481c501d6473419447838f0201ca3bad2d32582380a3b6c0eb01dd196e4068efe8c87472413a462989de10f2313c4cd1ca913462668dc2886f00c4a2043499b8a375c165c0531ee1086e02f844c80b302042528058813b014c2274007813a001c76381c508da0c2209bc3490e2902760038ec7013a10dc10d80291d8600141d983a10b32032c23584651d763afc023804509260ab47398e31087a13bc165821f0f7a0d5c09b86130d621b543ad44cd838e07142928186886f18b43178ebb008e39ca10dc09d005200440098ec3000e3b1c00281c9038a189c30486450c8e190c75d8e731da601242358437098e04b496e880b0f121dd435d8eb500ee0144027821a886f3b1c2358e73038610dc3de821f0d760be48978eb4886f0d5c03b8053009e3afc8f38e4e813b3b0c0038ec7000a10cc75d81c9038e027401384251d7e1174065409d800a10cc75d8233000e3b1c6e6820f1d2a032c22e8ebf23ce20341948e4f1d9e37fc02d809c886719142498440859713c42778e3106023b4a11cc053034e01e211bc94503ea27c2119c1c703924ab210dce4f23863a52068c6d30009001e0038004813b197c04082c7048a1f143cc80d1094a474475f4075866231c2003c6d11db900161d083b3056608e40038ecb1b9a001475d809d008e0114718802904363b1c739821d0f7a0d5c03a81371d7e014c2328076826f479c09b40759d8e39cc14d807508ca3afc33c827518d101d6739829b038e071403a8c6103220654a1281851c9d086e0238e731d96373410e87bd06ae1ed407480451c6200a40088013038a086c1198ebf0cda19a40298e951dae47ac932807b0656393c75a81ad24d108ce31f8e731d9608743de83570f6a18cc1048e3104363afc366841d1d9616ac2d085990b4e42d476786250d0e197432d421ba56204de38c8e4e813b3b0c09b846308da02720d0c7b700e504de0228e311d8606840238e7300eb10cc10e4005800e3734765823907420ecc15985ab0b32169c215863108fa126c09b829b1ce6010c71880051d8613f423484cd1af900160218e31085600a40e185990b4e01d410d91f51006201c40580e90f221e2411982370c963b4c28184d11a222f2408580048467010c71881c7038a00040c88195033e393c75a9269030e09a419585251d2a47ac75f421b88d6117c04ec2cb1d8d01d6113823300ea) (ReplayFast.packedGroup 6 0x7f4587409b83ee2c5a03ec07d14b6043453a407d8222043c529402990161e240004009800a0ecc0e183a90012032c402875100fa11942358945092e3bfc04d800b005200f401f82dd1c6a39ec78a879905a618bc701804d0582190c07a807301261e043bf8e9b23b61e7c33c91b9236e087c8f385070656041c0b08e5481eb06440ca86268137109400281c3039226ac07a80c51d3603b414782ab0cb2380c73d8877005e214c422407d8196002400288050ea20ecc0e183a903920714786803108be3c9c212849700fa26ac07a80c51d4a03b415582cd100609d43648b9d17ca3d4c0f9809280fb11a479f845f1e4e00c41d983a9001600f43c18e3d1ea61e6470782d3009a01f403980930efe3a943cf8679237246dc8f3850706564acc72f407d832206542668e5e80b3083401f802680130014003800b0096054400480630586041402c8dc9005601dc1ab885d08661c6202cc0070012018c161800502a2041404d8061009619640a9879b005600b46e68dd71b8601646f28dbf043648643158dd100fa37aa0a9c659000e012c005800500ee1dfc1ab80e910ba4a340a982bf086649fc75d4153800e012c32c80770efe03a412391f30f020184064800b000a06ec7978e671b761074904844f0bc6143c0aa843308e23c5204dc00700963b1c6ee8ea51ea600ac04d4105800e002c35e810506923c9a082c46502a501666ee8dc31b9237bc23288568013054400480591e4e001c0058105000a1b1c79d41059bae38240028f2f020a054e23582c51dfd04160028f6b06ae217496984331dfd01660028151000e012c005805908ca195c082806702a600ac03b92090efe0d5c8f9885d03a2073c70c84330ee9073e35981ce83a3001c25281cf839e002c00284330d923c520e7c65724fd054e32b8465000a06ec6da8dbd039e1e043bf91af23e648a4227849f094610cc3cd921b1ba50416003800b000a0414219879a820b001c232804b000a16ac2d085990b4e01dc3bf80e9020a37fc6fe853b23be1b1c710410588ca001c02580770efe47cc074800525820744232800510f61b243e24059800a3b1c7078ddd000e002c1a4805904663d4a004c151000e012c00283b30752071490f878f0d7a01dc3c0877f23b647cc344841d020a0ae4166825700ce09340048ec71d0e37747078e5f0412483c14a80810ede18045f18153089d002620e800700961e3c03b877f0f2a47cc32b844f059637e46e28e4b0102033c0a9815b12c20022344cf271d7e201c4228e7e820b001c082804b0f1e00140a886bd00ee1dfc8f9868905860b2c3eb4689800e09d412a806700961e3c00281510d7a01dc3bf91f30f02476c00c8ec71d0e37747078e5f25a2483c02c884f1e1a18dc7a98f5b0d123d5a35ec007001625241a48f271bae11ac23686c90f6d04163c7921f02a2001c0058005038a0b0c35e81050692201c704889f18b10d26232845f08663c32082c1510f1e0b0c2d585a1000e012c2cc85a700ee1dfc8f9810506921f5c95343498f1e1af490f8007009607141a4916f052a227c70747d79bf24b0474746bd92923afc6ff8ec71d9e194c252920882a3001c035815104ea0ea403283b3059a012c00580050d9210cc35e8ea51ce23a546e487d71d351af6003804b0d7a3b3c7a98e8f1bca3c543ebc46b22dd1af63c7921f000e012c35e87c906ae01dc44182c718b21d443ed846b10bd1d46763846b1d751af632f853b048a0b1c6ff4151800e01940358069009600143a882790d920b140a88ecf1d763a546ff8ec71b9a11ac9a2415182a21af470c8e0f1bfa4bfc70146bd839e1dfc1ab80e910ba1c6443d86bd1ea51c667528ead25a63a6a0a8c005058a1e6c441815108d6251474d8e550fae21ec71a87c906ae1c620a8c8830f36377472f8ea510063c34040846902a1220e707846b1c0505460a88f3f0efe1f5c38c8e3c839f00047b581ce8ea31d447638dcd000e01946ff806b1d2a012c0028883268a0b0c767488388d60b1475d4751800e0ea403283b300d60b34161899102090b1624991dc85871b2400241d18d923b3a0e7c1971b8503d624b9238800b001400589ad1e22032c07a8e1500ca01847958e6308ca118c7a78f4308aa18fc43592871bc2110c7208f67039e00ac26380f3032a3a2c08bc6370602045a07ac9b71d52032c4d68f11000a002c1d983a107520ebc06480f51cc601a4795846508c63d3c7a1845510d64a1c7208f67039e3a2c15a832706023b2c16682bd286e32820e7c86b08aa0ecc1d081cf05664c5a0e7c3b307420ebc13782b30646495a07ac9ad1e22001400580f5005e00ac74590951bc103d64db8ea9041626b47888005009636e40dd83a1038616640e28883135e378404081e3112a29b40e781cd03a2390498f875f153a24ac3c0877f0ede054407a82c505861fcc4458750925726b478880050096002c495488394e226dc4d68f11000a002c4418ab4925701cc38c8191033639044958f4291071154441864d04e92ad606480ee94e303244db8ea907660ea40e28ecb059a0af40f18be4936f032c4d68f11000a012c03580671e56398c23284631e9e3d0c22a863f0cda21ac9438de11c823d9c01581950d0a09ac8738e8a935b0714184845f006211a47958f43000a01a4731801b001626ac754818d00aa1816331918a800b)))) (q (q (q (ReplayFast.packedGroup 6 0x403e377900e912b174444a512f8ba20772891c0b9024a075a718c00d1c61089e1c0822704e11b9637282f6a22f173c8d85101878a16f49b14f5f8baa04947af4ebb82ce3aea873c3c106ba2c9c85ad16923f142560b981b698cb17b46324ef182163bc2830c5ed24f1403e3768d1a9ee34d4c9ed87589edb02448d04f6b858e41327b3c3bd06093d8e0a288409ebf02ec0ec4f5b8082492a799d19d1e653d5e33a91fa9ea7209c28a4f4f87064f3a7a1c27f07860e6279bc3d326113cce1e387528a4318542904f2f801a007409f4f2b844a0ac2793c53f036510ee38685450e69012621d8048867b0d7c19e4da78de2369a373c6e709860bda761cf271d86341a793c36b06c234ba181c2e506053c8e12583f923350bd63a282f507713c5600e800f017d3c4637985bb021e4e7277fc3f327193bc60878bd484e7083410782729d0f04447434eed87ee4642772c659048d3b861fb8edd87a2105276bc3e71a8d39561cf8e549da70444767c6f106093b2e33586249d3f1bac74f4ec78a8a4e4a761c36519fd3afe36e941b0e290bee1fb84cc853b0bec14e4689859e0dec1d686889d770bc43444eb586ee105a756c39f081d3aa60b692ba9baf505c0b68dd708e13a9612b82cc9d3f08541814e9b82224fc274ac6090e053a3e023931c9d1718f43814e878f4e0c12741c03f265d39fe214842309f539ee01f803d063d39de1ed8e09082539c66a38e678e1a36ba731c3f50999397e386908a9b87393c6e180c09cb718bc10f4e5585a60b3c03192349c9f005400580c09c431c5c8664d11844e34426bfc3db0dfa173c3af4b6987b2049c71093ea90f321e42b3855f1afd21e65bd855b16d1120e241935527851d361e7922c88e70a1c055847285270a4c3a647ed8fda21e2725c06705a1390e108820f059d390692e82a0849f093c1684e3d8e8e4a6a71cce0f05a105f60be8177004d38d671a806705992c5e3a28b169c6b0b4c166867304c938c600580e49c1338243cf4e2d8dba46643804335866a1cd2715c4c30b5935f61ec81311af938867109117063d388618f864b06450a7e1e5829f24ba1d4a5afc3fb16bd174e2e986a90ebd07c62f681f09c330fdc8a84dd19ba20a7270ac6750e29383e33b87149c1b0fdc8c74dd79bae0d4a704c31b27ed380e2eb93f706361d7a6e8c2151ba137fe0b893b2882349142084445888a3f9402082ac9b7b0f5c1168dbc9bfb0fdc2094df98ec61aac36c4df78b3a02a40474df584e61b4420b4def85d60d3a082c105055937ae0f6806122a137961eb81310172075a6f0c7010641375e33b806304c53746081831e9b9b19a438a4dc9829a3f0a6e2c4c50b59370e007818a9b7f0fd48a54b5f82fa2d7a117c6a7045d36f605c82ac9b774e7c8db825f00ce14e26dcc3c10e9d36d611082b09b071a4c14f4d7d844e0c7a688c12b063d050e35481428233010427e4115835a07b2001c1190006045266dc571037133561d2831e998b1d1c14283b8856f05ac15b4cc3874a4e4265ec165097d32ee2b584bb24bd31860e382ed22d903860708c60995b1bb42af93569953085418f4ca584ce09da650c22d247520d68a8808515691a7641a869c98e30484098802698d30fa41f58c0898cb509c0f64baf875a0e7c1d98bae98c70eb41cf832098c3037c0134bed823a009a5e1c1ed22f2062a5d3c2cf174e0b4a5d2d141174a07725d7d18926160ee259dc3e916752e9e0318264974b00f40604b9d83ba450401e924a96cf0e3459ec22104e92cee1f38cda962f0bbc1dc49af935e0c9a55ac1ed22a201840724a71803a062a52dc22d05610c2e18583b894a70c5c15846bd8ba21af24dbc7cf28050d261108349063d04d61ec8134935f0eb415a47d18fea1f424d6c12707b2077a4d5c3d922812646110827a845f0f5c117896185020aba4a4c6bf0d8218923c7c5d30f1d08ce22e8232928b19648a1492b838650aa44fc427280108e6231823889a3118c26846438b624f22148c3c3052118de32486428947177425141cf8c6e073a44ac4bb27fd220e1eb939890bf15845b340838382020a429c03b269d213e02f9292907b11a494c4039807220f2422c3cb278d210e1ee933c826b174409a483f8a4e47920c6c4250319017602e884e90170fdc92c4807878245aa401d2250e3e1c9c39290b68fb7070c42147d7838a20fa323c3d303b50aae32382aa81a7192406947c5808e4c5a3dbc3d5175d1e7e2eb933e8f37011c92b478f8e86124c245921523611e0e1fb94128eeb4f5414e4751a3ba2014156471983ba50a406046bda282077404291be8d13092c9274643887a1754a07463987ba4eb2313c0b327d5180612786c1233516ae05a94048b43376c6ec85ac8b330e9c1cd82ae8a1f0f640ed44cd8ec6468a251c54122e1127e1fc931488e305b41fd834e889b45441844349875a0e7411082ae86030b3c169808527090b761e09372858717540ee42ab807e0aac11e4233806218b432b823300f21e043bf91af23e64b742a2809c8467195c018862d0abe154c94092dc8437014494640d3808a034a104c5670aca154c6c14059838e072402c41d18a461c5a0e7c301043d06ee19b8cdc82c307d46ad41558c5a119c2264153870609c20a8c05f227d041e01d8639171d041635680be81eb006c9154009800a1b4c00440cb8406) (ReplayFast.packedGroup 6 0x28447d28e531e72117c78e4e5393ca0cc419b8e529f4b3a8422f8e9c9f473e8c792845f1e153e8e23484631e0537363a28dcc985314d438b4b9989e61c02540ca6d15362b9c0fa8a80965f026c5978b9903f207cc5df4b99985207fc5cc4adf9dfa1c9c7c14ac395be2b0a7cfc4ad0e361b62561cac31dd13e4e33a83289f1f167c1d592989f0f1c9c79c4f858ce21b0a6eec7270e4a3ba26edc6090e25376633786c29bab1d1c3a2820d084619343124dd38e4e3c725c7c6570cb23a8256fc7310e4a3bea561c7271e9522a6794845f1e1d2086316862b1e311eae1ea928c8d730a5c5c744f99f5211747d2449d852e3e4a170cb8f093a0b82061c4b3095a030c3678f9b1f0a12cc25680c30d9a1b2436786b911522b0c32b805301862ae45778aed14f22aa423783c904ea477421b85c109023e8c41084f90f5600b40e94ac3895a12cc36786cd01863eca454c4651f651ae625984ad01861b3436786b91f5219c44068451002a002c2f491f11586377c6ee8adf1f5611a44548fa095bf17e40b14ac388d611b456185f90ad210fc6ea8dd302c52b0e2f48f9f1bb63764454c43f088213dc3dbc649229d1ae67c284b3095a030c36686c90d9e22a44558ab915da29e47dc869b15ee17248d887b70eae0e6c1cf83db15be2b3416c8aa9158609d435f86c1059a1ae437a91571f0e04445784f85896612b406186cf24f63ea425684b30d9e1b2436680c31f6611941658aa915722bb495182691f2a13e434d8031005a2bdc7c78f850b924c7c3ab52a384f647747dc84f900623e9294dc3d303ad4a660f68308a52717ac1fb81ec9d0700c431892dc8f830c6474147878062195c3c3927e85b70b6c86a846921f10b6e231845f21bd017e02f82bf0a761f0416d522380a201da36dc665244500d623e80350db64b22948c3d3225d10461e88410a51f0f543ac4c6587ee3192946c7650eb54a0e2e581dea29f17142b4914ea503170c2fa91ab22b91d3e1ea876508291d2e1758375270d11ee43a8db88723155c37685bf0e7e12dc2ee93cd108e2124415888109a61d3c3a5839108f620ea93bc3d1102145b61ea8763028542b61ae8408a10f19ac2284d0d964e1bcc6865057a15a11ac23290729d530de4754423380a608ca3ccd1570f3108e60178238a0970fbc8b64ebb86f63aea6fec3d31bf932f608f8cbc839f00dc0e743b38766002434983a105653f6e01b931091ff0f2c9ee43019c860c023bac3c30ee90bd60e382f4919b3f6c47f820111993f6e0fb81fb118d3f265cd8201166524e60fd89389f8b412c7e28fdb057e3f22825d057210e412a49bc3cb0e9d23f647e8936a4d3005400580c48f0b04743c2525f8bc21774628525d8bc22a7a631d3c3156d1bfe1ff83b881a7034c63145638cf2189227ec4ff09fa1bfc02084408ab3158c2ac428b85161a42856d07708be41f2852d0a508be42b24d7c9af087d2fae5f585028373049c0dc5257803a003c060413b81f604ea922c20d248932861eb82af19420aca927c5d70ebd29863558d7e8ab3156453050f18852188430b87150a6531c66389140a1af10a431086170e2a14f2867d0cf21ae117c878524584220aba867c46508d6433a91cc5b30b62355a2b1c5630aaa299a5cfc69300111e162618b9e82bf1e140af4325a3ba10f43b88649064948be7928ddb1e8a46747a0522b8bae46840428718a45318f432083209b8b371421f522586fa1da290fc70d203d1ff640f87fca4372afc56482d915d548662db85b30b622f224d7c047135d311e2a58557188d485654f920f83f629aa50bc5b30b62285a8ebc54b0aae36926e2c3d9026201040eb42ef85da0ec41778dc49a9b070c3b4871b0bae16b25f6c2670a652c961068b2497d747741924bd78ac23532058c0b1004d2eee308861f0d612e7e176932697130c5c8eb40cb819607f41018b88926f24dc0fb890e91fb07f410188fc972316d42db85b117ad032e0658bea971b00f45f64b25841e09c24c7cb25131e2eea592c1fd04062e42065c1f7173d026e065809b01962c941008b8c81970814065409b83f6026a904c645087946ce1d2839b064d2f8e5f18bea862315941884b7995ca1bb457443118a96155c5bc430b86220c2a4d7c3d7008201144d74a91a3662a426b4c54b0aae35a2903c615098947ee37693e0a3eb3f941934def8c824be253bc06100c637ba536ca77040607f453651e58b6a16cc61c4aa395462a9a8ebd1dd063214028e6c5b50b6635728e4c5570ac22bc282bc2c1057a415a843c2c7210d470e30a86090e01378610682131bc12cae2b28557165546e62ab8c488a5f088429742c3816a0b0a6f0c6230c22378214fc27f0dda1a6c14f51b395120b6454551a39f320a6c819519d805613e26c8c3e7067524be49f892f278625426a5c5610aae352a5f2c5b50b6616c46c84a5f97ca297a8c5c59302012f960fd82051521297e52a81fd14bd2f8e5f282d917c52a8e8c58aa28ab3156457851918dae09d2289c5dd0a252b5e1b38ad694e300545384bb98d360f2c5dc518b85b22a82656c3cb195945c62e88842a2df005c0058140a2db17940ad81e4a2d71884307870684770acc021823aa2d30de420b5143970a31540f98bdea27f1c14691909c846b1c2411a81d6a26b04a40ef500f83b61c1a6d3c64b0e05348e8078da71a45)) (q (ReplayFast.packedGroup 6 0x274283803908ca017472c8dd30e8a19dc1a6871c80bb141c3a2805d259a3c72162c03904d2091c3968ee2848f11940298031288506eea19885c808f1d149664039937a06ec02382471d3a11ac1628b8f24fe216c8d780470376091c74e846b137a0b1475082331d4618ac75780391c5e010c12284c7035e0c5c09f80f71c9a014c42e8357032e128228fc04310cd0b161628ea30c563abc1db871f1d610ede3a281d0858b10943a385a9076e167c2cb820d0e4a3ac47ab864b0589091e02389bd0376091c750859f0846083432685970e8e16a41db8f571d6218ac24cc71f1d5d0b163958eae848f011c0dd864d24e20b146e5919d1d55086e3a28e1483a319d42918712808f26f431581bb043603a442c804708ca1de40dd821b0f920d5c0748859008e119440986db0a0e014428f89450cc6375422381bb137a09bc1b984990e2e1c7c33d86c900a9011e10d80e910b206ec4de804703a218ac32c824708d649fa123cf190e563c2a122c62d08d64a7a0e8c7450e860914162864d076a0e8c2cb85a50f1a49c427f82b32491011e0dd89bd04de18ac0e880471baa198c219837d23ba3e7c5a1866f1b9d07464de862b04361f241ab805103760744018846b00ed07463a18f031e321c7c7908f1d0bfa07441bb8768843701440dd89bd043611ac232862b10ee08a41238ebd1e0614ec410424788461964028824706561d14106887b0a762c445a191951b9f3cd438f8f3896231d1c2d483b70b3e165c7ba8f311eae1c7c7bb487b8e8e16a41db859f0b2e3b0476a8f57240521de43b86631d7921de29d86631e0620865a18f168cc71e6c121c047076a0e8c7d1421b937a1d143a182450376090c3bc885d06ae4aec02889bd0376090c331885d06ae21648f9853b10f61964123832b04360ae478b8e071042499c72c806110ee3c0c36d8507253a01dc0168e3690ef1d1c7c248219e2e1d1c6ec8f1c8ef3208432c867e8cc719640288ebd0c563b543bc862d10b621748d78357253e00e425084c71c6606440218317027e03dc0cb8e508c571d143a18244848706ec4de82430c5619643a287430ef2091476a462b90ba0d5c02880770056180c6e7424380a206ec32c89bd0a76198c1218319062e3dd4722862b005a215e33f92cb2445090e028853b10f6386c32684230cb2091c19587470b520edc2cf8597041a090c7bb8f571e6221dc28f80011bce0aac7b2894510b247cc36d814f1cd2018442b48778efe47cc94486da8487014429d87450e861c7c121485780a20aac0428f6523c6251407b885d1c8a0d5c9674663837621ec6ea865900a2091c4de87450e8619bc33188570a3e21dc58889450e3e12646f882ab1b4e37b26f8c7450e86369c7b444998c9a1d1c3a1831904423da46f684990d612c460dd89bd0cb20144123887b1baa19bc331885710ee21648f992c090ef014428f832b1c3a37c403b8001005a06447238317055601544a2885923e61b6c283814f1cda01847e748578cb21d143a1877f06ae47cc42e86db0cfe1c3431582451ef9198e6ea866f0ce21d143a18f390e3e3cd4122c3191b4d090e6d38f74837726f4137820d1d923a9c0dd92b3048a108c0238dd50ca219c43378f291eba215c73086630f9221dc7088b110485198e0289264848b26f41378f0f00624acc0dd8ea704861f241ab9222848701443a382431eba198c122824705721b0c3388f29258220543c49222a5831c3436d42438e8e1d1433791950d860cac15c8242a56706ec4de826f1d4e01447648f550a761f241ab92b31e1e4aee0189222a5673a9c0288ec91eaa14ec3e4926586ae147c3018ddea4930c5c3cd4b1180c200ac0168ddf249238fa0ddc9bd04de3a9c76483b507562c4478788a908d23d045a182cf1eaa0afc75383ab0762114c0c68e6106b206ec7ae4b438e8e0ed41d5867122ae0b343614b11937a09bc76483b50746165c326878d1686499479484631e8206b42789271058a38fc6ef81df1ea20acc14c819d162149966ea89bd04de3a9c7648e530ce21e6c7aa83171c7e00b40ce8092968737543268423137a09bc7538ec90e8e0ed42d483b70b3e0eac2cb83b1041a39849328f291ca63d5c338879b06b23d741678f55062e0e0419b82bf1c7e06545a152658f1a011c1378ec9076a1d141d184631e82180c21984f1056638fc6e0879b032a49941b980931eba46547aa4fa38c0610cc1594e539baa19c47aa828f00a2219476449bd84f21a0410686411d9626f472987470e8a37543128fa324fb1b5c79e4fa39f46117c5084fa38e8a3a7433292b31e3a1c4c38a85070a4e0cac7d191eb24fa0272959ce9d07560ec4385833106a22792765c7470e8a109476552ad81ee06ac0c552a98e621cb47a452a7834e067c71d4dc1805600b46e052a58c9a1d143a1928c9bbb1d0c38f8ddd1dee13bc8e149bd937a3b8c6ea92a50d023baa4dec279254e3b9c22f8e99076a0eac10686411d7226f433382cf1de6339e15f8ce6937b3ae474c8747076a1d141d5862525520b3c77982bf13794aa63658efca54f1d1c3a2820d084a4a9477586411d954a9633e8278a5471c8c3948f591e824a362778700894311ac2504fab88ca11ac7814fa988ca3d02729c2790d02394a7d2c45f1e41394e10683b107560d3c13c86411b9a1d1c3a28dd50c4a10941d883ab069e) (ReplayFast.packedGroup 6 0x1b6c2b889f512a224fc49a89430dde10b4876491b884610a4094891a89f34f1452984f91227080c49344f9802600840628425084627b448989890132279c27c8fb298fb12c4461497187a23bb2316c62d00761cea331c0dd0cc524be0fb895690f725442da85f51092220449f892f0eba07f44c4468790f61a1a281c1af0a0525ae1c1913092b7256c4b5875d12e131ae3cf84f327ed2e3e4f2870d14812d0e00182ae91533eac45449fb9092220442dc85b14a124e600183b507460aba0a6c14d1f7d225e44981f7112d237649c940d11b924e61028938911f225c0fd888e927f27b40fe893e92a325440fe89fa894f11242534b118af61b6a529c3df0eb21aac88b916a91d315942ab88e8948f17d49ba8848944316d42d98a2088270dc420949158b6e16cc48a48ed8aca152c4764a398ec61e7c307862127ee105c95b883e943b183c3108703026a1c024fac4250bda05bc0c090d68b7b16f438cc6f122e5050e2eb83e1278a050c38c475987be1aac3ac49d387be4e0238cc6ab0e3123d647a90a485770aec3d049c9804a004c1ee80b322e204fc0eb49bd94a64c6a4cdc60f0c421c0c38389798b9e25d63b186ab27d925161f08702923f0f840ef491b8ba2140a482c5d527c923d6232846b214123c637688d291cb0dfc20b48d387824e92466c3c722fe2c9a43dc6ed10f521de1f9834e8cef187430780130042233443b8677039a23c406286b11f72239410088d30d3623d2472ca470d36266a33bc91b123e231c48286770eb921de466861d0c1e21dc48f88c70d62241434d901090ef2334009802111e22514062820110ee3e2a466ca1d122a080447248c78cb623c477088c7119a246a478c65b12ea23c40ff8ee113e925d610182011dc223724a2c99b0026008450e80c501323e2a48bc69b21d12336102891290ef026446947d9884621dc8ba8f1f084a1f6479d487b8dde272243bca1110cf109479e84231f491e262e48743084e10a43c4485b944a4f0c4d2485780063a347a88f651bc63dbc7664789838a1e2241fc6db142120862b0856711e120561fb90c28f8b41fc818829b1f2d1efe1fa92008f57108c3d5845b08c243923d5c4250846435423390fe8f3b17ac3c9c5cb0bfd1ae631986b8820f0a5c08347898bd616b23c3c3fd28251de62c891408cb7233432d4727852a3eb236dc423084a1a7436b82da8d3b433c231846d08d24342343ca390de2274a33dc4491ae919de2ef89168cc70ff48a846618d0e1a72328c5c3276225d2326c3fd03d9190637692808c5717f487646038da60ac2284c04f0a11158e317867e8a1300bc0cc807889970f4c9b640cb819625e2250c5c90f5510c677e87311ec10c767a287311ddd0b167988f770a123d1a121c65910ad08ae2038aa683a31c7c79a4137a4f62d0a02ec7450cee04da01cc35118f900a67b0871f1efd000e0018029191d000e001805d23ba00e202ec00303a2115402e41d1800600e601c81d124f908a636b841483a3000c36b8fa481433cc44848ec080bb00a42d4859700ba1f14369849a80bb0ed41d186ad0565000e02e8039005222a479487c51d1e47743c68463051e0be423c84c71f52180c2788ddf1c7e37040e6819d0142000c3ce8792834f1b5420a405d88ca00e423581a71e0500e601c805d03a23c3c02e820d0c9a08cc75380291ca61f120e8c03908da069c3a28f0b0452074478e42298e4e1c7c771862b1e31069e01482430f8900e6235803900bb08343208eca807311a401483b507563d041db8f5d08a6398401c85051d4e0cdc5a18f551d92011e16782bf18d500e61db83ab076249ec1ac4029807249ec0148047007209ac794846d08d63c9402e8f028053069c01c826b008e00a479482691dce08a479882c525a508a63678f3c805300e41358269041a08cc325831d034e19e411582291f1e165c2d291e709f610dc0188eeb1eb23d042188029099510de9548ef70e563ba2218c191249a4a9a0d3c31d008e00e4134826b041a3c0c7718f0f0466192c0d3431d808e00e4134826b041a19346ea82330cee3b9c7c38f28858b21741ab81a3000108ce3a38745084a158a0d3c72d1e31017601c826907460ec40d3878c808f111c01c826904d60e8c1d8805d008e118c454878d1e82069e27784f10646198a0cfc3a3075617f4207871a808f00e4135805d0e8e1d1402386510cc219747ae8f550e2a092c3614047807209ac134805d1dd6014c0cf864b0c9a3d6478787230e5e00c47ae8f41008e141c293809d250a39820cfc03904d609a402e8eeb00a6111c3a2859f0b4a069c7878031033e3d643918f5d008e141c04e88150f1201e48cf8527033239820cfc031007209ac1348eeb0e8e1d143a18da70e02088418e84c71c7e067c03c8781235e3a0c2188f5108f21ac20d3c03904d609a477587450e86375433b92a31eb9017601c805d1baa19dc0d3872d0e621c9c7a592a51ef9069e01c805d1baa19dc1348ddd1df50176232865700a600e4134805d086e3b8a02ec2c50072017411981a71e9212840cc8e6b0e4e3df42938046894311940298786834f014c01c87450e86192c0d3831d0cf612843c091af0e02131c122467b8466067c0cc8e3b1c5220fc3938e46834f1d143a18da680bb0b1478c805d0322069c0cf81991e1638dc72c84f30f7d01762328657240a))) (q (q (ReplayFast.packedGroup 6 0x1ed4074884f266639bc03085271c4a1c74163866f1ef1012e3a18e2d250e37342638f21048a3d8201cceb300963bf40018e93005e01ec3e187c923b6204c35d8f7f033201840348e251e7a18ac0a880391ef21b3413b41999dfa000c749802f1d66012c03d87c906ae39bc0cc80728c574a2c7d292871e991886001874507461d0c1d8863d0cb63a2a279d25309e60c7a30bc0031d261d0c17c82ff05fa3dfc9918e4880730eac1d8870b007113e607d917907364502267c4bb0ad213ea22ec01305660abc04291ca884b004c1fc828105d6133c63081c9076639ec0138a771d4902c61e68099232d029e00980a70161108e00980ad24e501660098059000d05864c78c3702c22f3202fc1271631004e00986170c4218d40e1845d00be20fc2b685cb27fa45ac389842326f617ac3c48b8f22ea1a1c7be442380be0c2431a845d00264ff48b5883f0846230c51e89d909621bc43158a2480bf017c52681fd12ae004c4fa8a410c6a117421285411479109631a845d118612c450b84f90bea2124440882b0c6a117402f8013147a109425b93fb27ee276408186f10c8518d631a8a4d107e14fc009856f0ada017c4938a3d03ea255c9bd878913ca2e3c528836523f518d6489805e8c1f4efc9fb450381ba505a252c82d1035117609a80130c1e18840ed89451235004e00988c2885303741fe91bc884f0ff49ac4425947a0b7452841158bda198a009ca110966293436d8821162215e408a845d0db6004c0e184b122e21744635886722ea176c2f6887a822b12cc36d8579149a004c2138429022a35342f688dc822b12cc3ec405f8026280a018c3f30e7500967e58f6b213100861fa919a8027004c461401b87a24fba009c03100260f4401286171022006c1fa828127de2e9a00dc6170c42004c1e8803110221c54252801b084610a48e2802107ee1e0c776840f231e2e3c4cd81150b22017c343850309f5017e009828f080200942129107226e419c02f909a822b045436d89668043004c00d80210c6a03ac05980ee8c6b249c49a892f1499129601880130ec61d64472899a806b02cc1564031918624d452680310026009430b84250c42108c42980b310c628744e4914922e2164438a8b11094a215c8788b8f22324374845911d22423ec431a80350daa015242bc9350026214c8b8857a894b109429f84a490a724d43ecc45d149900c6009893514721d8c46340138062249c49a8a4d0402004c47d473b86e24d2a018ca39006119861fa9130806319840188013126a2c4452687dd131613e45028a0d11d21d72330c031002624d458888aa894b43c447640318ba204d4252860f147224d45268a21038600c48ba85db0c421c0c73f853f13f617d2252c5d1026a183c31084230852129427d8a390e0512963ee85d1038600c48ba8013126a29342bc85ed111d004e00984a51135004e33084a50c1e004c01087d901824fac39d47d98cc2183c00993130e7708f41c184170dae09ea330c661094a24d452683f7112d19861c184a5126a29348a5840f07aa225c3c18893117a229445886ef0bba152c940462d8b6a1876400854b26fd12963078013094a4d741c186d704f618749f3823c8c3b12941c186170c1e006c009827b04f208f47db91c4894b12c400d8013004212941ea87631472398c98480c50ed9129649a8a4d09f212c450886db0a7e256a22ec8fb0402249a114c3d3102100c62cf859700621b5c3ec403187460eac0d3822908f21094211845d115211e4001842300623af473e8297131500c60018025084a12940188f311d02194c31644a58c62000c7aa8e891d92214c14b86608063195c31880310e7511760018025084a108c7968f651d1a3c4c7a8865d131108a630e87430c1e1ac42528229127e11743a18425084622a4502898b0d362832114c3a3075608a222ec45d0dae3dca22ec4231e26109479680251ea2117442b493f8026008407680c0894b1d0c4a1861d0c1e1ac4001895112f624fc4d284a51bf6264c70049a5800600947488ed113270a5c4d2497b804a0ed41d582d31eca385c76684a5058226c24a8c42512f5250e2128951128625ee796842500063a0470580251e620ed41d582d31d820a5c160897a92a325442148025084e167c2cb91df0cba108c70384791c4a000c6fd86d71c22262622e862c92a328c42118025094a3c5c22f859f075611324a1c3a30756069a49fca2d14261a6c4c9493b876a2d0a49ac4b3118524562dd84b7021e343242dc6ed1f690096461802509662932315c42d0c551eae1bc92e68cb72e6418f4025804a13e62ef8a30804b31f432d8a03004a1b3c36484f90d9a1eac424888104060814461892711f64f14313885a8f5717d43d58a108cef0f3c984465b804a0f3c33b44f994424f1448a402589f2009447d82051405009627c86cf18fa183c31084170cb60e2c33b83d50e06009233bc6cf0c3a185c9b686c2804b105c2f880250026108c1cd83d3246219dc29f850111d1196e2f8802500260fcc266841507a604e432d8677030223b227cc6c90d9a1b3c27c8935251e4fb42e7916a926b183c3108703082e0e0c49a8a510dde276249ac425084644ac876910908ba259a27cc6c90d9a1b3c63e84f91406183c310870303fa244c48d8935127627d45068a05140e0e4450449358c1e188438185f10846) (ReplayFast.packedGroup 6 0x103c2038c8480670eac1d8804724f600cc1a84047800609ec775850500663a9c7ae8331008d017679488a908c6041c7a04047800609ec76483b5075608fc36780471ea900ce3a283ab0762116433a834f0e290006000803900523b240018e89005e00cc02e8f5d24f63ca403c8f410bfa1b5438d8f5108020a5c31982e080f3000c744802f09a1012e6ef88051ea100ce7538051000609d4744802f076a0eac36782cf1eaa0afc32f809318da159c7a085fd0e36100416f4001807200a40018079000209d4647846508d604dc2fe86cf0daa1c6c20080331d4202740504033876a0eac16783b70066012c758403380060ed41d182af0cb2054415f8f771d22114c01786050065054602882de826f119423680031d0a3a8c7928051026e3d1c43282970daa3d1204ec0031d020a5c36a8f2c80973a740838498800349ec02e809d02a200a41d183ab061200040258eed28261c6c2598af28097004c014805d0756167c94c80670002113403c820f074606642fe857b0daa1af45b5859f0756113400183b507460abc660804b01da29e41008af48333167c2d285331b0900061d185970756167c94c834700ce141c94e9141089a01e4014803900060ed400081990af21b541578af901da48bc025885f197d06663b384b322c900061d185970756167c94c834700ce141c94e9141089a13b418481510052017400183b50e86064477681ad00021c6c1628357095a1b54259865310ba2bb41578af7157229e457792d30cfe1a64237865082a349ec02e859f075605441a3809d2531054602e859f0756141404e844d06122aa406e93b6813b11b42328fab1e4a3ce408381d080f300e401480791d2e017476d8655032a06642fe809d08ca054204ec59f07564a642b181ad10b215e48f985070a4a027476041999db61c947624151a4f63b0203cc003047e09d40ca802f00a219646db815106b61cf42cf83ab03323b1423681a5253201e459a8725028a06a47ed8e328333065401785fd05963b041db8edb033606b40cc419b9db615e429281998c0a39420cac0031ce90546001862f1ce9041e3a287430c924a3207ad27b04e9012e00180f500963a3207ac297052a378a068c003076a0e8c15688051275027e017824280f718c401d82972649012e14c8dc6806739a40198e6480731b5c0144033857e0a5c62c4029807200a479e803308c63d32019c0291e7a00cc7b080391f4a000c74983b50746165c4358e491dbe11546f982ad03be0a540e68ba8807300cc7b0803900963acc1368c8e8097004c0198f610e8e1d140258f790cce323c3418a0f0c49012e359823f076a0eac76f82cf19cd00ce0148f3d08ca000c74986570ac611940018e9300a600bc0dd40298026012c7c180390e8e1d141d583b100f63d3408380291ec219ac958863f10d639bc06880f50c4a392475983591fae004419b8443032a15ac46b402980f63d3408380031d2618bc0198e4902a21ee43f2804b1f0604dc7bc8029092a027c6f940298cfa18a4014409f80063a4c317847909263dcc14d92b48067000c749810700f63d343f784f10c1219143b88f7308f206646f980330536087419487b91c4a1e4404f4199820e01ec99d8f4c82a3000c74980370e8a1d0c10f81cf05f20d147bf410780f63d34083815108a639ba0a8c59f0756051494c41079e42041c2358f60820f000c7498f21007601ec7a692b11cde1eec3698e251ee63b7c08387bd06ae21ba03dc04b1f06167c1d583b10b4a14fc03d8f2102a239bc29b850d25c23acc1ac833708d234ca0a8c04b1f061c949a88f6080f7012c03d866b02a23e0a03dc04b1f0601ec0a8c7251ec101ee3a387450c7e03d48e8404b8b3e0eac22c929900963d841db8f4d0cea20e43a3874501ea18fc2348f20809711647378039076e3d340018e93005e013c0cd846d00f21dfc074805d04363acc1958ee4807300e477e804b1b9a3e0c39187291efe18847a6404b9dfa000c3a283a30e860ec47b084310e5a2b7c7a68f7f0e2a38b430484f28073012c03d8f3d25c200e47b0843115be148c7a640398096083c03d8f3d046619e401c8efd00063a4c01783ab076218f431f8f7f1e421aec3de8809107a3d3422b91e706a501ee009804b041e3bf40018e930e8e0ed43a283a3076201ec7b0866d0c4a18f431f863b24523dfc7d28f731dbe0abc17f8297194d01ee223804b1dfa000c749802f0e8a167c1d583b10b4a1194317807b1cde0d4c284878123b6467c30b821e80f7012c1a68ade80970cac77e80031d2600bc1d583b11d660d441a784591e7a47ac3e187c923b60d5c35d82391efe3d3430b8527043e4bc43178f6080733bf40018e93005e0eac1d880390656012c03d8eb3069e060c0348f3d23d61f0c3e491db06ae1aec11c8f7f1e9a4bc430b8e5b1ec101ee01c87470e8a0944035825d1e7a03d403d8f6108ca323a03dcefd00063a4c1d183b10c7a18fc9148f7f1f4a0bfc639404b87560ec41a8806706a500e677e87470e8a167c2d2803900d6019c79e8e6f00963e0c29e83330a2231fc69982551f4a119407a863f1ec1012e3a28e0e807300e47c1804b04363cf2025c0391f063acc77e87470cca012c3e4884f26660ae473780611c4a0b1c6ec8f7880973acc33280391f063bf40018e93005e1d141ab880904723d340258f7f0d76)) (q (ReplayFast.packedGroup 6 0xd61ee80348ca3175c3af86110c46380c80783888c43080c524453b8c4214ec46c45e78bce001a322c953124625cc0f9935d11ed190e1ae82e51ecd190635592448c7b0fd42f3463b86360e2231cc4c5269903fe26f80fe8c671b241684631835a0e32317c20f041a50fa312c213041a1892315c4b3117d111e2238ab488f716ec376854508f5189618f812f1bc1188629d88c5040623ba30cc8f3040a290a30bc2e51e2114462da8db88a13154c386873489e7265c16c89b289db1b4413a44af841e08441fe8634839f073c7fd44998bae247a003c00707ee254c25788bf11ee07ec2598a4887771acc01282c1057e3f1a0a9c6ef13a9001e00081530a1a004400f80190422084c1ea83b9000e45b40624185920224a40fb896c82a70eec0c28499082e0f4c1e7815309da1844311820d0e062564206d09d052e411a0a9c6110022008c311820d02a648c4381840d0a1214140ce8ff5052e3fea206c20d213a411c20690128933061420a440d852e13ca0c2c211042610341dc81c3038a0614494890103ee1d9c4b64185881a103c0e181c500220064011815306ee48c40c28e2711ed116624c86ef08b110362068b2512e50eee0049189079e0eec2068b250c422c944af8619041e188c109851087770eec257c15312e50eee1e983cf0c3e184400880230c4604e431887030776242c44888c50c2e12bc358819d20190eee1e7863100460f4c0088139082e0d6c1dd820f00320834319827506ee18e431d862f0c4a23cc28288d70b861d4c172887f110a1f9c3f08e9b11ce4d6c0c588eb25260edc46446258da6042c30886230e06004400f900d1ff2158c31282950c5518ee30886230e06008c00881390c3e006400f88a1139e25f446a81f312624a4c257818b0d6203144e1914f0132216c4e346398046004409c861f0c22083400f863b0c7222844be84af0d6203144e180991f2918ee10686110c461c0c28290468c7318443118703041a042c7f98ff10ac618945dd4633879e257c4b78959113218cc467463187a6083c106863104ea25b4107820d04ea18e231ac0dd059918c620b835b07a60f3c1dd8611041e188c33e87030c760ddc31e86310c6a1904100891d121a16d43a98565110a41a43bb87328c83083c106909d2266411c834802f01261b1489c463d939623bc2d089191486277c08585c305ca3cca318c631121518ee1e9896d0c73240410088ce8c6b141410086168c67042c2e186ef016212bc4b4463184022352317c903133a13cc4c085c305ca1bbc799462b818a3e22312c201095e1682310c4170c22083c108862312be25bc38186ef209e41bc86086c7059e431415f895c8a230db41b088cf12c6144495e835082a7083c10681528c2f1bbc48e45e78422084c1e89245173e0ee22d0c9cb0dde290a2b1c8b90dde228211bc8fd046e246229dc53b040a0804487453b923207fc4f8410587a20044108820d003e041492245278bd6006400f92d703da0ff4072452387ba0302288c20f042621da286c1c30e860f848c4450992fa1bbc4ce450591aa1bbc47944f392fa2344085890289db257c377896e89a317842f38da08933273c3788a3488b31bb44e3433d85ca0cf222bc22304e111362ab8640888f0b4c72180e0886f000c1da893b055a066636381988863005400580be876f056c1b0870d07de4582190c01500160c821d8c44926d50d3e240858909a90d361fe9258868b0ff406e81e88667156c21685b909b90cc616c91f8864317ac0dd80d903d50c7659391ab27990bf61e985cb25b60bf48a04301a2a237ac0cd42ff8de2135a17ed293058a202a170c5eb0fad0b7e2f59259002607b2165c82d0f610a9615282a907710b16042803d00250ade8a882b58736077212fc5c90bd60f848a092db285249640f680850025097603291d2805701340158072848b12dc2ee8514848717a4905423982ce05c4053423381da492a10fc68b011211da009c01322a5086e0098c6483bf004c63841d180262e320bec01302f906ee00982b681c3004c070419f80262eba0cdc0130d790666009830082ab004c31c415180261a8209bc013129104b60099426820f004c09640d18026507a050c013237d027e0098a92813b004c977407b802648ca03cc0130de901d60098624804f004c013403384de37ba014d1d10c2611da000c0290002067c019405d896e011e2dd8d0c80734c341a9825e806700e40198001008e1d142cf85a5233e2b0a023d27b007300cc33e80010052000c13b805d008e01d401c8003076a16a41d1859f0b2e0ec42d2846d08d63a147a48f0b0c924c7c36a9271063e38ec7a282b50b420bf414d8c5a80eb11b4774404788da3a8a01cc0030cfa09dc00183b107461bac190846d08ca3a14792802f008e1aec01c87b508b203a495c8e5c80bb00cc00080030e8600a41d183b1158610dc02e931f063e494202ec00300ba1cc47428ea30c5e027a02ec0031dd239e475c8e991dc61964028815500f63bcc363831c8097167c2d2821b1851011e77482ff1e9100e61d883ab06a23ba475180751e9500ce01c80010052000c7448eeb1d920e8c1d8827b005e00cc1908f5905fe1aec63987b501d2011c025927b1151012e76480031d12034462d8297052a012a023cea700a214ec3678f54806700cc001827b1dd63b241d183ab00ba) (q (ReplayFast.packedGroup 6 0x285432388e28dc3106c20f85bf27624f0a308c421083a184236dc6f109b11af600085ac8d7711448e9860900161102359c441099d1ac63b8902725051a1e7c985348c831724320467f887e10f400593288cab106c2108b270ca31bcc8ff46418ec217fa24bc497208918ee25988c08c5f182c23b4625887a482432487568c474cc426a4621801a110230fc655087d18662e583dd0f52001c8a04611892e20dc28a45e7a7861a6c443881d090d16863b38edc8a0b16ec2a285048b1f1a4c31e457f91b627bc9e089108ac7106c21086ed0b7647fc16e4527924a288c2d588c08a4716ec282450d8dda16ec26945058836108420f873f0dda13e69b7858e89bb17b49cb44d989b215fc26e4225844a1a0c13d44f385d60dcc6be8b5f004d13b6140839d05e20abc8c3803f004d12be25790e508be43fa257c46b08ca435224bc41f08421daa249c3dd0166461a22ec36506ce0d845a5445983764c0c0474447823606ea212c5eb0847054c0f6440d89264822190c3f906ee49d2180c16d282e06c406a80d901a10bf60e184f90b590b7e1f0922a858b417419b90208473009c09c813f015244ba11bc0dd05a1001e00382c48437001c1904211800e08e2107c00705bd0836003830083bf001c17e41d1800e10920e7c00708b906ee0038422814f001c0534013800e004a0cdc007043506160038eca82fb001c0ef4155800e07420a9c00702f9054600381ba81c3001c0704137800e066a096c00702a1041e0038136820b001c09640d1800e041a050c00701a1027e00380a08127001c04f4079800e055203ac00700f1016e0038074804f001c013405180b64a5a011c6e10eb5007e0eb81d9073600662c881ec800f25cc0828093117e007c00340118b6a15842ef8a46800f00442f8815312e6041400387690c22054c3118973020a004445f80190c4a1c0c0c8820f041a40ec826909d005e014403984590f0204a48ed81ce803317c40038211041a00d430f8611004600641ec82c30d62425c30c86b280331844311870300324272011c5f1000e1da200cc505040a08dc4fb4011812625cc08280070022006445a8211041a00d4257840c8033024c4b981050032007e00384af030a27fc16c89b88033024c4b981050bd6172c0e18019095a149c29186210f3a06ac000851d09c615da008c153012625cc08284970b9612cc01181dd041e0044108820d003e12b406082750da60aba011c4b312e6024c2f580110422008c00f839b0c5e111a24bc0070c22188c24b86250ed21c0c2d0909c892f001c4f888ef06de184431184970af615e409a81810e0616841c4906e892f23bc50585670ed242320a9c09312e60414003820f041a14341f083fb02a61944138415392e60414049850d07f6083c106815304e9103627989f082a713b49fb8007041e0834368879f0c7609c2049c61112e60414320856309da188c3128703000e0644107820d092e09d404981530d0e27da049c20f041a41a4823909d030a00bc049840d22721b14899449792e6041432085630c2213b431186250e06187c10685e708b2411c84e8185051e103414a91331f76125c358464192e61886107820d2321179e308856f280a04a493885008ac7001c4ff88f703f2254a276c611041e188c10693c127f61c1c31e84ed0f3d08de37789be800f184400386410c4608dc1be87030422083401a828f030a179c2b1909c8bcf18443118703042208340038035081619fc2b18ed4846f001c1e89245041e08346fa41058c4208dc4538105000d08de2f386bb096608da35dc973000e0f441068211055e083c36982748bcf25cc107820d0d76001c1fb85e71dc213b449c46bb93fe188649188bf09661882356c69d0611186635682050c32234434d88e08d6726144fb869b13d11ab652189970d362862350c3d905851a1e52181fd129919fe0e183dd231119e62da937f164d148e2e58011003e4504291923c8033004400c8023003e12b444f462587b21892337c36b11a5199e11289608cb741643aa905c8caf1de40f646558016474a241c69b090519162da86ef10ea200231ec3e1249d0ad60f581e90b220ad2315c4410886124424584df0b5916f6007800b031509162a08244854b000c15240b18b8202c229dc1110b79090e2b4824284bf143412f44cf8b8a133a28fc1a90a3d067e1d3819e891f01943cc421f891e087a21bcdeb1785101639f88fe880729c46e143afa41226ba0efc3d903bd0bbe1d782ee86170f3474d42bb826a3712139c0030615084e1c08d10833f0ed40cf41a787e613320c2c1851342084c1e883dd034e09cc45388910c56080c45a42138426084410682ad016622fa109d2450d5a084410682ad0022007c05f8213034e09ce257862b046d084e008802313724db41fa84370c79069e48389a7040618ac4d94185841a08444d088bf006a084c0c28611041e188c315853b0c8209cc4918403080a06f410181a714862c9439f838106f6275438185a113be460c83482e5057621fa139c273134119061ef864084e706144ff4213830a09cc1ef821284e7061432082138c561da20d3c9651202080c4b64185842208341e892450d26002445f80350c8a1d9c368818507ee069a0c2c211042600041dc840b04e60612322c20d042222fc01a8ee10c89194e1dd8fe7057a4192312c3810c49) (ReplayFast.packedGroup 6 0x13562ee84d48afb47040ed9405113a15f4496457f83b650142bec39d073602b40518244816b241405a85d51ebe046c3994523824e1e149f581bb02e606ca00fc01f282a049408d87bc8a2b17b425d85d1038607ac8a882b7020a0eac96a44f98d361b821cbc3dd271d007e0b79413282a007c1d2839b01b245048c581ba83c717b43de81eb0a460ada018c63b1496078c2d88a3b124a00c427c81e3149e16cc1cb83e11402076c10288f8872f1d5451141e38062249427c8a4f0a2a24940f183968ac717b440a83f723424fdc1c9c00703d9078e0f188f903f625541c988c083c74fdc08191a108361e0c3238955147606fc2f0862311821f740f18446872f14544928a0103fa081446083e127f2158c465893d03b60e5c4a04563a342028ca1493f70bda041447c81eb01b2111a0f1d41902e6078c72b45238146041228ac031147d13e627c8a3e8a1b177c3ae44f98e4613e44aa85b5118206044f185ed0cc626ec1f683931402158c1b28a3b22e204d44d189d705b21bbc46944f9837e17840fe81fb0a46280447c8647147513562ef8a26872718ec525841b084217b41fb8815041a07b46f58a2f019228ec0bc81bb07264a6c3968824890f4f0c16c90b4883b130c0bc812125e50e5e2d9841b083e0e5c7b68480872f106c210881b105a183a1c9c41d083e0b2e2ef84a88063249438185ab00620b2c45693f7020604a44578f6d0e390b2e45d839305960e5c2ee88ad0836107c2fa875d1092227440c83dd273612021cbc63b116d0b2e45d8129024e0e4c4578655114500c62d587030c7600c432393c12382076ca02839d073602b4051824505960e4c50f85b314890e4e31d85b50b7e286a165c0910c76106c210841f0596291450d894713321cfc0df85e50d3620ec40b848685970244210841f0bba0b2c0df87b10e7e07f441d88170ef10c1e0b3817103750b2e183894e848b32f43de815103d100c638185ab00620914165872314764fdc081841b08421354417881d2342024420d8a2f018e288a165c63b0c2228cc2dc8a1a848b18ec12285af0afa160c5f2916709f22912122ca4f0596040c20d8421147613544148827060e049c31d82450f122732122c12702360494081841d048a05143dc82b58f7a0ad2165c63b084210741658a33146e250450a85dd060e075c00f83dd028a265428a91a927850b2e31d8393148a286c4a3850d015a028c1cb82cb13e5143631d841b08424fac0eb89cd07ba1bcc4cc84d323fa21121cbc63b0836107c04880ad014602cc0a88999068a1a6c4da84870fa2500a1c9ca4f0bba108420e830727d6075c1ee8393106e14540a2801f0f1224ca1c9c41b084220ac44084d30de627149e1897e860f02440598a231346106c20f85e68597054439840318e0616ac20d8421083a06fc2f280310a1a18442bf82cb0dea1cf450f8307253602441c98515106e20640638a2a8727056c11489e0860f106c210841f0206049c26a862313a220bc4198393072e20743be86f10e3a11fc14d83068e7b1434308841b084246849fb94190206111c26a873d10511bd62bf85ab0e06143430880310322106c20f8a370dea46849fb94190122111c39e8817090e1a4c3b193c48e7b17940df8421083a107c413883b03c61452165c031059628dc9ca89948597143430880310bca06fc20d8421083a0b2c8d093f72832040c22384d50c46078c7a988288597106c210899f016608a4077929b13c20324081904b059613522bfc5ab0e0614342bf86118b6216cc50a457f8e0616ac28680310322184441487b1083610849fb810309aa07f42bf46118a1a00c42f281bf0842107420f88271076145439e861103fa27aa39ed1a10f61184630893f70f6118460488103088e078ca0c871d146d078e20d841d03c5143601885e5037e18ec20d8421083a107c5228a33143646849fb94190b72111c08184d51052209c41d851503c73c040f180651c0900c62f281bf0c76106c210841f0e7e14348b393eb0c4e16bc048883b092e184440b887f0e1605140ad80310ef207f44cc873d14351de620d841f130e1cf44f540318062276c9e189828a1b1d2439f85e5037e108420f84f917ca1e6441d86111052056c286822913b913e631d8a3309f227322d5c7030c76175446085ab0fba02d48b391a1120a3d7c08d87330f6a251c5228779146627340df84f88f6b040c3da87b9149d1cce0ee839b0f7a07a415b816b0e6605423dec0d90f791f0ea0b87530f7b035401347b98842250402389328f6b17743cc87b183fa27e23ccc1bf03fa27bc27c89c08f230ff407081e88f1316ec32a47798c76178c51444f98e7e106c210841f0b761bcc27c46238836108420f85b10c451c0e38188f88eaf1d4c1fd85d103d245440bb859d0376116439d475381b25042381c1970e46249420e84210bba14548d3884b040a1c0c50087530eab1f74460475394464684048942927ee0f842eb841d0842177428a88371032141c31d841b083e16cc24386930ebe490427a8f091e0a184239ec69b090d1c0e2ee870313f216d42fa47038bba17d42d985b50e051cee04f92be8e67167422c420d87a60fdc106473187ee006497b472d90564efa391c63b14951c7620d8421083e1c7224bc421083a125a38ec5b9094b120425284d48e07287c3ee88ba8a1b106c210850c8deb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b420e8475015a028c3de810503d511d62f6841d0e360ad408287bd08e920de04982b28137026c0c08b6505fb07ec616417f9ade185c685409b81362d940fd820115d630b42f884c31781026e5b28aeb05fa357c8e681fb040205fc04d8c171856308c1b385650bbe17d43ae884917ea20ac44083dd016645c444881d7184a040c37684d923ee11f43498db5071a3e720bfd1cd1ace229c5e08d7b0bbe17d43ae88491972220442180b3107e165420e8de5056a1ef40bf471b87b204c40eb42fd96ca2bac0fd8201185a2f040f1c5ed0e864f142eb91a12852087c17e81e2898717b40e187690e36175c1f091a127ee50a40f18121247e0bf4261821f01e111d68a883a7106e0ada145c4750515126611e8043007e126202cc28100b1125e1bf83d10442125a45fcac9153e033457f48bd9006443a3a8d1b717d9194e8e2807509d109a68ee8751055d0866300828104d209348f0896104320bd409640258ca60092137c3d10d5637e413782ae8dcf1b9c29c48bb8bbe4e2245cc68300b50ab61c1827880b3095c1568059077113b614083d1248e1efc3638269055d0ab6179825909d909ce13982ac916f0eb4080807a81a73f9406948b5811a502a454c3f70f0606041c5840e8e2b18348cc46e789821c5233ac67523591b962b28b3284cf099c29a46cb8d9609e20e7c07b039d14de1dc86e70dca14da2d3c5a7115122c69a88532915f071c8ea48ad8b6a16cc5b848ab8b2621649be85328dcf169437383b8811f009c10c808e915313043738cc500b5229e2b28b648c9319a48d6434987ae0d221d7c43d0c920eba452c4bb0a6601a493c48a38bbe11bc25448a1874e2ad244fc3a7282522763c682b08d0f05bc2f6868724c1226e0e38e2a80fb01f453f8a6702162b4244cc36f15ad225e15982b1008601ea43bc3dd228103c6078863c8d1b1a3443ac08d08ed117643b845d10e9224e2ab8ce2912330344008c2a911f1c14437911e90ef117443b417b830605ec013487b8442451a43bc36f06d62d2243acb5906da33f2437d25b1a121bb468248678aca295242ec3dd03860ee466282810d85216e2ef8afe90ab215444a48598b264caa42bcaeb161a0b745824855a6f232ea429c5b50b622c0a427c6ed09ad05fe0bf810500f6023a41cc0a9107120fe68593711af520f6854845f216520ee36a82b0907302e408248378b2a023a419c4e925ca04fa374c4c10dd1130e00e84c32699203e140917d105e36f4407482f87020884a0344ab82e612aa10cc0a9043120862ab856516fd203e05480268fb711dc30d86130e291cde1d38deb00f503862f683fd22a207b40bc80e08e6316c42d98c328d6b1bcc619431d8d6a07dc18e8a848d6b1f6c54f44ab82d2009a227ca8b03f6296218ec7db242a208439b844f1042149c4108647160a1f6c54f85e1161a0c7456a444f824e0dfc3c293eb0152009c0b981b0885f177c9e640c78bc206fc066846f279a211c42488231076206425584a90972031c35b86b5085e10b4398880f089d20962ef867890431f6c575881b83fa2a7a40bcaeb10270814535480985ca0d749ce461786be185a3edc7db017a20162f884b480bf0f7402f47db8fb61fc657587e584062a123edc7830fb32a143e8c20114d513a600b800b027d03e600e80f909d11ee6a0482ab0c791ed61888dae828702ac3b081428eab06ac96b425f87fa097a26ac4d505991abe2ab8cca853b1f2c1de83e904fe0a747a142198172009a10bc21704321d5217fc55f05fd1a8e35786a300b51ec6188857521191e661fc93d08f130ff414083dd0ede195c3c880e102a237dc8a8465782ca046c32b477d873620d23bcc42d09011dce3c8859b02364bb23b7c3dd22451d5639686068e9717548d28f5f25ee02ac08d81510f211cf61fb91308e6f049405c929a8e671d147f0403180624512303c0310c0d1cc601888548e5b00c43b9472380621dba38ec3dd0bc91c0e1fa83d105024aac97346f5a04e1dc491e46e187b21792239c0e108e519be2ef8b748cab46943ed923f0156054c3c8463b86fa2642311c5650c230db4322460f8bbe367a2f9c6ef0cdd179e1758dd68bcb172c96d9141007a16be1fd8425010a49622d5d355277913b609684ec8afb0fcc1bb91308a4f175c4ba45059c12105a17fc10f05fd0d2e1a584d581fa135227cd3f702364684a1487910156054226ac0670315125e66a918e88431d9c265441f8c9210f2018c0310e46080c50084f900621c8c10085b7037a0fdc20f88f9282628fc26a854b08421c5c4f1870d092e1d8c7c044218e4600c410088f9083e0f543b1833e883f13e41fb8505079e13e40188723040216dc0de8421083e293c47c89d70e7e504c8c184d50e6d141627c83f700621c8c10085b7037a108420f8a4f11f21cfca098a3f09aa152c28287f1092e28ec444870d230645744f189d70dd61d2a27cc0310e4607dc4aa44d589aa1c8a018c63b0062292a1c9c3f70bda0e4c40a441ba2ee190a018c925083616ac01840bb815602ec01344db83b60e6ca09441b883600c426d93c1149d106e018841b09b715942b088de883700c420d85270b55106e2f985b50e7e106c210841f09f215f441d881709b515f627c81bf0afa16aa26dc481012250149f58a3b13ae268c1ee93d3083610843798b2723fa136a2d5c5571475) (ReplayFast.packedGroup 6 0x313c2b2850d187d0d9e0fd85b30ab217742a6836705f6147c3f9876d19f635240a7870d07da17d442387e7104e0cf428b8d27026a36aa3b6c3f722620d6c28f854d0eda04d4461850d07223332461cd3f1b3a3324433c70d19591db628f876c8fe745242be8c9f0edb15342ee85b326fe1db21b3c54d03f616cc2f887f30e2e062460e814f0e1a0d9c80f902d0aea1d8c4688c568fe715342ee81fb07e645242668c57182a1fcc2a38c4a8fe745c48a485b30bea1d7442488810fe5156662882fb0a3e156241dc0dd1c6a0d12381c035040216cc38185dd0a9a233c17d83f717c217d4424888126e22ecc3dfd14b17451c0e1008bdc8ca71d4c0bb81bb01dd183e6b293c3196503e6033875081e3468405193f707c2175c0e183fb0ea606ec04f817d01f21a7c0784559999e367c3298db08a3f0fdc8988f370166210c8b8929b0b2207b428f883a89db2c5c0834265868a198c2cf80dd07fa071477092e70f7e46f438184ed00ce1b0413242738bba183a01ac23b16e600d411d8273022a2bea139c23b03f630ea11dc23b04e629aa11dc23b006a03842f68273063a0d4ca148817041a1562087c36707860b940878ece9003177c6b34273847617b43318034847709cc11d8b3284e748540fe823b006a20047318b64824704cc0918272900307f411d8b65006a20042f0823b11b21d645a08b8710421d72400c1fd047600d45b2821911b1093e360824e84ef092c13b47f598c62ba211dc23b063a00d40fd8a5f1cc6219a3f9cbff10022fca17ec3f92441096e12d82d08477081411d82fc8dcb04cc091c1230927035c06d802680b3000c02c427387f20b44a108257013d08ee01a88cf1cc607ec3728219850209cc11d83f5226246d41e9849304321b1c01047c187a64a4491f81ba8edb4f0c4008caa84e702cc139475987ea44c48da83d3026a4a4491f81bb27c6036c3a8c6cf05a1194e2b2850c8c2f02642b1c46f01371bbc5dc4035806a026c5b9820103f62f3c61d8afb0ac604142f681811b3634541068d3b0c2e364a325c5b310621fd49eb4035806a2b2401a809b0be2192c3a88653168d1d460c087511e6d194e0fd80351815192e5a3841d84022eb218cc5550cf100d604d803505f60c621a9c20115090c6690a841d013600d43b184cd082e0fcc1a988d884df1d8c1ea87590d5625e415982af0f82192c18c88c304dd107690a809b006a1d8c266841707e6233c1a9d3c50f3e4fdc8d08e090d3e028c351941b0ca613a436180eb004900d604d8035083a1fcc1a983f7236a1db21a9c09b0fe6107401a820107ee46d41a947f391ba1fca20ec09b0be2107446588df03021d4453548df91961fce20e80350136237c5a08b8716662d7413f93c307961cfc0df83f11112222c3f9883105ca2d5c09a8b7f085e2dda46fc57d166d232e04d841d006a17c446588dd0bda08343a885598ab22c3455f850d15fd1d461fb85ed03da05e46f58e19041a0f4c08287bd037622a494d88630086164c36b857b0ea209d246ec1fb006a1b9660086e518ae236e2868c4491a3174409a92f7182a040c9d448cb83f61074465809a90cf219c92e8a9d0eba2a22465c1810afa2fc220ec035083a1db65bb8b41170e2c842d5d3c30d3602642d5441d84020d4e2b28be117a214345d4403581360c7420e8ee11dba105c1d38353016645c401a929b00860c5c46543539dc2105c76e83a711b20c7446780b3006a0d4c18b929a883b026c46888db0eda0c74059929b083a1b544de441d863a45c414785b3170e2d5c5ae83610839236e46d88d1063a026c1e888d907ee17b46f581ed102a103c0bc87bd012609441c5822d1075236e468818111b32ccc46bc1f7164123562b085f491a30c7404d83d111a2210c05991710b224a6c46a83f7020a07b445482512499235618e80b3253645c40fd8353137a1a4c59581030b66315c69a8c4a86a707ec18e9171165631142d985df0bea212444083528edb0c74059929b22e206048a4857d09d208ec141876c91a3026c100831d119e0fdc2f68deb03da20540bc87bd012609445d148cf83f608045cd48cb89d204fc00e876c84770f4c059803504764a6a41bc27f26cd1a8e9e286a50a4e12643cf869f00ea0f4c8da83f3082e468491f838b03761a0412a82748a670e9c2664355961a4f0c55f435398ae200460a4251844620ea118c35306aa0eb417882f304a60944096883680f7024c35182b305620a1403d823100b5099e1338532811f01ec04747b9807e1ee2464c3d72705017e1c0805e884b0fec21245478a8e2452284c281093d09ce973828107ea0ecc1e88272880b0dac202411786ce142201bc037022d07461eb81d0918f0f7c355875e918b0fa41f58c0a9187148438340a187b602843ad48a78bbe3112448c283050a11da261c5b30b622db220ecb5d16ae2dfc5a086f305ca0f7405993d327390cc61df83308137026c0fe82051666026c10288910be2060426188c3020a11741c48769083a2314453441d8bda12ec20e892b01b203b439d48c58e0a432c37786ed16a1230e18e8a5914ba295c5318a6911830d9424348a78e0a17c45aa8b7d0de2155c2bd90b6898717c453584c303c5224604d883f840a1c6e1018b20890f0f04243451585ba46ac217417f9a6205fc6bd4475812645f220ec5d10bda145405682b6820b)) (q (ReplayFast.packedGroup 6 0xbfa0d3c1a71a8d078e6bc81e30d0d0d6616c8cf883c732741ac81a70aca4fdc3cf93c503c61a7c33a84f509d2506c8dd855286b3069c36b83588acb23742b28d788ceb01d43408358834f069c6bc86750d0f11c45c2467581e21632319c2d918dd179e12580dd046e1d4c1a2849f02ee0a1c01380ef007e50fa2c6c8dd0acb07e462a45538e2e351c6d08daf1b12399c1d842ff8fc6163440f858b05fd14662a785188a77154c3da44dd814e03ba24dc79b27b6126a24cc53b1b0e23e2238c1ff17bd0d661c4825304f50afe3ea835884a70f842eb93cb093101ee692807b18a909466928a611b5101ee3a982eb06ea0fec2f3807b04a611c2122c687282908c646e824d07be1aac118824513a6173c38381f51a8e36a43198c550f4e1f8c048881f056614ec1d394131b5d091617c82311d862374126939511d22f7c59d8c5519f2327435583df1a8e1ee46d485cf118e36841228091015e02940a882510ad6137433a906084a3173c46386eb1a8e0b942e081bd077a1aac6d78e6704a20afc3d1887103a61cd40818f26857f208c3f3833b057e129c6c4425185ca0ef48fc88f30fee1fe43d087df04fa1592122c2b304a20eb41d3828304891ee63d388e7012236bc44f82b284632374126870703ea08c2131c26306b108c617c83df18aa1be42c888c7193a0fec0c0816d06f62324118941b25291c1e9ca8bde849b23744178707049a1ee46928d4706ca3274471cd470702238a3dcc8dd03ea1ee247ec8fd1b41093664e824d05f23b0c48081f51a8e31543c3834501ba36846d78e670e2e05ac0d6824f23760ec46c4490183ea351c471cc550f0e0d1406e8da11b5e399c38b816b049e46ec85884491b1118ce4718d46849b2f7c64e85d707c245048d0844701b61d4412686332789223e0fa8c54905f33e446e8707105e223a47fc38120e1223e692888f193923f63bc8d88911f4fec5ef83e919a20b646a38365013217041ed827f077e0e0475b8331037a1fdc3fc87a10f4a1f2c171888e905f334438388dd105e351c1ae88dd07d209fc16c81f518aa02642e083bd0f4e36a41988d4705ca06f43fb87f90f421e940e9810311e605bc15a48f39cce1c5c76c482f97be351c2eb93c107c245041ae8da9020620bc475c7df11e51c1e46e870711d634941ba81f518aa1d4c0b6941711f7035447081b091d723ac66848f38ff20cc2475c1f518aa06046d7809911e636a464e88c986f60c02383c8dd0e0e23743dccbdf27f63492383cbdf05f2175c1f0914123421ee422382d519391a96352870691070dd447542b58ad606ca047c0b30f7a0ad40b5808e823b0e0408e447587ba1dbc05981d701de046c249431f824a0762183c3070361047623a811d119101ee1bd83df04420bac441831f0dee047403d48f9878a3b4a47bc3c522021bc474348f3a2024e8c29d48ef868a0374049c16502d6024c07748ed86ba0c0a22bc24b1d7614241bd845691d70bac5b448e983ea2f7a22bc0db01ae115c01347a791c61e9c880456587be1592473c70d1d8e4eec4714475850211d2471c111105d1ebe3d7904a91c304740958026905f1bc43214475905e11d243eccb701322efa250c03d191a128492b887d24dd237e587815b1629213e25b884e91bb237453547d7897615a42e285eb0fae0d3406f80e1013e046439d48dd89662e1246cc69b278626dc44348d1905614ea467c7ff06611de62dc846f0ef1232e1b583309187452c1d3887a894f178c23784a68ea3036c1268750911f37440e9486786ee49ba3f9c39f050e2e92338c67108a11d661ec89ab02421d5e0dd81dc8e070e2413d46a38a6a14e426091951c7119c612e867124f60b42322c70d0c8918463b186a28a8f045c2a3820503f6357c17d8c3a81e31d0c9ca80f08a8f08143818117006a365c6af8d9b07a6151c68a81fb026a30ec57d8d9307ee05f48a4840f198e34ec1ad88668a8f00d408b8d970a9a1c0c2a38d930c2207ec3868c3b15f604dc69d4413879e104a381c11704022f3a2c7cd2d089234a209bc7530eae035409b873b013e0e7405681bb02a612fa0bec3dd016605f22b2c2af1d3e1d7a2acc6eb0b1e4ef228bc613174d0db61b68aca86cf0a1c17e4353877e0ef4655417d9bca15940eb414f81ba198c3a983450b2216740bb845902f9045e1028117029e2baa1a0c6d51afd053e08b8341157e00d41a98b070a9a17740fd814f0eba2c321a0c03506a62c1c2d98527161a0d0456a813507222c121a0c54d0bba291a0a7d1a10bae0f4c5d2808724ae393c16f93f70e8600d458381c30be21d8c3cf84f5029e0fdc97a8dfd07720d04538414f8ec615340c381a72042053c547417f81ba194a08bc03506ce145c6ba85591ace1534a0e85b30bea212442588190eee1d64698817f234202449de86930c7a1bac08b417f9af6143465c83dd016645c40eb870302fd1d662f88759197214346bd876d8e8603c68d0942901e2028c0a983448ca70fec32981e88eb34e541ee80b322e21da40eb8575111e1c0e6f2856582421ef4077455983f60d9c616451786ce08045e043678e060f4c0fd803506ce0864731922d06b603e428b85590eb2315c60e8c0110ce312a2acc0f91cc607ec2be8bef0432153446d8c0081f30f4c916936d01ba198c1a285910ca64bdc07c929c8a2f398c10c81fb17f6) (ReplayFast.packedGroup 6 0x22143d687a10eee154c1968334905f1c243fdc1f70fdb07f45e047d58aae33323dfc5611aa11ed605c87b518591ee61018b9a8f6b080c3848b9a8ef7151c59647098d42297c9898a6c8b1b07f45cd444f817230b217bccd9021f043c05c82f7181607dc22786471759113e5648c0b03ee2eb40dcc37f0be2113c2b881b8889f0dfc093929b083b06c405180ad09550bde17b810f017210740fe82031716143c60385151809107660181f717562b041ec81350586189c4498cdf1946143467042f7821e02e467d8c0b03ee4fec5d6410f99b202e40878b47089e151c3ee81fb04022e2a087c0b9021e1dec2f882138d422cba087c0b914bd00e61bc816d10223aa4464839d007102e605c810f042633647068ce48427043c1098cd90ef62d1c350841c8427043c56441558c2a3a52087c58d021e02e40aa8d0b12e231ea0aac58d021e084c3c182fb05ee32ac6908d191a4e055468a42f789620bda06cc01500160364062458d821e163417b8213021e1f743da458d976608045ab42f7821e2b52152c2f705490d063868d008427043c05c8d0a821f02e408787091c1a12fc1098d750e2e359c40087a3178234c4386854b0b6e17d442388230b1a35bc2588d5f1a621c342f88d530892129c45182c70f720d043b447b9a0d646dc885458d904e152c25b85130892354a109c58d28260e941cd821319151cd62a58bd68e13043c05c8e0d15d515363868adc821f02e4087854d0e6a1c241fb87be8e6b1c2409a81050fba151c5bf8b8316e60bec1c88b868e132d942a386a11781153608780b90a9a2bac1fb870916421d8c73b470995d615348b685468a9b2bac2a68a6a87270e4c01a454d8a8e153405e8a848a9b151c1e7854d07262a122a6c547160e15343848a850baa4bdc0818abf161a214c58283cb109e47f49b94709826a2a121c9c5d525ee0e4c0ee410f817208040878b6486cb177c46a410f87ee452c59b40b98172043c66c422d86ca1c2205cc10f01721ee41018d190bbe1f54116873517663454690808f0eda16cc2a58cab1a0217d41b288cf10a11f5610180b517651ee6087820516ad1ed62a38b568e6b08b42ef8bb31a2a3484693808f19561d742a48d0e845b007c5d9408f872e210c3b7811b0b2a023a087c0b9021e080c11687a3175908b63bd86a104062eb2087c10f017105562a5850c821f1ed425f87a3080217c42588203179e2edc2d983650faa2f7438b85dd0a961c343dc8ba907ae17d442587770e6a1bac3f687690d56231c116810f02a91fb6866838117451ee63da84bf0f46080c3dc87d58f461634a0983a50736084c5d147c38a96155c5e947b997ba0b645db871706ca1c3447f8ba28f6b1ee43da939509621c6a3dac7b90be21ed401a854704062d045908b8305b21db409a854b0e2e2d742ba8e5e8f731ed42a38203164204d45bb8b870a2a2dfa3dac6a1107d1e9e2ef8bd08cdf1774337471b8a8e1c6a0aac0a502a91e8e8b393eb015a028c0aa40b981722b223bdc547168d1c26386847a81732b5405c881327f61f92383c54714d51a7e2a58b068ceb15842ab8d8081731f9433a869f01720e0455946758d3e4c4c8b385910df219d458646a985b22aea34fc69f040a04d4532851514cd1a7e1028a688ceb2afc56e88c115f502e609393eb017202a40a881b0818b03bc25880c48a87170c39f83c30132150c9e1887f11121e843bd93d88ba706c408d81250f85154e1f893a085270b941e187f905261f7c181443b876e1fb421d4307a80a04a418342118422047c05345438d36026472093c285271cfc3fb87f90f422204149449b8e12126a211c3fb084514ee1ce92fc82030e740804533801e002c0c74505808a1102238c60908a10c6e22886ac85ff348c865425181ee4872087c0af14b501ee128810f00f606449ca82fe84df064429d42519af201ec2828470846306dc18d81b2845b0ac4159822d074e0a0c0a881ed03d2166c06c88e1116d01ee03d810f1af2398c0d3c763082e14cc137407b8962043c0d3807b080223743558d991a8e23bc11883651a4a09442a180a5015e05542a9858da82a1e143de45539a8e154c6d7415582a2164c2c881ed03d60e9406c87bd02aa04022a9c10f0122366446386eb087621cc40c88fc8a87043c6da8c9c80f712c408781a703c2100446e850300f636620d3c88f034d01ee118807a8a0b4e5408741a78e0e043e0d3916d1af2043c9fc8470821f33442a181e1021e0f6c0d385d30dd61aa46bf916d1b5235e45c284bf1a8e0d942a987fb0eee10ec6d794130f0a50541d285050f79154e0d3916d021e35e46a38365066232744718cf88a87043c1ed81a7058645b42a9450584263272126c76311c9069e08781a70ec6141447282fe834f35e40d3824d03fe06440878d9917be03c408281351a8e1c5c6d78e671b5215d4a0c85431b1112fea0b816d0ea60dd447d424d9af209342c642458ad612ec1224119a4d20314068811883c7035ca10411f85e2047c25f410f821e078c33a468784fe1e8233ac10f032212c40d345658ab6353a2afc57122bd154e6bc84f5911e2f7a126c191034d078e7a78c9c834f35e41268d98821f33440d381e3021e0bfe17d9142821f45b446e8763236a175c97b84cb0f3e184420b83e502061bac1ad8d2519f236a46cc83c305ca09fc08785b90abe))) (q (q (ReplayFast.packedGroup 6 0x11c5864315a2da1fc2187c4b1150906e61b08644833f0d849dc41578bea2344424405d8a8201720a7c2e506c21262087c4890be9031e1bf922c8143055c050810f102d028608780c70962151c59982f9021e045c25880350a8e031c2f881c507fa198c1a280dd0b22067c1ec8135029e1d64188857505c6096c26a806700d238f4367905d0f620eb405090f91fbe199420e926a833f043c2a381570e362d92087c10f03720be405c834502ca05ac06e84dd03720be408780b90cc6167c2c8859b01ba1e8c1fe9413038a055c0cf853f065a080c3e1812f22b613fc187831507720a1c08c80ee865b0be405c83fd28261cd20cfc2f9021e02e40dc83fd282609cc3d18157033e0cb41d2820317c21d745e743a59af61d746af432d9972080c5d4419f85f2043c05c81b907fa504c06e834525b203bc33185910f46055c2f883db092e10a437e86f70df6409c0838427046e067c336869d1aa6080c5e3410f818e06e41968135021e14fc2918c46821f043c196931327f6031c62b8c3b018e236a196c0c702ae0c8e3dc8c2c8543067c34841b983724c4c40241b98fe2055e17c8157022e06e4150811501f2055c17c8117054206e408a9149068a03742de82dd94e20312150c2f902ae045c6df8ab28373055c06382a103721f74126c547166506e60ab80c71f91055e1e782f906fe09341508157079e0dfc1508811231e0ea41d293e707560c8c0dc80c7089d0a860638a9e849b48b405c41b99c1a031c1268c56821f3004063c10f0dce031c09a81e10e1207f46bd8cb91abe352c2868d66821f1fec063c6e7065a04d40fd81e105f217c40878117037248543ee8035062215d416e80c683730fd41b884ed0825043e09a81b905f217c43a6810f26260dfc1e781f705422bea196c1fb03ee2c841e786e703ee07842f8837f0e9a2a148c78811074a0ea41d5832d0ef60c8e17c80b70a0e17c40978323036214cc8ad84eb09c217bc90685ad01de0224062432d83ee1b9c17c832d021d1dee0fb8bd88e9b0dfc27684168dcf1b9c0fe81fb0e9a4fec5b2474d8ff61b9e17c824d1cc6045a113c38105d6092c75d8dff044e009c06b8287093d07261ec83810392000c98746c19092220462b93c3187507261c083d905d63aec0e48dff1afa009a357c54b0d5d183e3b490ba8a1f01049bc44ed8e9a1da226ac0611c950d9e2f088a6839307241b3449787b610a437e857088531d6c36a875e883b00d45b78b810a1a2cfa1ebc5b70b662c6a1d6c5070e2e490c1d6422f87fa0714140822f07ae13b421443ad8be215d4188912084b71b0412d42e3875a135214fc6e70a6908ee9368248822f02dc05c81170476235c14f423b822e08ec09a8b330a0e0c442f8857522920b760c4871716ba056c90f429f822e2cca11dcb33042707f45b2411783f6151c08b820105c607ec54f4117840a07ec2f88a5f0426045c61040b781720a7c05b823b160e055c62881f717b908ee58380c7047607ec0fb8b1c84772cb41008b96818f1f74063877a82af191c0dc40c783f62e0a05bc29f05ee02dc16e84790476183c7db83cf06fe0934207850f074e10740fb892117c22edc5e880c717b204bc24b8ba2818f1cfc2d986ed085e211c42487ad1102154c8fb81570d264534063450f88f208ec20e81f70a1d183e1e7847904760dfc0fb831d0c1e0a861f881bf150a2afc09393eb04fe0244150460f83ee11e411d93fb15090b7623c823b06fe0f3c05c82dd049a103c1d288a70c1e1ed4097832306121bac62b856125011ed623c823b049a183c226c8a7089a315a307c47904760dfc20e8b9a85bb02e454f42a1961a0d5439f83cb0d360a8205bc29f05ee0b7430781f7016e2f3c1bf841d15f502de8b6931303ee0dfc1e787b51f6e463c1d380b70a1f143c5ec832d97a22ea45f0832d176d1ed69898a848f0b07dc542441d824e10749f5460f85ba0a7c90781f703f600d43ee8b2085bb0a7c05c82dd18760dfc989824d0a1e113c62b450f8ad6456a227c8a7173611362268c4a85bb0a7c05c82dd153d0b8e3ee8b9a85bb00d43ee8fc8854321fc44387a10f9e0b8c65482a0853f0a7c3da82f70172113c287860f03fa2c1c1018b970c4e4fec9f58bfb05ba313a307c11703fa2cb2287c0b90f6a0a7c227860f184e2c1c3c28d7303ee2ef4313850f196a35a42868d608f0b4fec0fb8bbc8c1f045c5b0444f853e1ed405c8c3503fa356216ec09111b10a7e14f81fd05b9099e8db8266866b0d6c0d842dd853e0b7409a833485bb0a7c2f087b5017207dc5e0803507b2049c0eb82dd089e21c41ec8035024e075c9fd87850c1e148c0dd853f02e606c41c0875d18bd183e0488ab715ca1fd434d85570c962222227c3d9006a049c0eb878515c206ec0b981b10702321a16ec3d9006a049c0eb809127f62ba46ae8d6d0c4e0c2420c8849103222043bc860e853f113c3da82f701720a7c09a87b8853f080c41f882f23ca214c01a83d9024e075c16e829f10e302cc18e429f87b2049c0eb809107d21e1414f81bb02e606c41ad8381090e2f8c4788bf8853f2a4454c829f15110b761ec812703ae1e146198a9505ba189c0dd888b17ee05cc3ff81b106b60cc2429cb950a2a2e4a41fcc57105f1ee49fd80348f6b1ed405c882e866b07dc5e0432d879609fc39f83f1037e155c9b986ed10fe) (ReplayFast.packedGroup 6 0x461204ac46f0de210b43bc8333089611fc2698097012a042439686970d3212e4303411f82ce047a0e3c0311801043e018810e8283177c2fa410f81423052080c03102022f040fb8c2c820307f419140b58282071c92a4031816a00c40808b070f06136c3f841018202043c05a940501224f040188abf15f60d5458688870d3620741e74101816a043c9e08031020202e42ee862d1619043e01882410b6e043c1fb85dd01422b5430e84cd161909060188a8483730284655410f8fe200c605a8245021e00c41808241006300c40dc80b90bba18b20dcc10f0062028428185dd0b6a1874680410f821e00c425880b5048a15fc0508bdd0372333c6cb86171b3d06f613f81bd0a85043e01884b10142043c187841d19550c3e2ee854b0eb9043e20e8d14806302d41228031061e043c180cd45060235d2087c0b50afe0914087830f806202d4187830105f63522180c37906010c3e05a8031061e34c44648c8a861f080c2ee8031096202d42bf80a1179e2ecc5db831f0b66140c2a5840107b500c601880b5048a0c3c6d882fb1ae90c3e0188241816a080c0ccc57f048a2f72018c30f0062334c17d8cb880630c3c18f83a9074a026405c82e5079216dc0de832b0a0e1c5c2ee803105f633ec1f6827f06c2152c38685f50332211a018c2e50bba27f46b38ce506c2152c386846f07da09fc2fa88471092212c3f388270f4220643bb833b0b161d0424287390482144c2248030874b0c3c25883a4875316dc2ee8345028a0ea417d8da30a961c342fa8847104e14646c543a98b6e17746b3854b0e1a17d442388270a32354a1d2cd9b05f6357a18fc4b1016a15fc5e0854b07490c3e10184010bba0cac25880b50afe02845e78bb30b66152c38683a90b660d140a282119082307c3f541b98172045469040498b9a1be4a0b875302da23242ce80d50422047c24d802701a201220ccc7a11df20e0c64f410f84062f7205ac0b5021e2c12080cf5f02020594239815082030ff43c881ed0236195c2cd8100821f02d4187831f037202d40878b070bba15040cc80b906a6043c05a81b9160e4fdc0818199017215041f4c5dd0b6212642fa43cf95fe4ef457d4199896e15042ee85b10bea21244158199065a0d4e33c8b0c865b02846558d191a2a1434693419987fa4fdc2eb942923420f84081811b174a135c14386eb0f3e066431e430f837202d4087832d160e50543c3818105be02e4200830f16190cb620085b1016a043c2ee8541065a17d4424888110ae15042d885dd0bea212441593f702061c62187cac92436439c56e41b9816a06e4187831f8f062baa187c1b9021e02d42ea8b0723ae12dc1e780b9061e2c342098aea861f45b457541b9821e02d42ea85b10372504c3c38181073602e48a081dd020602441878b0d15ba1bcc404430f957e2b2418f8adc8373100408780b50b622c1c0dc80b9061e040c9fb8ac907d22c3490d85f2861f0c3c1f48ac8861f02841a984010b62486c1b587190ffa10220dcc10f016a475c5838f5f09f20c3c1968b0d03722b72209d2f70206011a1e7c74b15d50cb60508ad4861f1be40b68772816b0c3c196810f016a007c209430f879e0cb408780b5003e475c1878ccf1b62367c2868d96861f0c3c05c84891ace368c0dc82291a7d122618780b9104a35ec1e98eed193d0f3e196810f061e02e400f93f728524684081811b01461ef40a892f50b6235d42518d66865b043c00f80b5065a0f3c6d58ccd1b3a364c8eb850c879f043c187832d19e202e49fb91a1020602443b68ccd063e3502196c10f061e02e400f83cf0d5e0cb42448cc8865b043c00f83cf0d5e16c418780b904e602d49fb91a1020602443b68cb119920cb466343cf892e043c18780b9003e09cc8eb85b1079d128e2178499a5c61c6224bc10f061e007c05a8497093233ac28a8cf4893333a41c88cfa892f043c18780b9003e09cc05a93f72342040c048876d19ee16c42a08cef19d20cb466e4489904a334a196c5f510921f7c40c85590c850c7e13f82d9077a0d7447583310c861fe437587cb1b0618f2187c663068a03742c8859d02d605940dd8459063e009a0abc3e91759043e0878b05021e0c3c90c8497065a1fc43c18b07017217740ab432d821e125c3f88783160e12dc19680a115aa044402384891619125e0878a848913043c73187f0889f02845d9441d8a9606e21a0c09905ca0d8447b410f821e0d04101841d1ade1e0c6d2441d8682080c087830f0a0e104e6c98d6f199a475c6ce850d05f636aa1a0cbd9021f0c3c90c810f0406104c1a0841d0f0609cc6678d9726ca1e9442491d70be910763c180a11a41055e2a0815686830d042a0878304e6055a1a0c5410f0609cc05c83450a0605142fa8847104e128c0508340882702846af8cb91a164d9440087a51092352c2fa410f861e043c3c18bdd0a820e965e78ba917a2143417d8be0821f0c3c90c83a5021e06045ee86f90bb602845d9854107b72ea45e08bad079f17d442887ff1195043e1879219074a1e9c0508bb30aae043a1d4c5dd021f2ea45db8bc1175a0d740878330874b0c3c3c380dd17ba1e9c90c854101de02442fa884910320c565e78bd10ef22f1a187c30f040612c418a832d15ca1e0c34f432d8a822c1c3c187f0862b12c4582830f0962028418a87f10f062c1c25b8ad50222)) (q (ReplayFast.packedGroup 6 0x177404a42c58b76213a15ac5bb2771013e00a804e828316cc0a041c9824e072214ec3d307250986410887884a7130c46e41c782ce0f5a0dcc8ad11b906c617b8cd6833f0a3c018411785f2045a05bc2f9016d059e0c8854682bf0b6414e414f8b2222aa027c01d08b1008e3a28022807723bc05c4031806207dc027803b0c8e2f1c01885e102be053c2da8561148d053e027814f26ba1d8c01d864717c1057e027803b0c8e113a0a7c04f0076191c5d14031806230bc0a780310142305462b80111889053e02780310ec64d745f8403b807633342ab815f0076053c0b385e10cf2334a0b3c03b0faa013c1ea80a10ec64d7420b833f1cc6053c01d81f717524fdc3cf81af0352506c75f826122420b1462e415f807606e20a7c1c7007700ec0a78b04820306fc564810115b9053e01d8af90076155c01880a1029e057c0b385e106a5059e2d88ad3242224dc444883106ca2b3a0a7c04f029e00ec9fb91a10206024419d8f4f22da2aaa0afca8d153a004454b414f807600c43c28a9e822714c434e410f821e468c14c849c821f4104393908482030fbc41b403b8cea00ec02781010fba2f9408785e10226291c02781010226043c2f081bf007608a41e980a10e0a053c1c1896b27de0f941e18d491b56362c67d836105ca1bc420c827f1dea21820a7c03b193d044e080804f00761f74196410f809e04043ee803b0062315c46d8c3a820300ec5c8810f0bc204040fb8a4717c10406080810f821e013c1c1803b022600c40508c15029e05d40d883090206315c5cd86ef002202c42588c30829f2e440188b9b18ae312c60e8111033d043e018815f17e100ee089804f006202841ea916d1cc61d8c408841726ba3dc408793f728324f143cf81af03521bac75f90211b76196c86f9043224200ec302410f821e053c0afc1f71745053e0a78c3a82030284080414f9736312c1a08c1c8227013c050815f0226053c2f081670452094c3ae8db1053736ac0b48d4884a717843ae8d2682cf044c0af814f03ee17843ae8be0829f044c0af85b308f200c436081411889044e0af8479009e00c405083d51cc61d8c408841726ba3dc438b811327ee50649e2879f035e06a4375941b21be410c890902104c200ec302865a822702840b3811303ee2f740a7877a8227312c62881131735059e0808be682bf013c0af87dd0062059c1298d970fba364c3ee81691a7615f464942538fba30ea0b3c0a1009e1f7468a415f806202840af810f02ce094c0fb8c4a84a707dc12984b11869094e0fb811100ba315a0b3c4b1179d057e027803101420f548b6876310224d7468a8bf103ee2ed45e481691795053e0b48bb68227053c5f4410f982a04060fb8bb2809f013c65c804f02ce04040878ae102262ba40af825302524afc04884830856225434f42538aae2b920afc04f021e044c574816715c21434571411382ce013c0878101234200c49e093f715c22b94081809106760c22087c04f02ce0404018811302be043c1848253056a352a129d3c3110e207444488310d360d543ae864b0bc20244a028c24821f057c089804f0062043c39a875c82bf044c0278167006202841848d0300223552089c031009e057c61585e104a616cc0898167020202842f883090f7e17d4424881910560a6c6b682b582524afc056885485373424263842d0de21c142698589090211fc14d876921da1e6c823415f84a6013c080803127824fdc8d081030122057c1844253809e059c0808031014230846818d5d0bc20f0c12993c127ee468491c8d571a96040c22386f1190e0b54695836105ca0c1460f87e282d31bc41b0843a82270284018810102ce013c08983091af64f049fb91a1020602440afc33b1add044e6108d031aba356412993c127ee468491c8d570206111c38c88290fce0edc69582d5190d043e2ee85e1184d02562a4875c809f07f40e381fd0062013c54f407382ea457a027c1fd02020c04018810f009e01cc15a8095061204260088c3c812b00c41958095009d01ce050803102020c04195834f021e013c9e1888b0ffe22244188887103a22143f0869b077e05a40ba817303765014382807318321bbc1f382e5063623b420282951bd102569e188891062221c40e869b00e70d54184404f821e0d3c080832b0602141c0b3803101420b2c15a8705237231243788191061210b404a8091204e0cec80c81090226013c0af8072812b252c2d98094856b04a415a42cb80620d3c4a5810f02020cac2d9830102d205cc0dd9405189246e4184809581de0324621846f085e211c4248823103220ac16588bb0cba02521d2c65127850d562d9842d0832161c23f434f83fa04049fb91a10122040c9e0832b0062312c617833b8b6610b42aa833b109217d42c3858509490cee40c882b069d0cae0fe8167006230ea18fc41b06370f9c8564301860200c440d430f8ae206da180c10102ce00c40fe830102524f0495f809118ae30ec9e1869b110e20749de8c44860307f4018925f02ce02843988301188e17d4424888118ae4f0c28886b5181d0c060b38031020217c48d080a327ee046c1f094190bae1d0c0e185ef06021d7c446847722b216b2180d3f72342046c2eb87430386087c2d684c50c2a1b7c3cf86d10ae20c6a13bc37b04ed09061cd8e5482cf12c4575803103fa12c454f40978ad6) (ReplayFast.packedGroup 6 0x22fc7e18c8302b62fc2027c0111af100ee01d8d671b460f4c28391a10ec60b7c92b8e4f067e063c45f8c451a7e056c7e1403b8076149c6d1403b9aca00446468d78806b1f344168718806300446b1401b8022351c0b48c54802300ec01a8813003600d400887e48037006c01a8011006207f43c48a9e8037017400d804e80bb013c05c8035002200c418e8b0704062c3454293f72382040c8e483e91609013e01a8011103500d601d805d03961f640278031033e4f9c3d58011063a2c1c01a807515a9013e02780b9033e00c41e8881100220c74583803500eb107456e404f80ea017201ac05d01421f4401a8201009e01741008b65014301740088031033e01d47708763161901d600881f7153d01760d3805d00761f6202ec1a700ea06e40ab8141038e059c05e80a115aa071c0e981670baa4bdc081814102ba2c1c02e8b05024e153431141b982ae050403a81a703720574583885b0c5a02e20e9c1fb02822a7a0e3c14114d506e60a0921482af069c0ab8b64834f069c0088a84803702e42da801100620c7400d41a7806202f40088afb006247040088b0500ea00c4008831d07222c1a0cfc01115d506661cd81ec80eb067c0cc803500ea45b45e0419f961a2a14575852722da00c438341999af605045f0412787a61952001c1c3024e0dd4987800305f904b614083f90e66041c02cc28107f21ccc8cd825900b204b4157415d8f060a720abc03b040a2baa00dc01b160d05063ee8034822f174489a410983ea312a078c70d1a6103268e992d900ca07a205bc15103d502568e9806501dd024e2c881dc80eb4fe401a404fa2da2e1a01dc4b1006b00440b380351706024c0b38011007601d410c80a116ae00440b3804f012a024c01d8075043202841e9922d26da00d4064838b016e1d443e040c9812600ec1e98eff0022059c59b40b7a4861c5c2f88705062215d414d86ef223901d6008811702ce2d5c008809500e900ee02781f700750256008803502ce2e0c02781e1002200d404984cd07e60624731811703ee1d8c0b392430e2e0eb4816861111bd024e00881670426013e027809302ae00440b380c905f602dc0b382530281024e0ab804f002200d4078866301ba0d142c880930ca6210c2de80a1249a4fdc04a40f1809e024c008811702ce02dc078803502ce17c418885750ed21c1488f86ef170d03c69ca8011006a059c078815c809f0044084804f02ce0324599415780220932064ce63002200d40b3826501f202840648b5516262d345a785ab16710326731801100eb00d40b380c8809f00440b38b330212004401a81c50cc60ff406e83450b2216740499171026e013c1718075012b00440b38b8716e600440b3803516822e0c04a8b6a80eb0f849fb8e3d013e096c03a84288213055c0088167016e045c01a810903322ca4596925f0b66184430e8b308333004401a816705f6032633781b9019104260ab801102ce2ccc00881c702ce02dc01a82fb0211055e0ab80930022059c5998011006a059c09b815d822e117438b83890be215e442f906d2172490c5a28b6105b22cfa0abd171012625e400881c702ce02dc0a0c03502ce042633780c9806a059c5c1861d170d02de08b80b91645024e00881670076080c5b2403b8022059c590401b8bba1872008c0310022006c47783088037004418480310036069c93b801100761e0c6c58d37083a361200dc0110036080c6a94011816e024c008801b03ee1584084803107a20d9c2268c1518ae463c1bf812f19864a02008c093016e006c0fb80c90022315a064c3670331024e05b801b040600c401d82f901261e0c12288010281024e018803b096202dc00d820302ae024c064815d1b1e00446cd415d84e616dc0ae81998b6e15842fa88491102460c6d1409381264bd20aec01106ca211c41188a3089236c20abc2730b6e1cd42fa88491102460c6bd40b7806212c400d81f7040602dc4778e63185902de01881a70036042405b803a821307dc0e58322816f006c10185b705f6200405b8d4b0bea21244158d5f1ade044408440b78036080c17d8801078a00c435583df0b6e09142e78735118e17d437588471092208c3d287df1abe359c05b80c9282e03bc04880af014a074c0a8810303d20e9c1578215066a0c0c69840b78cf6228a00dc0310036023c05b8308828335ec6b783191a1502de05b85e10062006c05983dd03ae040c16191c1272a189c0a08d271a3a10644248d1510561bb41994141816e1784018801b2382050418c80111b39050605b85e10062006c05983dd03ae040c16191c1272a36ac20c88491056366c2aa8109885a1b6a05bc0310036023c1848031003602cc1ee81d702060b0c8e093950c4e023c05b8367182a0c6408440b7982630e462191b918920504378884910560cca00dcbc709622f3c0ab8ba3006202dc00d87ed173502de2d98157174600c45d68bd1173616341b280cd1782211c93b83830f5a2edc9e7904b17c202dc0088bb282af2f1c2588bcf0ac217c45d182d5006200ec25888ef12e21e9c0cf85b30bea2f045e88bb7108e21244288157077a0dac00888230fce20643ff840917c20f7c355815d17ba0664a098bd9074e453418a415d85ca16cc108870d094e05744328d9085ab06040b688c90abd07461ba81d0859723d4203905684231c342a58210812b)))) (q (q (q (ReplayFast.packedGroup 6 0x347c5ed8dad06d6460c43f888b0fce1ffc0fa8331189a33cc28183451a86049c7b1401b802212cc03d80a9051e1da405e81e1016e0dac00d82b90a060d1406e8663024e1c5c0b2816b1fd603bc2cd8591219a029c02681ad0352448480a854f0a8a00b403b877f0f2a033c03f81191b51006e008836b017a01ec089804900f2006c1bd863282270044093871706b2427a024c01106d601ec14780491b6633e42438d98817b004427a40ab80222f7a054c0a9002212cc6d740a9802202a405584b31b6502ae05580bd230621fc44588230ffe12cc089836b077a12c40088cd11b4236646c488ef0bc611bc22484a719f212a416091f88227004444740bd802212cc5ef40ab802212cc69240a9802212cc03d408780062c1ca0a811f282500ee02c8003160e02842e5803b282a504c1cd84ad173900ee0018b07014202ac2b685e90b9617fc01d8059095a1b5c3678b9d0dea039c1cd839f059e49ec356403b814212b401d80a10b96000c583856d0bd21b5c2ff403b817a02840018b070ada17a42e585ff00b202ac38286f50d9e00ec05481a9247a450412080868153031c0898308807702842e58003160e15b42f485ff0d9e02ac05e805900764b6c1cd839f05a6021e3829211243602a201dc0a100062c1c2b681b3024a06dc2e585e90bfe1b3c00080590386393c0ea91ef018216b404384c102b60e1c01d824f23a21a8a0adc0bd00062c1c05080ab0e0a15b4000805903860dec16b8aa3008e02a2063c0c7117a200c85e87292251031e375884d1006444439790be817b000c58380a10bd215b432040ab825232eca02856b112a02ac28740a981520c22055cf5f03664bac05584aa8177022406040b9802215946b540a9a11e11b48444083892a409a03cc0110e0a0bfa03ac011191101ae0088d8880b3008c0018b07014215b42f485cb0ece17fa023c04719321bbc63a40478dda1bc463c402387ba000c58381c3014215b42f4807903b602f40b9802305021e240238065212a14e429a85a506860a7c3048669088a1ab2023c0230142000c58385e90b9615b42ff807902e61b3c12d805905a201ac14f402380062c1c050807907ba076c05e85cb228217a42b685ff00461b5c3588047020601d403290950d3a0d6c5668af115ee0ad456c407580460f7405081db00062c1c2f485cb0ada17fc03c80bd0dae1ac402380010daa1c140b980170f52070ca0a83ff036e0e1c29b82a31122193c13a85ad04aa169a023c56d22aa0dec5594023991a028200dc011227d000e01183d90036031c01193fd008e02e4001801b010607244414003808e008c9fe83d900360a0400180830171011e9fd802395aa008c00d84210141008e011801b01422bac023807506d6141c38b854d153e11ec1fe8b0515fe15bc06483b115f101d6050801b161a097c54f404795d6008c0238b0d0dde1cfc1f581bf06d60ef456e816905ca0edc8e087e9157e1f7c1cc829102b5011e0cf802395d6006c050937b004647040ed9405073e011c2b780ba808f393c91a849f1565008e050802306d6006c1fc85cb160a011c23d81030e1645041ce8ab304960dec1a84023803602841fc8023161901660e183dd0f5202a402c40238b96070c1f093c1191a01d43b087f300461e7c35293c4833f4f040b4cadd02d22c120c7c3e702b505c60088db282cf004464e415d802231520adc3c70812234c2c1829282b30044668415784961a2200dc0a127fa006c56a41418a8a47f416240b980222c22041c13500222b9c0418b00816f00446924083802208b456d401b8172020c050801b01e204a467840838172055c05b801b010602849bd80f1020604a4354814082af006c05081df017203c40948d6e8173006c0508083017203c20a1d2d703da047e1cd8b9c81e3172c2f5923d0efa450205bc01b010602842e581df26f617ac3a482f907ba01e48e0876f228200540b580b700c60194078811f160905061e386ef063e350208fc54d06d611ea078c5070e2e1c1443780f120ce40a4883850b223a06bc2c7832f219104060088d468107006c05085eb0b962c341f093f700ea32343208b9d0ea9006e54f80830036047c46285cb02824704200921b0106172c00d811f118a05042b791c106d60f1c39f85f308122afc2df87f715f602ec080414186d610045828047119a040c43b921a8107004454d80110036047c6348141037e0f1c39f8ac711661bbc1b58afd019a4704a028abd012209fc16c83310be6201c3fb87f90b021a543d687d30f421f2c3ef80830aa60b2417482e70eea056435b82168283004417c87490e0a348c5638b0106d605a456d8aaf01ce2bf41bd8fd0823f006c575864701420f4c3b3833f0a0e1c5c17c87490e0a153458280e70de622fc7f440bba80a04a408f80bb02e206ca093c0111ce102e60818047896e15140234035802233e200dcac9161a028400d80750ec232349e091a127ee4f1404881030d262bec55f8b05280616e401a40a180222c2a03ac76127e900ee91386fe803700ec03a8b0d00361d949fa401b8022191c6d48229003501d66bd801100760f846bc814325b501760088da08077004401d85e301ce2bac1e9864700ba36cc62b8d9b1b5622fc3b381bf08de16e425b8e23067e1dac3d78d4880bb0f4c073850723424fdc08d87631e9e149c19f8e4f031e) (ReplayFast.packedGroup 6 0x4d8413382ff078206440bc84b1020a05120e0d36106b60bb42f382ff060e0c2418884b1020a0a9c13e804f028b056406e9361053a0bfc03d8235068a051408a81e1016e08b4080807f05ca0c0434d93c310fe1f9c19e820706721c3c3d0823f038208dc8c08e1f0d8e384a188d361060e05e2184c115068a4d8417685e7060e16f453880dd00f608bc91281270e2e031409a82a70aea09bc890430785da04541a2936101ba05940b58381060b03bc0dd802c85db04541a2936100f61da41768631024e1c5c890806b25b2118c88542eda6c205fc28181ca85c701ac07780410af21a72156c1271c4109fe17582e284e31a7403542558dae1a72125c42d00d500ee431803a847b159c0354227847a44ac113913c847b08f438f872b224108f689687212225089e392911e80d74f7c035420388a218543098202842741d47e2810f10d24212101d1d3002a005c31c41f78b3a17fa0d4c07506d20722008c01103ee081408882548023004410181a880472f149fe802283a311043db843e83970bc40e582a682af0fe40ab403180f61da200dc01b0496059a00dc2ed000200c422b847503a2006c03a40318962059c176822706f650b401882710d060c1c11e804319b500c603d801b042600c410881d3040209fc2b14077814201dc156863b02cd0ab603b83050da2230c0b34077860a1b5c1e89277061248b48c983a70962059c15691b704d201dc47a806a86130e0c0b34305a6ba059a181c56d03650a8e1fa883a84ff0a8c108427d87820f2c0e9420784fa0e5413f803506720ff410343018b7e0a749da869b02b10bfe0b882fd80f6028217dc08d09c50be628b847685ef473c8e842f5827a138c9af42f38c1a376a178c4b305d9042e0f982a68163042c05842e982ba07cc05542d785d20b5c1fa82f11d5a0d148e3863485db059c174ceb506ee092c1fa840f073e1b2c9e842d785d20b5c1bc837705da2cdc0f982d706ee4d845f842f181ba4bd41788347073e08dc367936c85e30fe406e92f5068e18d2176c2e90ece0b5c1bb84cb17450ba616b82e786ee059a16fc76702e10b5e16b841706421d9c0b342d78d9e105a16ac3f9274d0afe1fc82be851b0a3435942c98cbe4b7a162cac103fe29ca146c4cf008a453a139c6811171099e1b1836904e5098e2bd826104a31da414f93aa8407043410142358e7e05c210dc211041e0d7412d420d80f605c2103c23f0c69077e0ff80aa83bb13c412841cb80ea07fc0b441b18e2e049c89d41798156054e0fd812583fe013a082c6630b22210a07ec21b0bd6172c22381250f7a0ada07cc52d0fb616b2049d2091139019e2598ab6809b01340298fd48027077c050801307ee17b40f68179041a37ac40a81810f06077c1e98115020a1ef40dd91b503ae077402185930dae22a42bd826704e9004e0d883d30026024c0ee85910df2019a009c01301f24bd2009c013014602b40a8806780ce3cda07cc0ed00270fdc1e981d703ba164470c81ed01aa004c09285bc81271d4c0bf83d31dfe0fdc05681bb0166028c0a980fd05e20a3430d86130e26098a033c1df01f20a9c28f83f707a61b542bc82090396049c03392f503da03b404941cb8e7a077c1e98eff06e2194c11a80ed021e071a033c3f714e2019c97b929b0b2238640768ab480cf1c5c0ef873d0d9e07840e58401253a019c15382070af208243d9905b21164464074898c8363077c05040fd87ee0f4c0e181b11c3207b407e80130772165c97b41b187ee0f4c2c8859f115e4bda071c0e3042e03340d842c383f60abe1b7804e80230044778407b802201ea153c01111b90a8e008887c853f0044691429d80223b5a14dc0111d850a4e0088c08852300446c64273802233fa12dc0111a7109660088d2e84ab00445bd4253802235aa127c0111b5109360088d94848300446b8422d802236ba103c011040d08a60088c368433004460d42178022304210ac01116c5084e0088d76842300446ad420f8022344a102c01116a5080e0088d1a8403004468341fd80222d6a0fdc011170907de0088b1e83d3004465741db80222ff20e9c011196d07260088c76838f004463341b9802232020d7c011193506a60088bb0834f00445ea419f8022325a0b4c0111741056e0088c908273004469e412d8022325208fc01119d9044e0088c4081c7004468b40bd8022314a03fc0111b31002612583f900120ecc1408f23007e041c399807f05521b1413a407f8a1202f406f8f2307f21804004803f00fe041c179885d01ae0ecc140873307a2038c1bd917d003a0ac41118139002a1b34346824b22ae4774184869d1502044c36e86e30e2247a42bb411385e614ec08981870e0a1ba2089c2f30a7648dc99c818681c73c8c366824b04f102f679186cd049609e400482b104460fe41d982811e4600fc083873307a2180403f82f310ba14241bd80bd01ba109425a40bd8d9e02f405fc4b3165d02f6071806523ba12bc8b2403f8d4e3caa004c509010a00fc0e183dd0012199c096403f9e4600fc153824b287d00fe28480851e460a041fc8009055e199c01f8107017e0bd424940098d261a9c004812c8153172c8b3803a814f17ac92c892b041d01fe3a2874700b501e61cd931880ef00446a383611a49017e02c805f05da203a024c5cb135500b6027801b802202a400d84b300f6)) (q (ReplayFast.packedGroup 6 0x2e40c784d881bf042408893a903ea0862060c20103ea085a053c5c509e2137c2778bea811f02843b3841706fa2aca044c1f915d5021e3768a9c8047059c25680130112059c01185eb0b96021c07e923d228202b40518151033102260b384b30236029c02481310dc20f6496d85cb054e004c0e1808f01be050c5ce80c10806068c92c80890756147208dc0a70dc20c7206fcaa324960d32053c1a9011e059c2e582a70026029c551825f069a0b841fe811b01be0bdc11581c902fa2c1c11f81b91eb60e3c2fe8306837308fc39d81b882fb004c053808f0456059c55182e10b96046c1fe825f05ee06043eb83850dea05f20e4c1670026023c0538aa305c2172c08d83fd0bd6050c1a682f7173a0e8c06f81c30bfe072458381810a3a47c417c41c9854e08ac0e4873b013e3d6c1c781d3833a0c520e4c5070aed06e60e981c882fb1c149088310814f023c0b381430372018405385cb173a07541538013071e05f20dcc08f02ce050c2e585eb054e004c0f782b70bca45045d28e4f24ae0e140c58f2f0ad2068a0a1c5cb0bd6050a053c167247a03dc05381b883a72ab41258aaa83932ab425b8aab15422ac41038aa48373059c2e585eb0bfe48f407b92db073606e4229822c814f059c91e92db073606e41cf85eb0b960adc0d485fd03921b5c05388328393059c0dc86d702ce17f417b8270814f059c96d839b247a029c25d80c903a506e67e984e7014d068e0d181a520d906a6259816682fb068c0ce8ff68207174491f8756811f0c7c05083dd002645c41cb88430166023c0818591054e05f40d484e91e5e0c8410681c903720ad40cf432187f60604211800f008a225c3698573019209c218fcbc515650c76009838c863743ac18cc1dd22090c567ff81dd1ff90c4685781dd214d0c2687681dd22110c1e85181dd21550c16117826f21a9084e0ee90f88343436c0ee90f4805f00bc0d086b880af015c1098f98860317ec35e42fd8a0a13dc176c60904ca00548e842e3a6ee4ba496c918c85bb485c01542db85b608d409990f285b7443411790fa85af440c0ee90e885970b2c86c813321c10b2e133826f22190b2616490d9045e434a164c26f03ba43ca132c60b087211da123c19d032e3fb2120c15d03ea013a10ac3d90c6e1dc48fa421184c215ec307418f84a6092c108410d842a09040868252827b1bbc0c740c5818a0b2410a40118e0a004409e9006845b41e40ee908081a7043c11780d283a7074c116824704ca41ea09fd29b252204fa164c0c504b20d7c10042a38f761b34168421d84de04cc7d04169816e1bbc0b8400380062c1a074c08901d105060208495247503a6246847680af015c11786d72101015e02b92a104de1b5c83c405784da1b5c137823d028241e482684550f761b343698f9b1f9600ac3c0877f23b603a410e8057212505060b490330266050481a4085810a48d407080e4832b039c0728061252505a61648141206a05a411a903082d30a8c165902f0922122c0ca8e7302c605a423887ee82d339cc165902f0546122c248819502c64b840a08275092a3fbc7c681d9039a05a2165c14104ce40d2151c141206a08d41339031205e18a481b8141206a1c7c15142c98bfa40ea15fc00b08850a8e0c6903882831b5c81d410d821a05020c9c1f3150903ce2e5800327162c1a01bd02d227a405482480f3032600da149c1f501322364149414182824dca14ec8592715077e0ef8a98852f2a1c537829583ea2a9a13fc27f03ea2de213fc1df0dda2a0a0fbc59503ed074e83b907d03a6420a116d075045a41ca13ec769004901c6834902b066e44f2035c07100d509be234806a84cf11ac035426588ce01aa12ac55b00d501be037806a847f154403542378a9e01aa11ac46500d508be231806a845b118403541dd88be01aa0e9c45b00d504ce236806a80cf019c0e940a78266029a08dc2810fe500ee4d6803a8127409c04940fd823603f202bc057059106ae0d581dc80bf11d402f421fa2da1282103c5b90749031613380c48307060c06d8257057d069e2dd85c3034d081693c84bb116107f62ae806a83bf29fc0fa8ae483832a140fa8aea82ff0bf43b4416b854e15bc8f6416596ce0e220a2c36f06d9046610f8477011a03ba075c01d002e03aa08ac5c905f90416224806a81bb153458340d38f8a034c7c882971f4d034e14a8299207903160fe835d040901d613781fa80d301d49b08069022a0d1406e80ef01a612c4813839f00d64b642b88255261101d603a806905ae099400983fd01ba45442c8859b022a0d1407784b101a60a1c06285bd035a0462069d36100d20b5c1a28075022a099400980dd25b2109c15186cd07060b8c16e407580d20ff42078417073e1b3c2134069a6c2013c1a2811526c2037496c806b01de0704034808305961b5c2b882da80d30d1408a936101ba01a496c806b282e01d40e084b101de0ff48a885910b3601ec09784fd17d61da4093871709de427c203883c80d301d4117811501ba0d140a28a710b7a031408283fd01ba0d1408a807504fe07048a8859f0b22071435083d9135604d43ac83b901a601a426a86cd059601aa0a2d361054e05fc0ef8105a6c2013a03ad361020a179c03a9361020a0514153817f03bd04160a29361020a07ea0a2c115068a4d8406e816502d60c12082d361009e) (ReplayFast.packedGroup 6 0xe4089404d8b820bfc09c81e9007311bc9a44037805e12cc055807b0012452401a83f1021645a416f8159037a02da018c02f004212cc03d8009252204d40488159006211bc0b8809b016d006e00d84cb0cc21d441c54031896604e42be812c805f12cc258807e804312cc258807f09660bfc2df800902b21a6c9e18887103a093c1258020805b12cc004815880434ebc02e401fa4f6007a00dc02f00420bc400484b300f612c43b4801b02ea00c436986cd23da055c0164031805e008400484b300f612c4a1681af01be071c096819f0072056c422846f0b761a6c9d8402f80420bc4259807b09621da42bd826105860844128837305d6072c10a803921bd00b60ad81af0072245c0e3402180420bc403484b3006200b4a1680ca805b1b3401883f903c600bc168825701a200b2018c02105e200c2017c02105e201a425980db01ae00bc0688b2e806301a405f402d896600b2017c02105e201a42598b2f005b025c00d40218ba2008407686e503b1008601083f905aa0b34169849f0d7e00b425d80ef015a028c0bd809f013900b603484b30bde17440e1810301de0e8c07492af037500862e881c300d212c4259839f076a0a1c1448477005a03b405691410206048c12b86cd00420b8c2f784e309ee09c2016c39f225d00860c1817b0a5201b2004c4b30012059a00fd1dd04e1002600f86cf0d9212cc004807707a24c2420a82a7004201e2004c4b3003e1b24004817900f602cc8b88db504c5002600f86cd0d9e12cc03d84b1005e14bc13a91dd001202cc1ee811701de1c1414f915706110026259801f0d9a00bc13c837b05fe14bc367807b096200c40048705053e02e401684c902de01c40804031896602ac0188245048100be93d801f0d9a1b3c36484b3096200bc01b804d0ad609c403991dd056202bc052927109561c5429c404d80f619cc93d809300121484361860b050a1c0443d8094801301ec0048069023a02e417f4037896600bc00f86cd09620304018c4b300b200b2017c01f0d9e02cc1ee811700e9007e0178031096601ec3b4801f09620d6c01b8109009d00de11291dd24e2180c13d402f896612c400f803100f61da406a80eb051e00bc01b81dd009a099c058402f81aa032401884b30962024c0178059005a15ac0394037845a017c86a8909046a414413690e4805f12cc258801f006201ec3b480d501d60a3c04991dd005e42cc8408037121243e4829813304da02c2017c4b3045e00bc156856b217500be029822f046a12c48ee8191096600dc846911320862424369826d005e418a01bc4c709de13c40d6856b024e1c5c01b40eba20a0c64863822f21d60dec88d80930ad606c206ac4b3019202ac0188152819300c4259807b0ed2007c8b880758962024c259807b00ea15ec3138705012b0a7c1844075860a437c026827080bf42cc0ee90a880b30e0409789910da60d22018c01f096612c4018805f06fa0f4403b807b0166075c9488059007e1414382829f04c2068202fc4b300ee0a9c00f803106ee017c01a82e900ea205409387170af20824845911905823f7203ac3d126121b5c36a84b300ee12c407680d5056247741118271033615e202fc4b300ee0a9c03482e8806312cc03b82a7082e1b548c9931b07ee008605982e8803f12cc93d8021003e09e43dd810c803f00c493d84b3003e2cf4110852f0da61eec8439351056216640f880b3165d007e018802124f612cc03d84b1003e0044004837b006a017c33594250db209f411182a905560194075823903ae2cba02fd27b065209f200fc031096612c41c4805f003e00d202fc2ff24f601ec02f828100d2466c168867101ae036c05c839b065203442b5826902aa140200fc4b30002008493d807b09620ae413e87bb0652097424786d904ea18543098119044601d412285ed003e1ef42ec889a80eb0ffc07582a480630084259807707a20ddc98482a705d20f4425980770166210c0eb929100b202540778f93029d008693d86d7167a09e413a8223006249ec259807700420a9c01a8075004a102c07780b3014a0ba40cd80c880eb12cc03b82a707a203b4032825d00ea1b5498482e901d604fa03ac3d10566073c141819b01d500c62598030809b0a3c0ee826704de01d425986d7009a1eec93d810d85a2009401a404d8dae1b4c14781dd04ce09bc03a84b306324204881890920a609b413590b308220ac481f82af01da013401740b1a24e424487f890924f6417a03ac6cf0d9a444c84890ff08a6063493d9157204a44b482f8fe300a20af4962405980ee15ea01cc19f0496056a00cd3fd00b1004605081810032004409b80ab024a00640088137022207ea00cc06900220fec3a9801900720a9a00cc2e700f6004409b80ab22920fec8c9820d096202dc0ac807f02d202c2008c0750032046c17f87490302004203ac2ff003202ac08d914903020f3408681ff054d00661fd80230142194c3a980d500ea1d642798177003101d6009818102360bfc3a487050ed20a7c03a8575223d046e1fd816d2826054408d802300060dec2e94151897e028208dc11b06f205b4187411b805a0282088c4bf00590426203822c81fb0c1410990de80230a7c2ba80750021037e376819e8183024c2b8827081730a6c3a4829f0156069c06080df04a6096408882e515020c2c3f1881f0962))) (q (q (ReplayFast.packedGroup 6 0x405a022c041008a0272037c06f1e7e09bc786406f8266099c783406b805a2a7a02ac453023500be038812c803b023c0e192bf10ee16b402080ba8017029c017808f09be02641d086bd073647740008095012e0464005862b0c16099443a8015003a02ac0c3400b801a002c020873b05620f8a017c09909be13bc047878f02021d6c21983a1001a502c35e402b954e07fc53740258b5a0bbc1d08326800b0094002802f05b6048c0158059054d00ae0348099000a06440ce8055264213c424a848b00561af202cc07500d202640498095087a10fc306860b001a003c23b84c50d7901568048235200500be012802f024e0b22017c075005d01460698abe805f0144012845500124774069802e80a301440c8807501bd014622a886b013a01c40128051001240440e6921280a311547d3822f1f5a01c47dc404d80d202642d6812501fe183421e402b808a03ec8b1813a804b00ac21580250596099c0389124804b1b5c0158009210e0294335832924f601d43668afb0546092c0128ac4805701d4015804d000a00a487086d721d100a635d809b00aa0364006800b23a200a4304843d09ca035a026cf511e2618fc0c2402b8272013401586bb000a04f2015c02b000a149409e9321048d013609c8133005601bc035805101363d140028075009a015617e877080a34b8482a865925b21aec12e92e9203a12547ec91151f5a0b1c04080ce809b0674802402b826604fc01592e120aa4b649bb86bb04ba407402a84951fb2014416e8fac805704cc09f8f45000a026c015808f097616b424582ed088200340058028805719fc93d905501063eb404d85071e8a001402c848b0b5a14a42958055203a0cdc02887c70f92498c1ab8977005640147ec8045009a0ca209fc005027a04fa0a1c093012a02bc8e98609057d04fe15380950126187a09ec0690132122c09286bd0a36005e8e98451002e481a09cc67d059601c487441238246438411a90d28247099c09140f781ee08f409c810a82330464219413980e208d488540f7847a064488890fd03ba438c0348197033a408c80581ab09e2011407b808322c504de117813321f904b687781dd221504a60478059204d033e0678147029208ea067c20b0e5a1c8c3e487970492052c067412780e20b5a092c08f0132137c35e412383ba43ea08fc0710235047604d808f09761af2018c0312226099c86f411b823643fc13390d4823708d40ee90e482330034a05411780060374089c0a30211044604e82fb0e7504360e280a103da019412e83fd086a058a085d111046a43da029c05320ee09bc84140e7917e039c7e6410795f6077c12587050032484486d405b80b6041c15040eb897603aa084c1c1153d021e13f808703bd006612a81de80230064008410586020042081c14300210406982801081e70c0c00840a7814e0042078c0f3002103be9f9801081db0a7400840eb90da0042074c1950021038e38e8010815302a400840df82d6004206dc1f7002103660e8801081af0a3400840d585ea0042024c049002103460788010819b219c00840cb8dea0042064c5a1002103162d780108187190400840c18c32004205fc243002102f61a6801081731e7400840b781860042059d293002102c64058010815f26a400840ada7fa0042055d259002102969ad801081474dec00840a1a5ae004204fd26f0021027691e8010813717a400840998bee004204bc569002102562b78010812715b4008408f8b8a004203fc761002101ee2f5801080ef1d9c0084075895a0042039c5ff002101c62fe801080db17ec00840698bf2004202ec5cb002101662e3801080a704cc1339074809f19ac93d832905a101363048442807347bc28e4037802215b40048073156500d610e8fae806304cc13790e4805f0ac455f402d80220784004802f006200b421088be805f00442568021054e07cc017876700120fcc8a485a1082a1d3c1e98a8314f629f453a8563175100c601082a703e60024542803100220084153876703c2002498093690842023c01e821f01ce00d49ad92110e0a49340cb8fc0806b078407382a7160e06246e440318022008415381f30ece07840048031005a10843c980e70bd22c1c0c4814c806308fc0fe8b070bd24d6c3c98a7e805f00440489301005b008415380090325008600893f300370024559401181420026259807b02e200b4259801b009e00bc2598035001200bc00d80210966004424388d90526024405594050585004616c80090e7e006c01084b309620a4411481bf019a07e40b082a7026a04a4a02820f012203b47de815f0ff2232a004c02f0036008425984b1001200d416c80310522004405581ff054e036412291d3049a04140bf908080230044018825b05b204d4107821b027900c6008848711b2026405581350afe0312017c4b3096201fc25982ff001200dc259800902b212cc01082ff0d364f0c443881d00ba12cc17f85bf08de121404892bf0dca03ba00dc01b096600bc00482ff02ba004c01b401b805e12cc01882ff0b7e1cfc010800903c206fc1f7803925221f0409a864709a2024400d82a702b2052c1e5869b278621fc44387ad103a079424280e308de0b94343811e807300bc25982ff001200de05585bf02b200e402e4031805e12cc03d8009006202ac02682f1002200dc2e080bd03b6) (ReplayFast.packedGroup 6 0x1ec0f684531bd602ac00980710002000c03a82a7038a0024366801d10ea023430586130d1e039434282cf0f3209b444c8015012e002c1a583b8802b47b402f400b801200440018075054e004c44c800d00f607b42298deb00e2025c00592ad03a5004e00880710002003403a8009082e02cc05883f7002a10543468875011a0e7c34580e90db21e2c9f44011801a004400980770ced004e0048075001a0044000801f00421b54009827123ba006400b8083075e014200cc013001201d400680010022001c00f80210daa000c1538b07047e0092009c00900ea00340008011000e007c01086d50026000c153927b034a008c5c4801904ea10c41c6818123a5008e0018075054e007c004800d000200440038021038a49ec36a800500da004c03d80c315f6080c0c08a8502ca07fc007402180f601cc018808f038a47740148129075e4824028401f80ea003403d86d7004201cc04791ed01f9004e0048075001a001c008807b00060a9c04f802b002601cc04783250062008407e401380ea1b5c00f4011801a01ec0618001000e000c15381c50012004403980db01aa023c382807d242206948034011801a001c0018075054e002403b86d70022007c015401180220e3a003c00d00ea000c0118013004e001c05c86d7003e004601a8388800f009c0068001002601740018075054e00240388011028a00b40178007073e2e72016c013014202ac22983fb0059001e013800d0026000c03a82a70012051400880710002008c017810308a6001c02f811b1c620e243668798800f0024006807500060a9c000802700e200440098145005e040c03d81c50466001c04e402f8026017403d80030182038c086802d8712017a013c00d00ba01ec03a8003001204d402481210262458c013857701c200b441a80a102060e9c0198063005d009e1ec800d009204c4090802300ba01ec03a80090172009c36a8b9d0e6e21ea01ac01f00f60fec0c081ed25b20d1c13891dd04e900be006802310f61b4c59e400780ba0184003811122f500b6000805d038a002441c8038804f003405583fb001202f406880030026008c03a80b90dae007c1c482bb062e03d4138401f84f6007c13c4025801a01ec03a8003001209c48ee801902823c542188041018a062c0f54017801a060403d81c500ea023c08e80bf272e16a400b4021801a4d443dd80a0803b01a4006807b038a1af400080090d9a1b4c00d8003003a01ec3408683004209cc348828b11410076260801c804301ec0e280030c9a016c28e801d897a15da00ac00d07ee02cc03d81c5000601a428e8437019a006a008c0750196002400080992642137c00e400d8012000c153800d005a0222006c009153d000e006800900222c1c00186d300ea002400a91dd08aa08dc00cc2b1004d00560088003210e1b5c07e4003802a0044001937700ea1aec0048019022e08dc888826721b90066008800304ba4b64050800901de00b454340158022002458340038012004400180a3160e1c5c2a68018800701d413891dd002a0064001801100122c1c2a6800904ee0dec0734019826e042a00ac003002209c403a91dd05e61c5c282827706f632940da4003802200240018a8714de008414a401180ea005400480190386017401d8011019601148f7811c80330054012843d204e107c8f6803701261c5411380c700ee00641d7803f070d006601b8015004a10f438a8015004a107c8f680932412409c3b891dd036605bc113807700120064013c10f157d00960528077048a002408440178e2a188407c40158126026c0618017012609c400a80250e0a470c04991d102e608c2012c0170126014c01280050daa005c0498030804b024c00b827124f601bc03a80150012026c3498025005e455c19480650db2184c036807710ea0004054889b020a14ac07981b7006600d401e8027016a022c1c0830d19420a5c1fe8aa2807b04ac0218275008d00ce01e8084805f1a4c017801701260024a0a803301e201dc054403384e201d40048431101a1b6403b8108805f00943498017002a024c0048035282a484401780ad016e021c03b86d8805f002400880790192021a012c693053200940488075002a024c004941515f62afc23e801100f2032400c808721b500960488017012601bc1388075002a002404d91570652019436c861300da01dc43a80010b5a00ec44d852b157e03cc0db8079112e0c4ca098106802f024c36b80fd0126002436b80f10d9a1b4c03a801524f61eec8ec9351009e10c407680f3036e00cc8b7837f07020ac45518056802b024c04784bb09f600dc04d80150c92081200ac093013609c4061809301d604bc04784bb09f6055401b809b23a201bc00a8173114a01d402592530c5e14a2007cd7b0d36019a006c07500120254049802f00d601fc00b811f0f1a10fc21e841f0ee20034007860d0c1611dc262811705e60264034800100b200949088f7a802f024c001809508a602bc0a191d326ee097400b8613002a028408b847715f6077c125809900d23c6c35e407f80fe025408a86250e86024c00180990176114c9bb810d0406045c57d81df04963c6a05dc07f012a0454312811a80d70024035402f801200bc035c09f035a02cc035402f8126002408b90870322037c017800302261c5a053c1dd046a4002040d01b04ce)) (q (ReplayFast.packedGroup 3 0x38c491d80150da64bec00291b100f22afc007822d05b20b1200ac00d00160ff41fd801100e2005438b84c9012e005c36c4015801200341fe80a11c620fec0008011000601d4153807b01ee037404b853d087e168c00a4001802201a4000800d00f60024229810c802f1b4c006800b07fa0044038807500f6103400a88b500aa07aa00ac011000615dc0348001000e003403d81c5054e002435e851d02c602847188197033a04ec05380808017003403a80ab002e22d4008800d00e2002c03d81ed08a6000403a81c50029005e0058011001a01ec0f68453015601c40008075038a1b643468015809a046a005c011001a) (q (ReplayFast.packedGroup 2 0x44038800502360014006800b07f6004c008807500064774314932123661c0c00d4005801a002c00281e7001200440018075054e004c1fd889907fa000403880070d9a003c8f692fb012e16f2007c05f06361e2c1dd82c4800b003400583fd07360004009801100d201c4003800900ea000c1538afb0142) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30231 : (runProg 6 (evenMask 217) (s30231,get4 s30231 0) p30231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h20 h60 h63 h64 h68 h80 h88 h100 h103 h104 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7251,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),(R (R Z4551 u63 63) u127 127),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R (R Z5221 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z6124 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R (R Z7659 u64 64) u88 88),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z4763 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),(R Z5358 u20 20),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2661 120),Z6368,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z455,(R Z4126 u20 20),Z7789,Z455⟩,⟨Z1327,(R Z4884 u8 8),Z1327,Z1327⟩,⟨Z2186,(R (R Z5597 u63 63) u127 127),Z2186,Z2186⟩,⟨(R Z2993 u124 124),Z6535,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,Z4322,Z557,Z557⟩,⟨Z1453,Z5045,Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z6711 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R Z7382 u64 64),(R u65 Z30 65)⟩,⟨Z920,Z4616,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6166 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z273 u8 8),(R Z3998 u8 8),Z7688,(R Z273 u8 8)⟩,⟨Z1120,(R (R Z4784 u8 8) u20 20),Z1120,Z1120⟩,⟨Z1994,Z5418,Z1994,Z1994⟩,⟨(R u120 Z2764 120),Z6416,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z491,(R (R Z4185 u63 63) u127 127),(R Z7832 u64 64),Z491⟩,⟨Z1355,(R (R Z4920 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2222,(R (R Z5642 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u60 Z3055 60),(R Z6568 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u4 Z580 4),(R (R Z4366 u63 63) u127 127),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u93 Z1487 93),(R Z5083 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z6995,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7547,(R u65 Z68 65)⟩,⟨Z954,(R (R Z4692 u63 63) u127 127),Z954,Z954⟩,⟨(R Z1761 u100 100),(R Z5287 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2552 113),Z6214,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7724,Z296⟩,⟨Z1158,(R Z4815 u8 8),Z1158,Z1158⟩,⟨(R u109 Z2121 109),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2820 120),(R Z6460 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z510,Z4227,Z510,Z510⟩,⟨Z1389,(R (R Z4965 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2243,(R (R Z5692 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6632,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4427,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6036,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3498,Z7065,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,Z7625,(R u65 Z125 65)⟩,⟨Z984,(R (R Z4741 u8 8) u100 100),Z984,Z984⟩,⟨Z1826,(R (R Z5317 u20 20) u100 100),Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z6272,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z4086,Z7754,Z343⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4850 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2165,(R Z5534 u103 103),Z2165,Z2165⟩,⟨(R u113 Z2928 113),Z6494,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,(R Z4265 u20 20),Z536,Z536⟩,⟨(R u60 Z1417 60),Z5006,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),(R Z5726 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3304 120),(R Z6672 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨(R u93 Z1536 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z6082,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,Z7161,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7278,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4568 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z5230,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2506 113),Z6134,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R Z7670 u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z4769 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u40 40),(R Z5368 u20 20),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2708 113),Z6380,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z469,Z4136,(R Z7795 u64 64),Z469⟩,⟨Z1333,(R Z4896 u8 8),Z1333,Z1333⟩,⟨Z2197,Z5606,Z2197,Z2197⟩,⟨(R Z2998 u124 124),Z6543,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z561,Z4328,Z561,Z561⟩,⟨(R Z1462 u124 124),(R Z5057 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3359,Z6912,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7395,Z35⟩,⟨Z924,(R Z4631 u103 103),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6172,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,(R (R Z4010 u8 8) u100 100),(R Z7696 u64 64),Z281⟩,⟨Z1139,(R (R (R Z4789 u8 8) u20 20) u100 100),Z1139,Z1139⟩,⟨(R Z1999 u40 40),Z5434,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2774 120),Z6430,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z498,(R Z4190 u20 20),Z7840,Z498⟩,⟨Z1359,Z4928,Z1359,Z1359⟩,⟨Z2229,(R Z5653 u100 100),Z2229,Z2229⟩,⟨(R u60 Z3062 60),Z6580,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z594,(R Z4384 u100 100),Z594,Z594⟩,⟨(R u93 Z1491 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7008 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3759,(R Z7566 u64 64),(R Z87 u68 68)⟩,⟨Z962,(R (R Z4706 u63 63) u127 127),Z962,Z962⟩,⟨Z1770,Z5296,Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R Z6232 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4054,Z7730,Z300⟩,⟨Z1172,(R (R (R Z4825 u8 8) u63 63) u127 127),Z1172,Z1172⟩,⟨Z2145,(R (R (R Z5487 u63 63) u103 103) u127 127),Z2145,Z2145⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6472 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z515,Z4236,Z515,Z515⟩,⟨Z1395,Z4979,Z1395,Z1395⟩,⟨Z2247,(R (R Z5707 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3158,Z6644,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4444,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5158,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6050,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3505,(R Z7111 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R Z7631 u64 64),(R u65 Z129 65)⟩,⟨Z1017,(R Z4749 u8 8),Z1017,Z1017⟩,⟨(R u4 Z1833 4),(R (R (R Z5326 u20 20) u63 63) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2603 113),Z6280,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4096,(R Z7762 u64 64),(R Z351 u103 103)⟩,⟨(R u29 Z1261 29),(R Z4857 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2173,(R (R Z5558 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2942,Z6508,Z2942,Z2942⟩⟩,⟨⟨Z542,(R Z4278 u20 20),Z542,Z542⟩,⟨Z1425,(R Z5016 u100 100),Z1425,Z1425⟩,⟨Z2269,Z5732,Z2269,Z2269⟩,⟨(R (R Z3313 u124 124) u127 127),Z6680,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4518,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5196 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6089,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3574,Z7170,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5242,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,(R Z3978 u8 8),(R (R Z7677 u64 64) u88 88),Z247⟩,⟨Z1096,(R Z4773 u8 8),Z1096,Z1096⟩,⟨(R u104 Z1961 104),(R Z5385 u20 20),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2731,Z6388,Z2731,Z2731⟩⟩,⟨⟨Z478,Z4147,Z7821,Z478⟩,⟨Z1344,Z4906,Z1344,Z1344⟩,⟨Z2209,Z5618,Z2209,Z2209⟩,⟨Z3041,Z6550,Z3041,Z3041⟩⟩,⟨⟨Z565,(R Z4338 u103 103),Z565,Z565⟩,⟨(R u29 Z1471 29),Z5064,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z5800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,(R Z7503 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨Z928,(R (R (R Z4648 u63 63) u103 103) u127 127),Z928,Z928⟩,⟨Z1734,(R Z5277 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R Z6186 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,(R Z4028 u8 8),Z7703,Z286⟩,⟨(R Z1144 u88 88),(R (R Z4797 u8 8) u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5453 u63 63) u127 127),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z2785,Z6444,Z2785,Z2785⟩⟩,⟨⟨Z502,Z4202,Z7846,Z502⟩,⟨Z1369,Z4935,Z1369,Z1369⟩,⟨Z2235,(R (R Z5662 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u60 Z3072 60),Z6588,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4392 u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1495 93),Z5122,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R (R Z5862 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,Z7020,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3764,(R Z7596 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z4732 u63 63) u127 127),Z970,Z970⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5302 u63 63) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2575,(R Z6248 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z323 u8 8),Z4062,Z7735,(R Z323 u8 8)⟩,⟨(R Z1197 u88 88),(R Z4831 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2156,(R (R Z5502 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u120 Z2877 120),(R Z6480 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z524,Z4248,Z524,Z524⟩,⟨Z1408,Z4984,Z1408,Z1408⟩,⟨Z2251,(R Z5715 u100 100),Z2251,Z2251⟩,⟨(R Z3182 u64 64),Z6656,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z686 16),Z4463,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6058,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3533,Z7125,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3858,(R Z7641 u88 88),(R u4 Z156 4)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4753 u8 8),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u45 Z1886 45),(R Z5340 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z4104,Z7776,Z406⟩,⟨(R u93 Z1292 93),(R (R Z4861 u8 8) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2177,(R (R Z5571 u63 63) u127 127),Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z6518,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z546,(R Z4308 u20 20),Z546,Z546⟩,⟨Z1440,Z5027,Z1440,Z1440⟩,⟨(R (R Z2289 u100 100) u124 124),Z5738,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3320,Z6684,Z3320,Z3320⟩⟩,⟨⟨Z776,Z4534,Z776,Z776⟩,⟨(R u29 Z1567 29),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6096,Z2435,Z2435⟩,⟨Z3591,Z7210,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7359,(R u65 Z26 65)⟩,⟨Z901,Z4602,Z901,Z901⟩,⟨(R (R Z1658 u80 80) u88 88),Z5251,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,(R (R Z3986 u8 8) u20 20),(R (R Z7684 u64 64) u88 88),Z267⟩,⟨Z1111,(R Z4777 u8 8),Z1111,Z1111⟩,⟨Z1969,(R Z5401 u20 20),Z1969,Z1969⟩,⟨Z2753,Z6408,Z2753,Z2753⟩⟩,⟨⟨Z485,Z4170,Z7828,Z485⟩,⟨Z1348,(R Z4911 u100 100),Z1348,Z1348⟩,⟨Z2214,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2214,Z2214⟩,⟨(R Z3049 u124 124),Z6560,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u4 Z573 4),Z4351,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R Z6975 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7510 u88 88),(R u1 Z44 1)⟩,⟨Z932,Z4668,Z932,Z932⟩,⟨Z1755,Z5283,Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6198,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,(R Z4042 u8 8),Z7716,Z290⟩,⟨Z1148,(R (R Z4803 u8 8) u100 100),Z1148,Z1148⟩,⟨(R u45 Z2089 45),(R (R Z5463 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2810 u56 56),(R Z6452 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z506,Z4212,(R Z7850 u64 64),Z506⟩,⟨Z1381,Z4953,Z1381,Z1381⟩,⟨Z2239,Z5675,Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),Z6596,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4418 u63 63) u127 127),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5138 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z5935,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3491,(R Z7030 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7615,(R u1 Z101 1)⟩,⟨Z980,(R Z4737 u8 8),Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z5313 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6256,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z331,Z4078,Z7749,Z331⟩,⟨Z1203,(R (R Z4839 u8 8) u100 100),Z1203,Z1203⟩,⟨Z2160,(R (R Z5520 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6487 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z530,(R Z4254 u20 20),Z530,Z530⟩,⟨Z1412,Z4991,Z1412,Z1412⟩,⟨Z2255,Z5719,Z2255,Z2255⟩,⟨Z3206,Z6664,Z3206,Z3206⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4468 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5177 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z6074,Z2381,Z2381⟩,⟨Z3547,Z7153,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u4 Z165 4) u20 20),Z3864,(R (R Z7651 u64 64) u88 88),(R (R u4 Z165 4) u20 20)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z4758 u8 8) u100 100),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1924,(R Z5350 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6360,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4119 u63 63) u127 127),(R Z7781 u64 64),(R u65 Z440 65)⟩,⟨Z1307,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z1307,Z1307⟩,⟨Z2182,(R (R Z5580 u63 63) u127 127),Z2182,Z2182⟩,⟨Z2989,Z6527,Z2989,Z2989⟩⟩,⟨⟨Z551,Z4315,Z551,Z551⟩,⟨Z1445,Z5036,Z1445,Z1445⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5746 u63 63) u127 127),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3335,(R Z6700 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z783 16),Z4547,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),Z5215,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2472 104),Z6114,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3615,(R Z7233 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,Z7260,(R u1 Z5 1)⟩,⟨(R u16 Z793 16),(R (R Z4552 u63 63) u127 127),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1614 16),Z5224,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u49 Z2495 49),Z6130,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z218,Z3875,(R Z7667 u88 88),Z218⟩,⟨(R u93 Z1076 93),(R Z4766 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),(R (R (R Z5362 u20 20) u63 63) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 Z2667 120),Z6374,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z459,Z4130,(R Z7790 u64 64),Z459⟩,⟨Z1329,(R Z4887 u8 8),Z1329,Z1329⟩,⟨Z2187,Z5599,Z2187,Z2187⟩,⟨(R Z2994 u124 124),Z6536,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,Z4323,Z558,Z558⟩,⟨Z1456,(R (R Z5046 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R Z5774 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,(R Z6712 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,Z7386,(R u65 Z31 65)⟩,⟨Z921,(R (R Z4619 u63 63) u127 127),Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6167 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z275,(R Z3999 u8 8),Z7690,Z275⟩,⟨Z1127,(R (R Z4785 u8 8) u20 20),Z1127,Z1127⟩,⟨Z1995,Z5420,Z1995,Z1995⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨Z492,(R (R Z4186 u63 63) u127 127),Z7835,Z492⟩,⟨Z1356,Z4924,Z1356,Z1356⟩,⟨Z2223,Z5645,Z2223,Z2223⟩,⟨(R u60 Z3056 60),Z6574,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z4367 u63 63) u127 127),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z6996,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7551 u64 64),(R u65 Z69 65)⟩,⟨(R Z957 u20 20),Z4702,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5290 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,(R (R (R Z4048 u8 8) u63 63) u127 127),Z7725,Z297⟩,⟨Z1160,(R (R Z4816 u8 8) u100 100),Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z5474,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6466 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z511,Z4228,Z511,Z511⟩,⟨Z1390,Z4967,Z1390,Z1390⟩,⟨Z2244,Z5693,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6634,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4434,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5150 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6038,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3500,(R Z7067 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7626 u64 64),(R u65 Z126 65)⟩,⟨Z985,(R Z4742 u8 8),Z985,Z985⟩,⟨(R u4 Z1827 4),(R Z5318 u20 20),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2590 49),Z6274,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4087,Z7757,(R Z348 u103 103)⟩,⟨Z1254,(R (R Z4851 u8 8) u103 103),Z1254,Z1254⟩,⟨Z2166,Z5535,Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z6496,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z538,(R Z4266 u20 20),Z538,Z538⟩,⟨Z1419,Z5007,Z1419,Z1419⟩,⟨Z2260,(R Z5727 u103 103),Z2260,Z2260⟩,⟨(R u120 Z3305 120),Z6674,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4511 u63 63) u127 127),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1552,(R Z5193 u20 20),Z1552,Z1552⟩,⟨(R u45 Z2393 45),Z6084,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3569,(R Z7162 u64 64),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7281,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4570 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R (R Z5234 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z6136,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R Z7671 u88 88),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),(R Z4770 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1951 104),(R (R (R Z5372 u20 20) u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2713 113),Z6382,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z471,Z4138,(R Z7796 u64 64),Z471⟩,⟨Z1335,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1335,Z1335⟩,⟨Z2198,(R (R Z5607 u63 63) u127 127),Z2198,Z2198⟩,⟨Z2999,Z6544,Z2999,Z2999⟩⟩,⟨⟨Z562,(R Z4332 u100 100),Z562,Z562⟩,⟨(R Z1463 u124 124),Z5059,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2307 45),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3363,(R Z6916 u64 64),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R Z7396 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z925,(R Z4643 u103 103),Z925,Z925⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,(R (R Z4012 u8 8) u100 100),Z7698,Z282⟩,⟨Z1140,(R (R Z4790 u8 8) u20 20),Z1140,Z1140⟩,⟨(R Z2001 u40 40),(R (R Z5442 u63 63) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2775 120),Z6432,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z499,Z4194,(R Z7841 u64 64),Z499⟩,⟨Z1360,Z4930,Z1360,Z1360⟩,⟨Z2230,Z5654,Z2230,Z2230⟩,⟨(R u60 Z3066 60),Z6582,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z595,Z4385,Z595,Z595⟩,⟨(R u93 Z1492 93),Z5104,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z7016,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7571 u88 88),Z88⟩,⟨Z967,(R (R Z4707 u63 63) u127 127),Z967,Z967⟩,⟨Z1772,(R (R Z5297 u63 63) u127 127),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4055,(R Z7731 u64 64),Z314⟩,⟨Z1193,(R Z4827 u8 8),Z1193,Z1193⟩,⟨Z2150,Z5488,Z2150,Z2150⟩,⟨(R u120 Z2871 120),(R Z6474 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z518,Z4245,Z518,Z518⟩,⟨Z1400,Z4980,Z1400,Z1400⟩,⟨(R u60 Z2248 60),(R Z5710 u100 100),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3179 u64 64),Z6648,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨(R u29 Z1509 29),Z5159,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6052,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3528,(R (R Z7117 u64 64) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7632 u64 64),(R u65 Z130 65)⟩,⟨Z1019,(R (R (R Z4750 u8 8) u63 63) u127 127),Z1019,Z1019⟩,⟨(R u4 Z1834 4),(R Z5328 u20 20),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2604 113),Z6284,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4098,(R Z7765 u64 64),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2174,(R Z5560 u103 103),Z2174,Z2174⟩,⟨Z2946,Z6512,Z2946,Z2946⟩⟩,⟨⟨Z543,(R Z4280 u20 20),Z543,Z543⟩,⟨(R u60 Z1426 60),(R (R (R Z5020 u63 63) u100 100) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2272,Z5733,Z2272,Z2272⟩,⟨Z3317,Z6681,Z3317,Z3317⟩⟩,⟨⟨(R Z772 u80 80),Z4519,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5197 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6090,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3578,(R Z7172 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5245,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6149,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z256,(R Z3980 u8 8),(R Z7678 u88 88),Z256⟩,⟨Z1102,(R (R Z4774 u8 8) u100 100),Z1102,Z1102⟩,⟨(R u104 Z1962 104),(R (R (R Z5389 u20 20) u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2734,(R Z6400 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z479,Z4148,(R Z7822 u64 64),Z479⟩,⟨Z1345,Z4908,Z1345,Z1345⟩,⟨Z2210,Z5620,Z2210,Z2210⟩,⟨(R (R Z3046 u124 124) u127 127),Z6552,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4340 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1472 29),(R Z5065 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3376,Z6952,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R Z7505 u88 88),(R u1 Z41 1)⟩,⟨Z929,Z4655,Z929,Z929⟩,⟨Z1735,Z5278,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z6188 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,(R Z4029 u8 8),(R Z7704 u64 64),Z287⟩,⟨(R Z1145 u88 88),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5456 u103 103),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z2787,(R Z6448 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z503,Z4203,(R Z7847 u64 64),Z503⟩,⟨Z1370,(R (R Z4936 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2236,(R Z5666 u100 100),Z2236,Z2236⟩,⟨(R (R u60 Z3073 60) u64 64),Z6590,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4402,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3469,(R Z7026 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3765,(R Z7604 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z971,(R Z4733 u8 8),Z971,Z971⟩,⟨(R (R Z1813 u100 100) u103 103),Z5305,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),Z6252,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4064,Z7736,(R Z325 u8 8)⟩,⟨(R Z1198 u88 88),(R Z4836 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,(R (R Z5508 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6482 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z525,(R (R Z4250 u63 63) u127 127),Z525,Z525⟩,⟨Z1409,Z4986,Z1409,Z1409⟩,⟨(R u60 Z2252 60),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3183,Z6658,Z3183,Z3183⟩⟩,⟨⟨Z696,Z4464,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5172,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6062,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3536,Z7126,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u8 8) u20 20),Z3859,(R Z7643 u88 88),(R (R (R u4 Z162 4) u8 8) u20 20)⟩,⟨(R Z1037 u88 88),(R Z4754 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5342 u20 20) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z6354 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4114,Z7777,(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z4862 u8 8) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5572,Z2178,Z2178⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨Z547,(R (R (R Z4310 u20 20) u63 63) u127 127),Z547,Z547⟩,⟨Z1441,(R (R Z5028 u63 63) u127 127),Z1441,Z1441⟩,⟨(R Z2290 u100 100),Z5741,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3325,(R Z6688 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z778 16),Z4535,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1580 93),Z5209,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2442 16),(R Z6100 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3596,Z7212,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,Z7364,(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z4603,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3988 u8 8) u20 20),(R Z7685 u88 88),(R Z268 u8 8)⟩,⟨Z1114,(R Z4779 u8 8),Z1114,Z1114⟩,⟨Z1975,(R Z5410 u20 20),Z1975,Z1975⟩,⟨Z2754,Z6410,Z2754,Z2754⟩⟩,⟨⟨Z486,Z4172,(R Z7829 u64 64),Z486⟩,⟨Z1349,Z4912,Z1349,Z1349⟩,⟨Z2217,Z5633,Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),Z6562,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z574 4),Z4352,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u93 Z1484 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3413,(R (R Z6981 u64 64) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R (R Z7511 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z933,(R (R Z4671 u63 63) u127 127),Z933,Z933⟩,⟨Z1756,(R (R Z5284 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6208,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,(R Z4043 u8 8),(R Z7717 u64 64),Z291⟩,⟨Z1149,(R Z4806 u8 8),Z1149,Z1149⟩,⟨(R u109 Z2110 109),(R Z5464 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z6454 u88 88),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z507,(R Z4216 u100 100),(R Z7851 u64 64),Z507⟩,⟨Z1382,(R Z4956 u100 100),Z1382,Z1382⟩,⟨Z2240,(R (R Z5679 u63 63) u127 127),Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6598 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4419 u63 63) u127 127),Z618,Z618⟩,⟨Z1500,Z5139,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z5939,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3493,(R Z7035 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,Z7616,(R u1 Z102 1)⟩,⟨Z981,(R Z4738 u8 8),Z981,Z981⟩,⟨Z1820,(R Z5314 u20 20),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6258,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z332,Z4079,Z7751,Z332⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4844 u8 8),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2161,Z5527,Z2161,Z2161⟩,⟨Z2893,(R Z6488 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z531,(R Z4256 u20 20),Z531,Z531⟩,⟨Z1413,Z4997,Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z5720,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3207,Z6666,Z3207,Z3207⟩⟩,⟨⟨(R Z720 u80 80),Z4479,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),Z5178,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z6076,Z2382,Z2382⟩,⟨Z3550,Z7154,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u20 20),Z3866,(R Z7653 u88 88),(R (R (R u4 Z166 4) u8 8) u20 20)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4759 u8 8),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1930,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1930,Z1930⟩,⟨Z2626,Z6362,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4120 u63 63) u127 127),Z7782,(R u65 Z441 65)⟩,⟨Z1315,(R (R (R Z4875 u8 8) u63 63) u127 127),Z1315,Z1315⟩,⟨Z2183,(R (R Z5586 u63 63) u127 127),Z2183,Z2183⟩,⟨Z2990,Z6528,Z2990,Z2990⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨Z1447,Z5037,Z1447,Z1447⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5752 u63 63) u127 127),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3337,Z6702,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z784 16),Z4548,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1591 93),Z5216,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u104 Z2475 104),Z6116,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3616,(R (R Z7237 u64 64) u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7273,(R u1 Z8 1)⟩,⟨(R u16 Z796 16),(R Z4556 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1620 16),(R Z5227 u103 103),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2497 49),Z6131,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3876,(R Z7668 u88 88),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),(R (R Z5363 u20 20) u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6376,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z460,Z4132,(R Z7793 u64 64),Z460⟩,⟨Z1330,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1330,Z1330⟩,⟨Z2188,Z5601,Z2188,Z2188⟩,⟨(R Z2995 u124 124),Z6541,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z559,Z4326,Z559,Z559⟩,⟨Z1460,(R (R Z5050 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u45 Z2302 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3355,Z6903,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7387 u64 64),(R u65 Z32 65)⟩,⟨Z922,(R (R Z4620 u63 63) u127 127),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6168 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,(R Z4000 u8 8),Z7691,Z276⟩,⟨Z1128,(R (R Z4786 u8 8) u20 20),Z1128,Z1128⟩,⟨Z1996,Z5422,Z1996,Z1996⟩,⟨(R u120 Z2771 120),Z6426,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z496,(R (R Z4187 u63 63) u127 127),(R Z7836 u64 64),Z496⟩,⟨Z1357,Z4926,Z1357,Z1357⟩,⟨Z2224,(R (R Z5646 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u60 Z3060 60),Z6576,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u4 Z583 4) 16),(R (R Z4368 u63 63) u127 127),(R u16 (R u4 Z583 4) 16),(R u16 (R u4 Z583 4) 16)⟩,⟨(R u93 Z1489 93),Z5089,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7000 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7559,(R u65 Z70 65)⟩,⟨(R Z959 u20 20),Z4703,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z4050,Z7727,Z298⟩,⟨Z1165,(R Z4819 u8 8),Z1165,Z1165⟩,⟨Z2133,Z5479,Z2133,Z2133⟩,⟨(R u120 Z2867 120),(R Z6468 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z512,Z4234,Z512,Z512⟩,⟨Z1393,Z4973,Z1393,Z1393⟩,⟨(R u60 Z2245 60),(R (R Z5697 u63 63) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6636,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4435,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5152 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6046,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3501,Z7100,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7629 u64 64),(R u65 Z127 65)⟩,⟨Z986,(R (R Z4743 u8 8) u103 103),Z986,Z986⟩,⟨(R u4 Z1828 4),(R (R Z5319 u20 20) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2591 49),Z6276,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4088,(R Z7758 u64 64),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R Z4852 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,(R (R Z5541 u63 63) u127 127),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6498,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,(R Z4270 u20 20),Z539,Z539⟩,⟨(R u60 Z1420 60),(R (R Z5011 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),(R Z5730 u103 103),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3306,Z6676,Z3306,Z3306⟩⟩,⟨⟨Z750,(R (R Z4512 u63 63) u127 127),Z750,Z750⟩,⟨Z1553,(R Z5194 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6086,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,Z7165,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7284,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5236,Z1645,Z1645⟩,⟨(R u113 Z2508 113),Z6142,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R Z7672 u64 64) u88 88),(R u65 Z233 65)⟩,⟨Z1091,(R Z4771 u8 8),Z1091,Z1091⟩,⟨(R u104 Z1954 104),(R (R Z5377 u20 20) u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2719 113),Z6384,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4142,Z7818,Z472⟩,⟨Z1336,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1336,Z1336⟩,⟨Z2199,(R Z5612 u100 100),Z2199,Z2199⟩,⟨(R u60 Z3009 60),Z6546,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z563,Z4334,Z563,Z563⟩,⟨(R Z1464 u124 124),Z5062,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2308 45),(R Z5791 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3372,(R Z6947 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,(R Z7397 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,(R Z4644 u103 103),Z926,Z926⟩,⟨Z1723,(R (R Z5267 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6182,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,(R Z4015 u8 8),Z7699,Z284⟩,⟨(R Z1142 u88 88),(R (R Z4792 u8 8) u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5445,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 Z2776 120),Z6434,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z500,Z4195,(R Z7842 u64 64),Z500⟩,⟨Z1363,Z4931,Z1363,Z1363⟩,⟨Z2231,(R Z5655 u103 103),Z2231,Z2231⟩,⟨(R u60 Z3067 60),Z6584,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,Z4387,Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z5855,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7017,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R (R Z7577 u64 64) u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z968,(R (R Z4708 u63 63) u127 127),Z968,Z968⟩,⟨Z1788,Z5298,Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z6244,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z4056,(R Z7732 u64 64),Z320⟩,⟨(R Z1195 u88 88),(R (R Z4828 u8 8) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R (R Z5493 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6476 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z519,Z4246,Z519,Z519⟩,⟨Z1406,Z4982,Z1406,Z1406⟩,⟨Z2249,(R Z5711 u100 100),Z2249,Z2249⟩,⟨(R Z3180 u64 64),(R Z6652 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),Z4451,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1510 29),Z5160,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),(R Z6054 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3530,Z7121,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3830,(R Z7636 u88 88),(R Z139 u68 68)⟩,⟨Z1024,(R Z4751 u8 8),Z1024,Z1024⟩,⟨(R u4 Z1838 4),(R (R Z5330 u20 20) u100 100),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2605 113),Z6288,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4100,(R Z7767 u64 64),(R u104 Z383 104)⟩,⟨(R u93 Z1286 93),(R (R Z4859 u8 8) u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2175,(R Z5561 u103 103),Z2175,Z2175⟩,⟨(R u60 Z2958 60),Z6514,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z544,(R Z4294 u20 20),Z544,Z544⟩,⟨(R u60 Z1429 60),Z5022,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,Z5736,Z2275,Z2275⟩,⟨Z3318,Z6682,Z3318,Z3318⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5203 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3579,Z7183,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7292 u64 64),(R u65 Z24 65)⟩,⟨Z883,Z4595,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5246 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z257,(R Z3983 u8 8),(R Z7680 u88 88),Z257⟩,⟨Z1107,(R Z4775 u8 8),Z1107,Z1107⟩,⟨(R u104 Z1963 104),(R (R Z5392 u20 20) u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2743,(R Z6402 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z482,Z4156,Z7823,Z482⟩,⟨Z1346,Z4909,Z1346,Z1346⟩,⟨Z2211,(R (R Z5624 u63 63) u127 127),Z2211,Z2211⟩,⟨(R (R Z3047 u124 124) u127 127),Z6554,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z567 4),Z4343,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u29 Z1477 29),Z5066,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,Z6954,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R Z7506 u88 88),(R u1 Z42 1)⟩,⟨Z930,Z4666,Z930,Z930⟩,⟨Z1736,Z5279,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6194,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,(R Z4030 u8 8),Z7712,Z288⟩,⟨Z1146,(R Z4799 u8 8),Z1146,Z1146⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5458,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z2803,(R Z6450 u88 88),Z2803,Z2803⟩⟩,⟨⟨Z504,Z4204,(R Z7848 u64 64),Z504⟩,⟨Z1376,(R (R Z4942 u20 20) u100 100),Z1376,Z1376⟩,⟨Z2237,(R Z5667 u100 100),Z2237,Z2237⟩,⟨(R (R u60 Z3075 60) u64 64),Z6592,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z615 u68 68),Z4403,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1497 93),Z5129,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5879,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,Z7028,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,Z7613,(R u1 Z99 1)⟩,⟨Z972,(R Z4734 u8 8),Z972,Z972⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5306 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2577 49),Z6254,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,Z4070,(R Z7740 u64 64),Z328⟩,⟨(R Z1199 u88 88),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2158,Z5512,Z2158,Z2158⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z6484 u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z528,(R (R Z4251 u63 63) u127 127),Z528,Z528⟩,⟨Z1410,Z4989,Z1410,Z1410⟩,⟨Z2253,(R Z5717 u103 103),Z2253,Z2253⟩,⟨Z3195,Z6660,Z3195,Z3195⟩⟩,⟨⟨Z714,(R (R Z4466 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1530 93),Z5173,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6064,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3545,(R Z7144 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3860,(R Z7645 u88 88),(R (R u4 Z163 4) u8 8)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4755 u8 8),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u109 Z1917 109),(R Z5345 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),(R Z6356 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4116,Z7779,(R u1 Z420 1)⟩,⟨(R u93 Z1299 93),(R (R Z4863 u8 8) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,Z5575,Z2179,Z2179⟩,⟨Z2978,Z6523,Z2978,Z2978⟩⟩,⟨⟨Z548,Z4313,Z548,Z548⟩,⟨Z1442,(R Z5030 u103 103),Z1442,Z1442⟩,⟨(R Z2291 u124 124),(R (R Z5742 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3328,Z6692,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z780 16),Z4536,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1581 93),Z5211,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6102,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3613,(R Z7214 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,Z7378,(R u65 Z28 65)⟩,⟨(R Z906 u20 20),Z4604,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6164,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z3991 u8 8),(R (R Z7686 u64 64) u88 88),(R Z269 u8 8)⟩,⟨Z1116,(R Z4782 u8 8),Z1116,Z1116⟩,⟨Z1989,(R (R (R Z5411 u20 20) u63 63) u127 127),Z1989,Z1989⟩,⟨(R Z2757 u56 56),Z6412,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z488,Z4182,Z7830,Z488⟩,⟨Z1353,Z4915,Z1353,Z1353⟩,⟨Z2219,(R (R Z5637 u63 63) u127 127),Z2219,Z2219⟩,⟨(R Z3051 u127 127),Z6564,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z4362,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨(R u93 Z1485 93),(R Z5074 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R Z6991 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7534,(R u65 Z66 65)⟩,⟨Z934,(R (R Z4672 u63 63) u127 127),Z934,Z934⟩,⟨(R Z1759 u100 100),(R Z5285 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,(R Z4044 u8 8),Z7720,Z293⟩,⟨Z1154,(R Z4808 u8 8),Z1154,Z1154⟩,⟨(R u109 Z2115 109),(R Z5466 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2812 u56 56) u63 63),(R Z6456 u88 88),(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z508,Z4219,(R Z7852 u64 64),Z508⟩,⟨Z1383,Z4957,Z1383,Z1383⟩,⟨Z2241,(R Z5682 u103 103),Z2241,Z2241⟩,⟨Z3105,(R Z6600 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4420 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5142,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6030,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3495,(R Z7041 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R Z7617 u64 64),(R u1 Z103 1)⟩,⟨Z982,(R Z4739 u8 8),Z982,Z982⟩,⟨Z1821,(R Z5315 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6268,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z334,Z4080,Z7752,Z334⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2162,(R (R Z5531 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u113 Z2921 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z532,(R Z4258 u20 20),Z532,Z532⟩,⟨Z1414,(R (R Z5001 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2257,Z5723,Z2257,Z2257⟩,⟨Z3208,Z6668,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u80 80),Z4487,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5182 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z6078,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,Z7156,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u20 20),Z3868,(R Z7654 u88 88),(R (R (R u4 Z167 4) u8 8) u20 20)⟩,⟨Z1042,(R (R Z4760 u8 8) u103 103),Z1042,Z1042⟩,⟨Z1943,(R (R Z5353 u20 20) u100 100),Z1943,Z1943⟩,⟨Z2628,Z6364,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4122,Z7785,(R u65 Z446 65)⟩,⟨Z1321,(R (R Z4878 u8 8) u103 103),Z1321,Z1321⟩,⟨Z2184,Z5587,Z2184,Z2184⟩,⟨Z2991,(R Z6532 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1450,Z5040,Z1450,Z1450⟩,⟨(R u45 Z2297 45),(R Z5754 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z6704,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4549 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),Z5217,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u104 Z2478 104),Z6118,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3618,Z7238,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7275,(R u1 Z9 1)⟩,⟨(R u16 (R Z801 u8 8) 16),(R Z4564 u100 100),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1623 16),Z5228,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2505 49),Z6132,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3877,(R Z7669 u88 88),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z4768 u8 8) u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,(R Z5364 u20 20),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6378,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z4134,Z7794,Z465⟩,⟨Z1332,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1332,Z1332⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨(R Z2996 u124 124),Z6542,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z560,Z4327,Z560,Z560⟩,⟨(R Z1461 u124 124),(R (R Z5056 u63 63) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2303 45),(R Z5781 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,Z6908,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7390,(R u65 Z34 65)⟩,⟨Z923,(R Z4627 u103 103),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6170,Z2522,Z2522⟩⟩,⟨⟨Z277,(R Z4006 u8 8),Z7694,Z277⟩,⟨Z1138,(R (R Z4788 u8 8) u20 20),Z1138,Z1138⟩,⟨(R Z1998 u40 40),(R Z5433 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2773 120),Z6428,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z497,(R (R Z4188 u63 63) u127 127),(R Z7839 u64 64),Z497⟩,⟨Z1358,(R Z4927 u100 100),Z1358,Z1358⟩,⟨Z2225,(R (R Z5652 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u60 Z3061 60),Z6578,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u4 Z585 4),Z4378,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨(R u93 Z1490 93),Z5093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z5845,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7565 u64 64),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),Z4704,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6228,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z4052,(R Z7729 u64 64),Z299⟩,⟨Z1167,(R Z4821 u8 8),Z1167,Z1167⟩,⟨Z2136,(R (R Z5480 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u120 Z2868 120),(R Z6470 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z513,Z4235,Z513,Z513⟩,⟨Z1394,(R (R Z4978 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2246,(R (R Z5701 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6640,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6048,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3503,(R Z7106 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,Z7630,(R u65 Z128 65)⟩,⟨Z988,(R Z4744 u8 8),Z988,Z988⟩,⟨Z1832,(R Z5322 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6278,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4094,Z7761,(R Z350 u103 103)⟩,⟨(R u29 Z1260 29),(R Z4854 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2171,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z6500,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z541,(R (R Z4276 u20 20) u100 100),Z541,Z541⟩,⟨(R u60 Z1423 60),(R Z5015 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2262 60),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u120 Z3310 120),Z6678,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z767,(R Z4516 u100 100),Z767,Z767⟩,⟨(R u29 Z1554 29),(R Z5195 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6088,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3572,(R Z7169 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7285,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4586 u63 63) u100 100) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5238,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,(R Z3976 u8 8),(R Z7675 u88 88),Z244⟩,⟨Z1095,(R Z4772 u8 8),Z1095,Z1095⟩,⟨Z1960,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z1960,Z1960⟩,⟨(R u113 Z2726 113),Z6386,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z4146,Z7820,Z475⟩,⟨Z1337,Z4904,Z1337,Z1337⟩,⟨Z2204,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2204,Z2204⟩,⟨Z3019,Z6548,Z3019,Z3019⟩⟩,⟨⟨Z564,Z4336,Z564,Z564⟩,⟨(R Z1465 u124 124),(R Z5063 u100 100),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2312 45),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,Z6949,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,(R Z7502 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z927,(R (R (R Z4647 u63 63) u103 103) u127 127),Z927,Z927⟩,⟨Z1729,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1729,Z1729⟩,⟨(R u49 Z2526 49),Z6184,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,(R Z4023 u8 8),Z7702,Z285⟩,⟨(R Z1143 u88 88),(R (R Z4794 u8 8) u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z2071 104),Z5449,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2778,Z6440,Z2778,Z2778⟩⟩,⟨⟨Z501,Z4196,Z7844,Z501⟩,⟨Z1368,Z4932,Z1368,Z1368⟩,⟨Z2232,Z5658,Z2232,Z2232⟩,⟨(R u60 Z3068 60),Z6586,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,Z4388,Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z5117 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z5856 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3462,Z7019,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,Z7585,(R u4 (R u1 Z90 1) 4)⟩,⟨Z969,(R (R Z4731 u63 63) u127 127),Z969,Z969⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨Z2574,(R Z6246 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z321 u8 8),(R Z4058 u20 20),Z7734,(R Z321 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z4830 u8 8) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2154,(R (R Z5498 u63 63) u127 127),Z2154,Z2154⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6478 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z522,Z4247,Z522,Z522⟩,⟨Z1407,(R Z4983 u103 103),Z1407,Z1407⟩,⟨(R u60 Z2250 60),(R Z5712 u100 100),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3181 u64 64),Z6654,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z685 16),Z4462,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1527 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),(R Z6056 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3531,Z7122,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3854,(R Z7640 u88 88),(R u4 Z150 4)⟩,⟨Z1030,(R (R Z4752 u8 8) u20 20),Z1030,Z1030⟩,⟨(R u45 Z1873 45),(R Z5335 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),(R Z6292 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4102,(R Z7768 u64 64),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R (R (R Z4860 u8 8) u100 100) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2176,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2176,Z2176⟩,⟨(R u60 Z2959 60),Z6516,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z545,(R Z4306 u20 20),Z545,Z545⟩,⟨(R u60 Z1432 60),Z5023,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2281,(R (R Z5737 u63 63) u127 127),Z2281,Z2281⟩,⟨Z3319,Z6683,Z3319,Z3319⟩⟩,⟨⟨(R Z774 u80 80),Z4527,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5206 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6094,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3589,(R Z7203 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7353,(R u65 Z25 65)⟩,⟨Z900,Z4596,Z900,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5247,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6152,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z266,(R Z3984 u8 8),(R (R Z7681 u64 64) u88 88),Z266⟩,⟨Z1108,(R (R Z4776 u8 8) u103 103),Z1108,Z1108⟩,⟨(R u104 Z1966 104),(R Z5398 u20 20),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2744,(R Z6404 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z483,(R Z4160 u103 103),Z7825,Z483⟩,⟨Z1347,Z4910,Z1347,Z1347⟩,⟨Z2212,(R Z5627 u103 103),Z2212,Z2212⟩,⟨(R (R Z3048 u124 124) u127 127),Z6556,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z4350,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨(R u29 Z1479 29),Z5067,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2316 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R Z6973 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7509 u88 88),(R u1 Z43 1)⟩,⟨Z931,Z4667,Z931,Z931⟩,⟨Z1737,Z5280,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,(R Z4031 u8 8),Z7715,Z289⟩,⟨(R Z1147 u88 88),(R Z4802 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z5459,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2806,(R Z6451 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z505,Z4210,Z7849,Z505⟩,⟨Z1380,(R (R (R Z4951 u20 20) u63 63) u127 127),Z1380,Z1380⟩,⟨Z2238,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2238,Z2238⟩,⟨(R u60 Z3076 60),Z6594,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4416,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R Z5906 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3489,Z7029,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,Z7614,(R u1 Z100 1)⟩,⟨Z979,(R Z4736 u8 8),Z979,Z979⟩,⟨(R Z1815 u100 100),(R (R Z5312 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2578 49),Z6255,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4074,Z7748,Z329⟩,⟨Z1200,(R Z4838 u8 8),Z1200,Z1200⟩,⟨Z2159,Z5516,Z2159,Z2159⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z6486 u88 88),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z529,(R (R Z4252 u63 63) u127 127),Z529,Z529⟩,⟨Z1411,(R (R Z4990 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u60 Z2254 60),Z5718,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3205,Z6662,Z3205,Z3205⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4467 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z5176,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6066,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3546,Z7152,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3861,(R Z7646 u88 88),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R Z1039 u68 68),(R Z4757 u8 8),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1920 u103 103),(R Z5347 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),Z6358,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4118 u63 63) u127 127),Z7780,(R u65 Z434 65)⟩,⟨Z1304,(R (R Z4866 u8 8) u100 100),Z1304,Z1304⟩,⟨Z2180,(R (R Z5576 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2979,Z6524,Z2979,Z2979⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨Z1444,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1444,Z1444⟩,⟨(R (R Z2292 u100 100) u124 124),Z5745,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3333,Z6696,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z781 16),Z4546,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1582 93),Z5213,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2466 104),Z6106,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3614,(R Z7227 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,Z7381,(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4615,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5258 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6165 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3992 u8 8),(R (R Z7687 u64 64) u88 88),(R Z270 u8 8)⟩,⟨Z1119,(R (R (R Z4783 u8 8) u63 63) u127 127),Z1119,Z1119⟩,⟨Z1990,(R (R (R Z5417 u20 20) u63 63) u127 127),Z1990,Z1990⟩,⟨(R u120 Z2762 120),Z6414,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z489,Z4184,(R Z7831 u64 64),Z489⟩,⟨Z1354,Z4916,Z1354,Z1354⟩,⟨Z2220,Z5638,Z2220,Z2220⟩,⟨(R u60 Z3054 60),(R Z6566 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u4 Z579 4),Z4363,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u93 Z1486 93),(R Z5077 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,Z6994,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R Z7538 u64 64),(R u65 Z67 65)⟩,⟨Z936,(R (R Z4691 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1760 u100 100),(R Z5286 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2551 113),Z6212,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,(R (R (R Z4046 u8 8) u63 63) u127 127),Z7721,Z295⟩,⟨Z1155,(R (R (R Z4812 u8 8) u63 63) u127 127),Z1155,Z1155⟩,⟨(R u109 Z2116 109),(R Z5468 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2817 120),(R Z6458 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨Z1388,Z4960,Z1388,Z1388⟩,⟨Z2242,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6630,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5143,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6034,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3496,Z7061,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨Z983,(R Z4740 u8 8),Z983,Z983⟩,⟨(R u4 Z1822 4),(R Z5316 u20 20),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2588 49),Z6270,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,(R Z4083 u100 100),(R Z7753 u64 64),Z340⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4849 u8 8) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2164,Z5533,Z2164,Z2164⟩,⟨(R u113 Z2927 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z534,(R Z4262 u20 20),Z534,Z534⟩,⟨Z1416,(R Z5002 u100 100),Z1416,Z1416⟩,⟨(R u60 Z2258 60),(R (R Z5724 u63 63) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3209,(R Z6670 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z722,Z4494,Z722,Z722⟩,⟨(R u93 Z1535 93),(R (R Z5186 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6080,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,(R Z7157 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3873,(R Z7655 u88 88),Z194⟩,⟨(R u29 Z1044 29),(R Z4761 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u40 40),(R Z5357 u20 20),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6366,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R Z7786 u64 64),(R u65 Z447 65)⟩,⟨Z1322,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z1322,Z1322⟩,⟨Z2185,Z5593,Z2185,Z2185⟩,⟨Z2992,Z6534,Z2992,Z2992⟩⟩,⟨⟨Z556,Z4319,Z556,Z556⟩,⟨Z1451,(R (R Z5041 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2298 45),(R Z5769 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R Z6708 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4550 u63 63) u127 127),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1604 u127 127),Z5220,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2484 u80 80),(R Z6122 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3619,Z7239,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30231 ok30231)
