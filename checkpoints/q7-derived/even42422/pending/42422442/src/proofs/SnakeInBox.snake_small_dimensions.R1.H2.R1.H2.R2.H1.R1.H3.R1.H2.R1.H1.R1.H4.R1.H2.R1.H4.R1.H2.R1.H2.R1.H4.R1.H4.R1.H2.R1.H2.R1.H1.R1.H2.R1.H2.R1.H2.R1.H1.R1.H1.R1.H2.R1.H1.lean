import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s19862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 684626310882066448) (lf 57349) (lf 57349)) (node (lf 10478164998020038606868) (lf 10403037198) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 127557845188696) (lf 4362575925) (lf 4362575925)) (lf 7315693637)) (node (node (lf 40134926082057) (lf 918820090991149084) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999397) (lf 891813891691561016) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 9076770962947600744504) (lf 47834058006599) (lf 47834058006599)) (lf 1957999)) (node (node (lf 96217938911367) (lf 864791188308672552) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 8781695088973470040072) (lf 1450033) (lf 1450033)) (lf 794703) (lf 3227907)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 135249997512726) (lf 65424633159703) (lf 65424633159703)) (lf 123709622493337) (lf 3375425))) (node (node (node (lf 872488965) (lf 7527046280379342618640) (lf 872488965) (lf 872488965)) (node (lf 999886538786652302) (lf 1071941933398343700) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 6494001601647080685604) (lf 4228309039) (lf 4228309039)) (lf 1892455)) (node (node (lf 1006739467) (lf 10469572636) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 9076428662987640897544) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 9002983993249698086980) (lf 57730333745223) (lf 57730333745223)) (lf 16577896691)) (node (node (lf 3288473613) (lf 13690830888) (lf 3288473613) (lf 3288473613)) (node (lf 35737416572945) (lf 135249326424076) (lf 35737416572945) (lf 35737416572945)) (lf 102762974726248130400632900) (lf 3162383)) (node (node (lf 100615985488019) (lf 918839882334961728) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 107763145932836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999920077649821850) (lf 3342663))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 15570526312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 8560172045895129923620) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781959)) (node (node (lf 81000834017453136398098436) (lf 819741998432305182) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 134149546344456) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 9076897081329353392216) (lf 13758980235) (lf 13758980235)) (lf 16577880247)) (node (node (lf 12013707411) (lf 918828887218683948) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7305649321597894688782) (lf 12148170899) (lf 12148170899)) (lf 9003002017000365523092) (lf 3473695)) (node (node (lf 48929945346057) (lf 117661435084876) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639465) (lf 17181229094) (lf 3825639465) (lf 3825639465)) (lf 15101321375) (lf 3252619))) (node (node (node (lf 9597689991) (lf 98966247473176) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1044925283906158628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 8560172052492199690288) (lf 1728707) (lf 1728707)) (lf 1908964)) (node (node (lf 112711552966797) (lf 918828887084204072) (lf 112711552966797) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 7305739390291907379208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 990904631520952460) (lf 1693418338862694456)) (node (node (lf 117108257235091) (lf 11677581358) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 127553281785876) (lf 134702322573477) (lf 134702322573477)) (lf 9076798002144061571222) (lf 3359023)) (node (node (lf 119309428007061) (lf 1071941932593037320) (lf 119309428007061) (lf 119309428007061)) (node (lf 516157) (lf 134152767569976) (lf 516157) (lf 516157)) (lf 1990885) (lf 783720904101576748)))) (node (node (node (node (lf 548871) (lf 86871082516496) (lf 548871) (lf 548871)) (node (lf 846763051944411276) (lf 828747553117241358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 130857453863016) (lf 4094074909) (lf 4094074909)) (lf 6778560549)) (node (node (lf 79791760605869319544422404) (lf 7527046286976412385308) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1044942876092203076) (lf 57727649128457) (lf 57727649128457)) (node (lf 126458200121538) (lf 9076843020541638803512) (lf 126458200121538) (lf 126458200121538)) (lf 131407344877742)) (node (node (lf 783713206245908618) (lf 105557948629032) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288719405) (lf 6051171644292049518604) (lf 3288719405) (lf 3288719405)) (lf 794697) (lf 3350935)) (node (node (lf 47830836371475) (lf 8265006136212335362102) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 6789140491931134230550) (lf 101717107957927) (lf 101717107957927)) (lf 1007709) (lf 3522881))) (node (node (node (lf 1409392645) (lf 95667175669776) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 792718756635082774) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 6789194542823244169252) (lf 12953575599) (lf 12953575599)) (lf 7449927751)) (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7231799291609604079624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 8560262136579375169606) (lf 7047028805) (lf 7047028805)) (lf 16577880243)) (node (node (lf 97316511015049) (lf 14362001448) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751783085) (lf 8707908114877520871436) (lf 106114751783085) (lf 106114751783085)) (lf 134704470319301) (lf 3277077)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 129753378816036) (lf 1515577) (lf 1515577)) (lf 6241755165) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 783709901133512728) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 16509747227) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197695665) (lf 9076689887159191650340) (lf 141300197695665) (lf 141300197695665)) (lf 860263)) (node (node (lf 95118293049483) (lf 86866653675550) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 6493992579054663139336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 135805189939383)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9002749776382260445198) (lf 16308920467) (lf 16308920467)) (lf 65426915254295) (lf 3227941)) (node (node (lf 48932092846101) (lf 15033172046) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543129) (lf 127555160834096) (lf 4362543129) (lf 4362543129)) (lf 141302345490649) (lf 3449251))) (node (node (node (lf 10134610055) (lf 864774696171208728) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 828753601303609382) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8707836077074692112432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819)) (node (node (lf 25840603766799) (lf 95662343831592) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015240155303) (lf 7305793433487435923464) (lf 105015240155303) (lf 105015240155303)) (lf 1062970472097415308) (lf 17248936159)) (node (node (lf 99516339658901) (lf 819754093060210740) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 7305649324896429572116) (lf 134702591025317) (lf 134702591025317)) (lf 1777753) (lf 3424565)) (node (node (lf 972878684850667668) (lf 10403020812) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 94905178124558540946620442) (lf 127556503011396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990887) (lf 918841539252813888)))) (node (node (node (node (lf 1138821) (lf 864770297587630096) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 1071941932995690510) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 130857722298476) (lf 12953559197) (lf 12953559197)) (lf 15638241445)) (node (node (lf 84122371432581) (lf 8264925057125391384604) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154485291) (lf 1071965573368102982) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 9076897063737167347768) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 909417)) (node (node (lf 9346855575561) (lf 1008911876090232872) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 96766418878476) (lf 35737416622097) (lf 35737416622097)) (lf 14430150867) (lf 3383707)) (node (node (lf 100615582834835) (lf 12214403126) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 9002749780780306956310) (lf 101717107859607) (lf 101717107859607)) (lf 1810635) (lf 3227973))) (node (node (node (lf 4630683653) (lf 864770298527350800) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 11007123492) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 1153018272636338212) (lf 12819292319) (lf 12819292319)) (lf 6912794663)) (node (node (lf 1155085) (lf 86866250760222) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 96766150443016) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9003056051943247773766) (lf 57729259970569) (lf 57729259970569)) (lf 134705544077493)) (node (node (lf 792713258540826760) (lf 7084360466799689891884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105564995961004) (lf 107761669537806) (lf 105564995961004) (lf 105564995961004)) (lf 119311307415701) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 13690830920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 17181212708) (lf 35737953558553) (lf 35737953558553)) (lf 14832804045) (lf 3359067))) (node (node (node (lf 2617319431) (lf 83567715876888) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 2097275) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151792) (lf 9003074047650059616292) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 860201)) (node (node (lf 95117487743109) (lf 10603839518) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488437388) (lf 6494001586253917896712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130305886871749) (lf 7986913337)) (node (node (lf 15944596496389) (lf 819750794525327406) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638464533) (lf 7969876223440722624526) (lf 31339638464533) (lf 31339638464533)) (lf 119311441748119) (lf 3162407)) (node (node (lf 10330573028832560971784) (lf 698134917183275016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 135251742343216) (lf 106115288719513) (lf 106115288719513)) (lf 140752589668572) (lf 3416479))) (node (node (node (lf 13355901063) (lf 10201137176) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 1044926383417786406) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 7305793459875714990136) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005)) (node (node (lf 81605370651179753903570950) (lf 819754091852234792) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 131403384971407) (lf 1153029265873731592) (lf 131403384971407) (lf 131403384971407)) (lf 6375989263) (lf 140753462083774)) (node (node (lf 117110136316053) (lf 864790089333997620) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9076626827968315326484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401625) (lf 3408183)) (node (node (lf 253979) (lf 828747552983023628) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 17181474884) (lf 1548443) (lf 1548443)) (lf 1925315) (lf 10939383880)))) (node (node (node (node (lf 1597575) (lf 954842291477217296) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 792718756500865044) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 17181818990) (lf 864795044384964764) (lf 864795044384964764)) (lf 16443547845)) (node (node (lf 83572078723204) (lf 100066027552796) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452171) (lf 1099005862830047336) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 9002902928456405270596) (lf 40136939708425) (lf 40136939708425)) (lf 7315726385)) (node (node (lf 1140973577) (lf 116553870278696) (lf 1140973577) (lf 1140973577)) (node (lf 3288703017) (lf 127552744914956) (lf 3288703017) (lf 3288703017)) (lf 8929188018558074372242) (lf 3326217)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 8707908120375079010326) (lf 135801968418967) (lf 135801968418967)) (lf 1826971) (lf 3211591))) (node (node (node (lf 11074084997) (lf 112159850332176) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 12349038648) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564831) (lf 9002839860469435924516) (lf 1564831) (lf 1564831)) (lf 15638257831)) (node (node (lf 24740957888517) (lf 7527055295275178770462) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577765) (lf 118756383326216) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 9003056061838852423768) (lf 57730333745161) (lf 57730333745161)) (lf 134705476960436)) (node (node (lf 1543675923) (lf 864785691690139692) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 6125057700878335901710) (lf 105564995944592) (lf 105564995944592)) (lf 134704470204565) (lf 3473693)) (node (node (lf 13745439023113) (lf 14362001480) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 127554489745446) (lf 35737953542185) (lf 35737953542185)) (lf 6376054815) (lf 3285391))) (node (node (node (lf 4764852231) (lf 774702703623634968) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 882795697320525860) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 8707908129171172032550) (lf 581699) (lf 581699)) (lf 15638249700)) (node (node (lf 112711552868493) (lf 123155906297886) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060943) (lf 7305703361494888349704) (lf 61026184060943) (lf 61026184060943)) (lf 121509793800333) (lf 7852597337)) (node (node (lf 46732801187861) (lf 11677532206) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 90169885884436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415255) (lf 3309863)) (node (node (lf 119307280507017) (lf 792718755695558664) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 118759604551736) (lf 864792845495992472) (lf 864792845495992472)) (lf 827427) (lf 95668450738216))) (node (node (node (lf 40134925950981) (lf 123155503644696) (lf 40134925950981) (lf 40134925950981)) (node (lf 57727112241161) (lf 891809493645049904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 8560181064089500958776) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130307833233580)) (node (node (lf 87420906365063) (lf 98961281417256) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 1153030365385375752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 647245) (lf 3162371)) (node (node (lf 7822230220957885309074) (lf 98961281581108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 108861718052886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510288921) (lf 3391803)) (node (node (lf 1269899) (lf 1044920335097200652) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 130855172161606) (lf 1466539) (lf 1466539)) (lf 8929278100447367282850) (lf 1597512))))) (node (node (node (node (node (lf 155653) (lf 684626313432203280) (lf 155653) (lf 155653)) (node (lf 10478164998020038606860) (lf 738675560569667598) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 134154915053656) (lf 4362575917) (lf 4362575917)) (lf 7315693605)) (node (node (lf 79790579942186610048679940) (lf 85767141785628) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1044936279022436408) (lf 57727112224777) (lf 57727112224777)) (node (lf 98530627489893313900199942) (lf 8707908139066776682552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449731119)) (node (node (lf 6420178585566483398790) (lf 100060390408232) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365801) (lf 9003056017858387312648) (lf 26941189365801) (lf 26941189365801)) (lf 647185) (lf 3252619)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 17181098006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 119311374647448) (lf 3408193))) (node (node (node (lf 1409359877) (lf 94567664025616) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459926) (lf 10403102742) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 6789149506826970382372) (lf 4228309023) (lf 4228309023)) (lf 7449944167)) (node (node (lf 2885787659) (lf 112160655638556) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 81372987424776) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933166964745) (lf 8707908145663846449220) (lf 48933166964745) (lf 48933166964745)) (lf 16443662547)) (node (node (lf 3288473609) (lf 639016) (lf 3288473609) (lf 3288473609)) (node (lf 4362477609) (lf 17181016076) (lf 4362477609) (lf 4362477609)) (lf 102762974726248130400632852) (lf 3211535)) (node (node (lf 118208171532435) (lf 112163071557696) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 108862657576996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810525) (lf 3178833))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 15838961772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 7969885242734605287460) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577781927)) (node (node (lf 86321394720907) (lf 100066161770526) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739076749) (lf 135249057988616) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 8781713156148537688168) (lf 15772246155) (lf 15772246155)) (lf 16577781975)) (node (node (lf 14161191059) (lf 7822338316140471222316) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 7969732108252646506510) (lf 16308936883) (lf 16308936883)) (lf 1761367) (lf 3490079)) (node (node (lf 48932092846103) (lf 123158993305676) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639449) (lf 101166881374256) (lf 3825639449) (lf 3825639449)) (lf 1827031) (lf 3375481))) (node (node (node (lf 10134560903) (lf 7084369463003828371480) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1071946881670430756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7969885249331675054128) (lf 1613893) (lf 1613893)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 94563234840616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 8560117987306438590472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1062962225558880396) (lf 1693418338057388088)) (node (node (lf 99516339626131) (lf 116559910174766) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 129752305074196) (lf 134702322573461) (lf 134702322573461)) (lf 9076770979996205891734) (lf 3457327)) (node (node (lf 119309428007049) (lf 698136016963354636) (lf 119309428007049) (lf 119309428007049)) (node (lf 499755) (lf 135252279214136) (lf 499755) (lf 499755)) (lf 1876163) (lf 963877534184423468)))) (node (node (node (node (lf 155659) (lf 774698303698042896) (lf 155659) (lf 155659)) (node (lf 990878240020267148) (lf 882790748645785614) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 134155988795496) (lf 4094009373) (lf 4094009373)) (lf 15906709733)) (node (node (lf 79791760605869320014209030) (lf 94568469331996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 1071964473856475204) (lf 57728185999369) (lf 57728185999369)) (node (lf 117661100425350) (lf 1153049060304551992) (lf 117661100425350) (lf 117661100425350)) (lf 7449976937)) (node (node (lf 783713206245908614) (lf 918839882200645672) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 81373255860236) (lf 35737416622121) (lf 35737416622121)) (lf 598033) (lf 3449251)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 7231862349700968775702) (lf 135802102669491) (lf 135802102669491)) (lf 104576584825608356753915930) (lf 3547567))) (node (node (node (lf 2483134469) (lf 810727102998806544) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 828747553654112278) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 8560081973902582349860) (lf 12953575583) (lf 12953575583)) (lf 7449927719)) (node (node (lf 11476787339) (lf 123155772080156) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 8559964864919107715080) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899512329) (lf 8707836089169320017990) (lf 4899512329) (lf 4899512329)) (lf 1108019665060905138)) (node (node (lf 97316510998665) (lf 15033172008) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526737) (lf 6051198666989325418510) (lf 97318524526737) (lf 97318524526737)) (lf 117112149942421) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 117660629778496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 130852890460196) (lf 35737953558581) (lf 35737953558581)) (lf 15101305045) (lf 3539285))) (node (node (node (lf 1105927) (lf 810731499300388888) (lf 1105927) (lf 1105927)) (node (lf 1026919682161262724) (lf 16510050422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 8560262117887677497380) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047274537)) (node (node (lf 112710479093899) (lf 963857187447832606) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 6789140484234552836104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5167947789) (lf 1112522164304265398)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 9076536752677232869390) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 65426780905495) (lf 3260709)) (node (node (lf 48932092846089) (lf 117661971955796) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825541145) (lf 129754184122416) (lf 3825541145) (lf 3825541145)) (lf 141302345474265) (lf 3539321))) (node (node (node (lf 11208351879) (lf 864774696573861912) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 882796796832153638) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 8781623053369664536624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787)) (node (node (lf 43432789811215) (lf 918829986595848232) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524477583) (lf 7969876220142187741192) (lf 97318524477583) (lf 97318524477583)) (lf 5302214671) (lf 17248936127)) (node (node (lf 117108525703317) (lf 819754093462863924) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 8560117993903508357140) (lf 134702591025301) (lf 134702591025301)) (lf 48934106603593) (lf 3506485)) (node (node (lf 972878684850667656) (lf 738675560435449868) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564861) (lf 129755526299716) (lf 1564861) (lf 1564861)) (lf 1892547) (lf 112155286896675)))) (node (node (node (node (lf 1204357) (lf 79169669365776) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 10403086356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 135255768875116) (lf 12685058221) (lf 12685058221)) (lf 16443613413)) (node (node (lf 684626317392527492) (lf 95667980976156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 1098987171132375110) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 7969885260326791331908) (lf 4899528773) (lf 4899528773)) (lf 7449944113)) (node (node (lf 26939175854093) (lf 12885426216) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 101164465455116) (lf 4362477615) (lf 4362477615)) (lf 14295916691) (lf 3178761)) (node (node (lf 118207768879251) (lf 918834384776822838) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 9076536757075279380502) (lf 135802102669479) (lf 135802102669479)) (lf 1810587) (lf 3293509))) (node (node (node (lf 4630814725) (lf 105562780467216) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 11141341222) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 7305739405685070168100) (lf 1564855) (lf 1564855)) (lf 16040927463)) (node (node (lf 24740957888523) (lf 918821190502776862) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125901) (lf 101164197019656) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047159881) (lf 1153049061244076102) (lf 7047159881) (lf 7047159881)) (lf 134706416615636)) (node (node (lf 96766755192972) (lf 7527082324569524437036) (lf 96766755192972) (lf 96766755192972)) (node (lf 97318457409680) (lf 127552879132686) (lf 97318457409680) (lf 97318457409680)) (lf 134704738771093) (lf 3375389)) (node (node (lf 7896026205551489900678) (lf 117653516173384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 96768163708966) (lf 4362543159) (lf 4362543159)) (lf 14832803997) (lf 3490139))) (node (node (node (lf 4764803079) (lf 83568118530072) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 747687708499165220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231119024) (lf 8560081975002093977638) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7047028777)) (node (node (lf 112709673787525) (lf 7896161313535881281566) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 6789149491433807593480) (lf 1433647) (lf 1433647)) (lf 112713566560397) (lf 7986815065)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864341) (lf 8560262105793049591822) (lf 64325255864341) (lf 64325255864341)) (lf 122610110881943) (lf 3211559)) (node (node (lf 84122774184073) (lf 10402988040) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 17181311024) (lf 106115288703129) (lf 106115288703129)) (lf 140752589668568) (lf 3383707))) (node (node (node (lf 13356032135) (lf 112160387203096) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 1071947981182058534) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840311429) (lf 7969876246530466807864) (lf 125907840311429) (lf 125907840311429)) (lf 130307900154029)) (node (node (lf 81605370723237347941498886) (lf 864790088797028392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 7969885227341442498568) (lf 131403384938639) (lf 131403384938639)) (lf 7449731087) (lf 135255903944894)) (node (node (lf 117108525670533) (lf 8265006135112823734324) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 8707908119275567382548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5973385289) (lf 3424567)) (node (node (lf 1286299) (lf 882790748511567884) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 118760544075846) (lf 1564851) (lf 1564851)) (lf 1925283) (lf 13086867528)))) (node (node (node (node (lf 1204363) (lf 9664004112) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 828747553519894548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 135256305746036) (lf 4362592311) (lf 4362592311)) (lf 16443547813)) (node (node (lf 83572548509830) (lf 864776895194464284) (lf 83572548509830) (lf 83572548509830)) (node (lf 8633859947400709554314) (lf 1108013062084804712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286983) (lf 1153030369411907652) (lf 5973286983) (lf 5973286983)) (lf 892977)) (node (node (lf 3288473615) (lf 117653516124200) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605713) (lf 129751768203276) (lf 35737416605713) (lf 35737416605713)) (lf 1744981) (lf 3178765)) (node (node (lf 100615582834823) (lf 123157516910646) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 91270471270436) (lf 135801968320663) (lf 135801968320663)) (lf 1728715) (lf 3227975))) (node (node (node (lf 13221568645) (lf 9664315408) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 13154607172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 1153022670682914852) (lf 1581121) (lf 1581121)) (lf 16577847527)) (node (node (lf 42334217805837) (lf 95668115193886) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 127552476479496) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 9076843038133824847960) (lf 1663051) (lf 1663051)) (lf 2023543)) (node (node (lf 3422724115) (lf 105564659515436) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 6493992582353198022670) (lf 1466419) (lf 1466419)) (lf 9003002018649834406084) (lf 3522845)) (node (node (lf 31337759301653) (lf 15033172040) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 129753513033766) (lf 35737953542169) (lf 35737953542169)) (lf 6375989279) (lf 3441009))) (node (node (node (lf 2617434119) (lf 7527046284777389129752) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 891802890870751259) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 8560118009296671146032) (lf 1614019) (lf 1614019)) (lf 15638249700)) (node (node (lf 95118293049477) (lf 783720896249823272) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 7969786148149640167432) (lf 25841409253391) (lf 25841409253391)) (lf 130305886822541) (lf 7852597305)) (node (node (lf 83418980840614172431630340) (lf 918829986730311726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 96766955749396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 135804116066455) (lf 3326247)) (node (node (lf 119309428007063) (lf 828747552714588168) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717040857240) (lf 127555697705016) (lf 101717040857240) (lf 101717040857240)) (lf 843811) (lf 10939334696))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 1044931880975925296) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 8560262128882793775160) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1067481769849749676)) (node (node (lf 96216999387271) (lf 954862082686615592) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 8560262102494514708488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5302231057) (lf 3187075)) (node (node (lf 7822230218758660702340) (lf 12080185396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 118757322850326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973286937) (lf 3473723)) (node (node (lf 33537050976269) (lf 1071941932861472780) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466523) (lf 134153707094086) (lf 1466523) (lf 1466523)) (lf 1876069) (lf 639011))))) (node (node (node (node (node (lf 90119) (lf 702640709391581200) (lf 90119) (lf 90119)) (node (lf 103914386137229) (lf 747682759824424974) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 135254426697816) (lf 4362575901) (lf 4362575901)) (lf 7852564549)) (node (node (lf 79791760533807327459983364) (lf 954848888546983964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 1071957876786708536) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 8781695115361749106744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943791)) (node (node (lf 711647915559436422) (lf 963870381587218472) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622125) (lf 1153049057083326472) (lf 35737416622125) (lf 35737416622125)) (lf 630857) (lf 3318163)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855654) (lf 6125057705276382412822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123159866687640) (lf 3440961))) (node (node (node (lf 2483101701) (lf 7084333429808762830864) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459918) (lf 738675561106538518) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 7305658340891777351716) (lf 4228243487) (lf 4228243487)) (lf 7047274567)) (node (node (lf 9597722763) (lf 10469621788) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 7305577260705321746440) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 8781695121958818873412) (lf 57729259986953) (lf 57729259986953)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 1008922871206674472) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 6493992581253686394892) (lf 3288670225) (lf 3288670225)) (lf 119311307530437) (lf 3244303)) (node (node (lf 100615985488007) (lf 954868679756595264) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 118758262374436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241820749) (lf 3244369))) (node (node (node (lf 13221666949) (lf 711652306692849688) (lf 13221666949) (lf 13221666949)) (node (lf 810742502000967812) (lf 15973179502) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047669808) (lf 8560181053094384680996) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 105563719991326) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812884109) (lf 17180983304) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053954476615417994) (lf 9076897090125446414440) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16577781943)) (node (node (lf 12013723795) (lf 7896125292435443646508) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8560027918612425900046) (lf 12282388627) (lf 12282388627)) (lf 65426915254343) (lf 3178789)) (node (node (lf 31337759285257) (lf 14227767374) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 107763951239216) (lf 35737953443865) (lf 35737953443865)) (lf 14967038111) (lf 3408249))) (node (node (node (lf 11208302727) (lf 819738699897421848) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1107975678689460260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 8560181059691454447664) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906726091)) (node (node (lf 7527046286980775231620) (lf 11543085096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 8707691939896383438856) (lf 97318524510375) (lf 97318524510375)) (lf 1062970472097464460) (lf 1693417238545760312)) (node (node (lf 117108525670547) (lf 123156980039726) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 135249863294996) (lf 103916265447589) (lf 103916265447589)) (lf 9076798002144061472918) (lf 3506479)) (node (node (lf 828746454143238280) (lf 698139315498287116) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 108864805060676) (lf 516139) (lf 516139)) (lf 1876131) (lf 95668450951214)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783705503087001616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 891797947900542990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 135255500439656) (lf 12953559221) (lf 12953559221)) (lf 16443580645)) (node (node (lf 79791760605869320014209028) (lf 7084333436405832597532) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 89464347826477860678565896) (lf 972886381565771846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126457193447558) (lf 8781713129760258621496) (lf 126457193447558) (lf 126457193447558)) (lf 909421)) (node (node (lf 783713206178758790) (lf 105558351282216) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189333009) (lf 6051207673089068548108) (lf 26941189333009) (lf 26941189333009)) (lf 12396644405983100600336) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 100060793208886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 7305649325995941199894) (lf 105015777091751) (lf 105015777091751)) (lf 1827037) (lf 3178821))) (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 891797948437413910) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 8707655926492527198244) (lf 1581247) (lf 1581247)) (lf 7986798663)) (node (node (lf 13624270987) (lf 819741997224230942) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 90169080578056) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745221) (lf 9002983994349209714758) (lf 57730333745221) (lf 57730333745221)) (lf 2007157)) (node (node (lf 792713258540826760) (lf 7084333445201925619756) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 6051207674188580175886) (lf 106114751783057) (lf 106114751783057)) (lf 134705007239381) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 123158187999296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 134151425392676) (lf 3825655861) (lf 3825655861)) (lf 15101305037) (lf 3359063))) (node (node (node (lf 1006706695) (lf 819738698689347608) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 16509788278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 8707908128071660404772) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 860261)) (node (node (lf 112711552835723) (lf 10603790366) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 8560027915313891016712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7315496973) (lf 7986913385)) (node (node (lf 15944596496403) (lf 123156845821996) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 7969786151448175050766) (lf 1482805) (lf 1482805)) (lf 103367511432038939215151126) (lf 3309861)) (node (node (lf 10330573028832560988180) (lf 123159530176596) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719541) (lf 130853695766576) (lf 106115288719541) (lf 106115288719541)) (lf 123709958095064) (lf 3187075))) (node (node (node (lf 13355835527) (lf 83568118792216) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 891803996086911014) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 8707908134668730171440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1071986469458493610)) (node (node (lf 43433863667727) (lf 95662746484776) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 8560172030501967134728) (lf 131403519221927) (lf 131403519221927)) (lf 7449731143) (lf 140753999085790)) (node (node (lf 99516071190661) (lf 8264961099116549947444) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 8781478922788425629716) (lf 134702859460757) (lf 134702859460757)) (lf 5973401685) (lf 3522869)) (node (node (lf 972878684850651272) (lf 747682759690207244) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548467) (lf 130855037943876) (lf 1548467) (lf 1548467)) (lf 1892515) (lf 112163272884296)))) (node (node (node (node (lf 1138823) (lf 918813493921382416) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 738675560972320788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 17181802604) (lf 12685058205) (lf 12685058205)) (lf 15906676933)) (node (node (lf 684626317392527492) (lf 98966515908636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 1107994368239648838) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 8560181070686570725444) (lf 48933166964805) (lf 48933166964805)) (lf 909361)) (node (node (lf 1140973581) (lf 112155286896680) (lf 1140973581) (lf 1140973581)) (node (lf 35737416605737) (lf 107761535320076) (lf 35737416605737) (lf 35737416605737)) (lf 14430134419) (lf 3211529)) (node (node (lf 87421443301511) (lf 112162400469046) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 8560172038198548529174) (lf 135802102669463) (lf 135802102669463)) (lf 1827027) (lf 3342661))) (node (node (node (lf 9463472261) (lf 79170072281104) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 11812429872) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 8560118002699601379364) (lf 12819226783) (lf 12819226783)) (lf 16577798375)) (node (node (lf 24740957921293) (lf 10603528222) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 107761266884616) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286921) (lf 8707908156658962727000) (lf 5973286921) (lf 5973286921)) (lf 134706416615604)) (node (node (lf 96766755192968) (lf 98967589650476) (lf 96766755192968) (lf 96766755192968)) (node (lf 864788446912544912) (lf 130851414065166) (lf 864788446912544912) (lf 864788446912544912)) (lf 134705007206597) (lf 3391773)) (node (node (lf 7896026205551422750854) (lf 639048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 101166210285606) (lf 3825655849) (lf 3825655849)) (lf 14832738461) (lf 3318163))) (node (node (node (lf 1543626759) (lf 954846689523728408) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 792723704772952100) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620096901296) (lf 8560118003799113007142) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7047028777)) (node (node (lf 95118293082253) (lf 116558836432926) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189316623) (lf 8560036922513145774088) (lf 26941189316623) (lf 26941189316623)) (lf 130305886871693) (lf 7986815033)) (node (node (lf 46731190542357) (lf 105564793733166) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 8707908115977032499214) (lf 64324987297813) (lf 64324987297813)) (lf 135804250415303) (lf 3227943)) (node (node (lf 119307280507029) (lf 738675560167014408) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 107764488110136) (lf 864792845495992472) (lf 864792845495992472)) (lf 140752589652184) (lf 94568939094056))) (node (node (node (lf 7305658333200028598407) (lf 10201186328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1107976778201088038) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964839618) (lf 8560172056890246201400) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130307497500845)) (node (node (lf 87420906365067) (lf 98960878764072) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 8560181037701221892104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 61028197523471) (lf 17248821441)) (node (node (lf 6641530511650192507012) (lf 105565196386356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 90170020102166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 48933972287513) (lf 3522871)) (node (node (lf 1302683) (lf 891797947766325260) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 127556637229126) (lf 1564843) (lf 1564843)) (lf 1990851) (lf 1335368)))) (node (node (node (node (lf 7158066364012550996100) (lf 6420241635954756255760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 891797948303196180) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 17181868148) (lf 4362592303) (lf 4362592303)) (lf 15369543845)) (node (node (lf 83572548509828) (lf 864776895597117468) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 1099009161364930670) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 8560262135479863541828) (lf 7047028807) (lf 7047028807)) (lf 860209)) (node (node (lf 26939175837705) (lf 589864) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 130851279847436) (lf 4362477613) (lf 4362477613)) (lf 48933972254741) (lf 3195149)) (node (node (lf 118207768879239) (lf 963875879145504832) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 96768029491236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728667) (lf 3260743))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 13288824902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 7305793448880598712356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911047)) (node (node (lf 81000833945388945089052676) (lf 98966650126366) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 129751499767816) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 8781713147352444665944) (lf 5302231115) (lf 5302231115)) (lf 7986667575)) (node (node (lf 5570207763) (lf 918828887084433452) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 6789140487533087719438) (lf 3691421747) (lf 3691421747)) (lf 8117540287063797563540) (lf 3359007)) (node (node (lf 48929945346069) (lf 13690847308) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 130853024677926) (lf 4362543157) (lf 4362543157)) (lf 15101321431) (lf 3457393))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (node (lf 819750800901554310) (lf 891802896575283236) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 8707691961886615994416) (lf 1630403) (lf 1630403)) (lf 15638249700)) (node (node (lf 112710479093893) (lf 864785690750451752) (lf 112710479093893) (lf 112710479093893)) (node (lf 34637770711055) (lf 8560081958509419560968) (lf 34637770711055) (lf 34637770711055)) (lf 130306960629901) (lf 7852466233)) (node (node (lf 86321931657363) (lf 112161863598126) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 101165002326036) (lf 101716973740197) (lf 101716973740197)) (lf 9076798002144061571270) (lf 3457321)) (node (node (lf 101715094446217) (lf 882790748243132424) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 129754720993336) (lf 105565532897432) (lf 105565532897432)) (lf 1892581) (lf 4832387112))) (node (node (node (lf 40133852274697) (lf 810733698323644444) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 1071953478740197424) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 8707836081472738623544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833036972)) (node (node (lf 96217938927759) (lf 1008905279020367912) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 8707836055084459556872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6510207049) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 112162266251316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 127553416003606) (lf 1499191) (lf 1499191)) (lf 123709622509781) (lf 3506491)) (node (node (lf 51129237020685) (lf 1098963530625744908) (lf 51129237020685) (lf 51129237020685)) (node (lf 1400987) (lf 135253218738246) (lf 1400987) (lf 1400987)) (lf 7047258181) (lf 1335374))))) (node (node (node (node (node (lf 286727) (lf 711647908646338576) (lf 286727) (lf 286727)) (node (lf 121506572181645) (lf 792718756098211854) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 129757942218856) (lf 4094074925) (lf 4094074925)) (lf 7852564517)) (node (node (lf 79791760605864921497911300) (lf 10469310492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 891820488761327684) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217821732469624815622) (lf 9003056044246666379320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911023)) (node (node (lf 783705509597364358) (lf 12214255656) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189365777) (lf 78074720927756) (lf 26941189365777) (lf 26941189365777)) (lf 630801) (lf 3326211)) (node (node (lf 47832447000599) (lf 864791188845625398) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 6493992586751244533782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778333) (lf 3473729))) (node (node (node (lf 4630585349) (lf 783705505234534416) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 747682760361295894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 8560036937906308562980) (lf 12953575607) (lf 12953575607)) (lf 7047274535)) (node (node (lf 11476770955) (lf 116558702215196) (lf 11476770955) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 8559955857719852957704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 1153049061109858372) (lf 5973286981) (lf 5973286981)) (lf 16577880275)) (node (node (lf 97316511015053) (lf 14227767336) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477585) (lf 7305649320498383061004) (lf 4362477585) (lf 4362477585)) (lf 134704738771155) (lf 3195157)) (node (node (lf 118208171532423) (lf 12885540928) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 127554355527716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820701) (lf 3375445))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049378) (lf 16375832692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187618913452080) (lf 8781541981979301953572) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1908841)) (node (node (lf 112709673787531) (lf 918821190503039006) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 6125057697579801018376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1679437) (lf 16577650871)) (node (node (lf 14161207443) (lf 11543363628) (lf 14161207443) (lf 14161207443)) (node (lf 16308953267) (lf 8781388847497343172622) (lf 16308953267) (lf 16308953267)) (lf 48934106488855) (lf 3195173)) (node (node (lf 48929945329673) (lf 14362001486) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543145) (lf 118759067680816) (lf 4362543145) (lf 4362543145)) (lf 1826975) (lf 3424633))) (node (node (node (lf 13355786375) (lf 819738700300075032) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 792724804284579878) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926090784102505085681668) (lf 8560262124484747264048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906726059)) (node (node (lf 1171471) (lf 864786790262095912) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 1153022668803866632) (lf 97318524510351) (lf 97318524510351)) (lf 8707854107422429315212) (lf 17249001711)) (node (node (lf 86321931657349) (lf 7084369478396991160372) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 17181081620) (lf 101716973625493) (lf 101716973625493)) (lf 9076798001593970114710) (lf 3375413)) (node (node (lf 972861642219094152) (lf 698140415009931276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 417835) (lf 118760409858116) (lf 417835) (lf 417835)) (lf 1925351) (lf 95668451000366)))) (node (node (node (node (lf 1106053) (lf 819734300642836496) (lf 1106053) (lf 1106053)) (node (lf 990895282651873420) (lf 1044920335231418382) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 17181769832) (lf 12953559213) (lf 12953559213)) (lf 15638241477)) (node (node (lf 84122371432583) (lf 783712102304301084) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 1044943975603830854) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 9003074058645175894072) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7449976881)) (node (node (lf 1187857) (lf 963875879145439272) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 90169349013516) (lf 3288719401) (lf 3288719401)) (lf 5839167571) (lf 3547567)) (node (node (lf 87421443301523) (lf 963870381587365942) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505339063) (lf 8560027923010472411158) (lf 135802505339063) (lf 135802505339063)) (lf 1810643) (lf 3195205))) (node (node (node (lf 2483200005) (lf 100065222246416) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 1044920335768289302) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 9002803831672416895012) (lf 12819292335) (lf 12819292335)) (lf 7986798631)) (node (node (lf 7453250302387237781643) (lf 864777994169024542) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 91268592222216) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166948361) (lf 8707908146763358076998) (lf 48933166948361) (lf 48933166948361)) (lf 7852433461)) (node (node (lf 79724123619464) (lf 783720898397323308) (lf 79724123619464) (lf 79724123619464)) (node (lf 106114751766673) (lf 90169483231246) (lf 106114751766673) (lf 106114751766673)) (lf 134704738771141) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 112155421147208) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558569) (lf 135250937036836) (lf 35737953558569) (lf 35737953558569)) (lf 15101304989) (lf 3424599))) (node (node (node (lf 1543577607) (lf 864774695634141208) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 2097179) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 1153049058962374692) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 860233)) (node (node (lf 86321394720901) (lf 112160789856286) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 1153011673687425032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 59928551661581) (lf 7986913369)) (node (node (lf 46731190509587) (lf 98967723868206) (lf 46731190509587) (lf 46731190509587)) (node (lf 29140480991253) (lf 9002803819577788989454) (lf 29140480991253) (lf 29140480991253)) (lf 119311441748167) (lf 3326245)) (node (node (lf 10330573028832560988168) (lf 123159664394326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 134152230699056) (lf 101717107974297) (lf 101717107974297)) (lf 1153045214564942040) (lf 3219847))) (node (node (node (lf 11208417415) (lf 963853888912949272) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 972868789379727398) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377247941) (lf 1153049059767681072) (lf 125908377247941) (lf 125908377247941)) (lf 1941613)) (node (node (lf 81604190059559036492267526) (lf 11677319208) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 8707745983091911983112) (lf 131403519221903) (lf 131403519221903)) (lf 5302181903) (lf 140753998954686)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 9002839851673342902292) (lf 134702322458773) (lf 134702322458773)) (lf 5973401673) (lf 3359031)) (node (node (lf 237595) (lf 792718755963994124) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 135253084520516) (lf 1548459) (lf 1548459)) (lf 1990891) (lf 5235081251)))) (node (node (node (node (lf 1204359) (lf 79170072018960) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 747682760227078164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 135255903092846) (lf 12684992669) (lf 12684992669)) (lf 15906676901)) (node (node (lf 79174032212100) (lf 8264961085922410414108) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 1071984265065775208) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8707755023276515573828) (lf 57729259987013) (lf 57729259987013)) (lf 893033)) (node (node (lf 26939175854089) (lf 5235081256) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 108861046964236) (lf 26941055115281) (lf 26941055115281)) (lf 16309182611) (lf 3293449)) (node (node (lf 100615985504407) (lf 12214452278) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968418983) (lf 8560181045397803286550) (lf 135801968418983) (lf 135801968418983)) (lf 1827019) (lf 3162439))) (node (node (node (lf 10000343173) (lf 9664266256) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 12349300792) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 8707691955289546227748) (lf 1564847) (lf 1564847)) (lf 15638257863)) (node (node (lf 42333143965709) (lf 94568603549726) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390243469) (lf 108860778528776) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028745) (lf 8781695132953935151192) (lf 7047028745) (lf 7047028745)) (lf 134706416484532)) (node (node (lf 96766755176584) (lf 100067101294636) (lf 96766755176584) (lf 96766755176584)) (node (lf 105564995960976) (lf 135249460641806) (lf 105564995960976) (lf 105564995960976)) (lf 121510330671253) (lf 3440925)) (node (node (lf 1253401) (lf 14227767368) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 107763280150566) (lf 3825655833) (lf 3825655833)) (lf 6376054863) (lf 3514795))) (node (node (node (lf 2617368583) (lf 10200875032) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 828752501791981604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 8707691956389057855526) (lf 565315) (lf 565315)) (lf 15638249700)) (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 8707610875103090622472) (lf 61026184060967) (lf 61026184060967)) (lf 130306960629957) (lf 7986683961)) (node (node (lf 46732801155093) (lf 918829986596061230) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 82473304375316) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311441649815) (lf 3260711)) (node (node (lf 101715094462601) (lf 747682759421771784) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897460) (lf 108863999754296) (lf 105565532897460) (lf 105565532897460)) (lf 843877) (lf 107213926793256))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 828759098861748272) (lf 57728185999399) (lf 57728185999399)) (node (lf 954875284410613892) (lf 7969885253729721565240) (lf 954875284410613892) (lf 954875284410613892)) (lf 130307833233612)) (node (node (lf 96216999387275) (lf 918833285130780712) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 8707754990291166740488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302231113) (lf 17248813248)) (node (node (lf 7822122132367603810436) (lf 918833285130944564) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 101165136543766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973385241) (lf 3359035)) (node (node (lf 1269907) (lf 972862741059141644) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 129755660517446) (lf 1564827) (lf 1564827)) (lf 1990819) (lf 589891)))) (node (node (node (node (lf 1089541) (lf 7084324422609508073488) (lf 1089541) (lf 1089541)) (node (lf 855771350710796430) (lf 1044920335634071572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 17181884534) (lf 4362592287) (lf 4362592287)) (lf 9003074085041038983332)) (node (node (lf 1138699) (lf 918820090991411228) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 76974940848136) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528713) (lf 8707836088069808390212) (lf 4899528713) (lf 4899528713)) (lf 1657385143260479536)) (node (node (lf 1140957193) (lf 112155421147176) (lf 1140957193) (lf 1140957193)) (node (lf 3288702993) (lf 134149814779916) (lf 3288702993) (lf 3288702993)) (lf 64327135043605) (lf 3244301)) (node (node (lf 118209782161559) (lf 12885491776) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 101166076067876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1663131) (lf 3293511))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 14496784472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 7969876235535350530084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911015)) (node (node (lf 81000834017446539126980612) (lf 7084369466302363254814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 130851011411976) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 9003074076237361938520) (lf 15772262603) (lf 15772262603)) (lf 16577880279)) (node (node (lf 10134659219) (lf 11543314476) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 7231862345302922264590) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834406036) (lf 3440927)) (node (node (lf 31337759301641) (lf 116561923440716) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 135251071254566) (lf 31339638497305) (lf 31339638497305)) (lf 1843423) (lf 3482023))) (node (node (node (lf 4765048839) (lf 7084360455804573614104) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 891802894427799588) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 7969876242132420296752) (lf 1663171) (lf 1663171)) (lf 1908966)) (node (node (lf 112711552835717) (lf 94562832187432) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 7231952413996934955016) (lf 61026049777679) (lf 61026049777679)) (lf 1062970472097464516) (lf 7047159865)) (node (node (lf 99516071190675) (lf 963865983540903982) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 118757188632596) (lf 134702591025331) (lf 134702591025331)) (lf 8191327264458147414166) (lf 3457325)) (node (node (lf 119307280490633) (lf 1044920334828765192) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532881048) (lf 130854232637496) (lf 105565532881048) (lf 105565532881048)) (lf 1925349) (lf 112163272884264))) (node (node (node (lf 40134926016521) (lf 85766739132444) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 882806692436803640) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 9002983986652628320312) (lf 1630279) (lf 1630279)) (lf 130307430383788)) (node (node (lf 96217938911371) (lf 12080021544) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8707908112678497615880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 647241) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 12080234548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 130851950936086) (lf 31339772698647) (lf 31339772698647)) (lf 123709622509721) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 698139315632504846) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295240175770) (lf 17181491270) (lf 855787295240175770) (lf 855787295240175770)) (lf 7047258149) (lf 639043))))))
set_option maxRecDepth 524288 in
private def p19862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fc22b8007029a11a600687450f9a1be2187c6f70afa1604432886910de1af41d98be282a305444ce89870d7a0edc5f1415183de0f242028761088a28e41f487810fa61dda002c6130cee13741b086e7056619e4070829d098e1ab43378681000a0fbc1fc829305621a242f486330c7e18f435986b50a660d341b886fb061e17dc38587bb06262d6c5e28b9d1792054422b85fd095211a41148d13047d1eee4cf84ff134d1c2e37a84650e0b24ac28089228bef1c1432888ee861f17dc1d48569061e1c2a3c9c41d087d1c2e2fb8856861f194437287c70e161eec34f830f10b91d4620e84408df71bec443474f8e161f1a384c7091142193c37287c70e161eec34f831309fe223a384c89d09fe226a37dc3a90ad21bec32886e50f8e1c2c3dd869f061e0c8c44646fb8dea0f3437d8891112e1944187825118a51bee28088a48c1b1acc2f486888beb115c234451d8f9a1e5a232c4650a3a2ee41338ba68a3b09f41398b9a88cb2e745e4826d17650d862c9859f09c1001626e86eb0dce0acc30986770cf20a742638361058e1474209840f021e04dc09986b50d721bdc03085e90bea146c299857d091e183434482d305e61c140028b11161e2c545858b1704fa1192002c69d173a2ecc136802b0bfe08a4002823b176e1d3c42a87090f290016313822b0bfe00ac11d87450e921bec38187510e3e094c00280be8e0b2c645fa8bc917722e9c5f48c0d04ce08ac317805f0056182411d8cd904a5119624e84590bfa00c423287930e0a1d3434e8b250a4f08a411d43618c260b041ff86a506c21ad228ec2c70826103c35c86f70a661604306851c812b018c04a451d87be026c28e852717b62f0c5ea84ab02460a2440945278a4e0a1434e8b1916c204740e288008a4f2f4436a8bc88a3b2acc55d86d51585137637482b30c2619dc33c82bf09aa137428e85a1160e149c35946a38c66195a2fbc58107a61bda28ec65f06d728d434e8a408567184c33b86790dd21b9c37582b30b26167c2e684e10dee0afc1b5851d0d690dae1f8844b0b3a164c1b5853d0d6614762f48659058b292c51f86d314810ace37586e90c2619e433b851d057e135426e82b3058a17342d083ff0dee1a8c225835f0d69147637586e70dd2184c33b86791aba17a42fb86a51ac216b42d886f70d72103c67283ff055e0ac42258d0906d60f3432c825f0a39215622b85fd095211a228ec8550a3a2fbc3698be890ab2f1c34e8c008a3b147436985798d3a2f4228ecbc917722e9c5b082670a3a21542bc89249ac31bac37485cd0dee103c3448d5f85260ffa6aec6130d661ad42d884130b9a138437b859b0a7a0dac1b1844b055e0ffa294c61309a2135c37485a10d4614a43594d5b86d20b1a583c6a30b410d461a885ff005e08f208dc12102362c1a6acc5c708721bc20cbc431032d355e2e186c70ddd35560f884230306085a3d7c1f1084a03b410c422383ea088a22ac5bf0dea10b4378417f8f5e1cfa0bcc179002605fa05ec00b0006132c05e4453845e00e430d83690495027622a83eb08a5026e04e800f01351bfe0228476820b006c00b85c502091bf600686ff0df9354e33484c4892301c42484d0b8652342a397c7c90e5d124622e855b0c8212426a8c4370de5353e30784749a9b17fc11d4d4b84620e4413145358a5214d42d04d49846218e41304347868e0ffa6a3c5b109c9351619f839e9a8701140bd4d41803606b269fc45b045e011c00e4d3d8c2a135c23e47278f9e1c9a69dca110b4134e630e804708f134de3da87929a6b1f3c3a34d338c6e34ba698c7090e9d0ba600e80af83f202ba172c2e905ca0ffa245c45d091534be22e848c9a5b18f432282f69a5311746944d2b803606d2694c6450919349e32182629a4b08c41324cc98b5e33220b7c417041905960b98165003905860b0816f003908362d9820c9a4711742484d2188ba19142484d1583e6345268fc7911a3b1f0438f400983e60022394c7b90e51346e2d788a28d431a84359476d8b5a1382387c70f0ed934663e7878e9a2f191413147ad8fa61eb23d7c70b0f5d34562da80098822083a003c009000e00043048469047a344e3c987b50e9934462078d0081c316d40704d0f8ed21f2439b4d0d83ea07e40824c0b85260bda601c6350cad183630686b50bd2195a330c6610db21b6c5ec466197b61b74600465f8cbe177433047bd97c2300c36f8c0a8e1b1c343de4d0b881e112a684c3d31995341e1fc82fe9a0b03741074d03846608d41ff4d0185260b3267fc4c10b4133f6034810499f7106c6704cf98f061cd63e8873499ef100c49f4cf5828e088a679c45f08c21682678c56d0a1e148a677c0df04820b3a676c327088533ae19f8ce499d310144504ce781d6333a672c29308260ffa671c41502d2111a4a8c20f041610540bd4761883a106c4a847118f021c443b0876f05c60f9c1c34ce1867a0e1a66fc17103d9065e0fa819704453376319860d0cad336e30c847a99b31d14085c7cd0ea10426084801502151e2638787888ec71efc3b14cd78fa61d8266ac13f0039334e0fa822499a3144429f4ccf83e20c9c20f8443043233363c0873d8fa61cf23a1c7b70e85332e206844a81c307cc0708cc9882e083a106c1f302d60832663c5ef0bce07d41118199032e1b2a223c1f30419111622383e10889) (ReplayFast.packedGroup 6 0x24923e3c05f1a2d0dee22e837a84cb08c413244fd845e1f1a11dc6030475118623084fc8d4b017c352445f88be354a3d7c5bb0f5d0d4614083508dff116c37f4d0b8852342a69ec45b1a79352e22d8d4e9a3701bc6a54cc983e6332214dc5ad1a3505260fb8148846708cc14d42618462098212fc23104bd131622f84c4841307cc104420b83e6082a126c22f0499092e117824a848f08bc1234249845e092212ec23104b911de22d847688fb116c23e434b846a0d2a28cc4610a3109161178244844307d4110422783ea089a10fc1f5043d11e622d847888eb116c23a4d2780de349a684c06f1a110b9e11982e69aeb01ac6ba4d578866355a69cc45b1a7136c602c805f16711ece288855c86c7063c00e42d186c60ffa165c2cb07de0b423bec58b07d21df43d94daf825232426d6c0670aab18f469743a588ba15541d24dab978a12121cac615072916162e0858499d710bc675477d8f6e1df23adc77f0eb5199e13b86669b531304272438987120ffa6d3c03b147d349e118839b1a4d367e11883930c86097a131c23104c609841c482e48cff16d433f4d658462359244dc64111351ea63e887a89adb33e421e4b0788b2367a0a3cb070b42051c28c47a380e6348229bc5370f4511ae22b846a84ab08ac12a46678456189c6b642e78cce0b9a6d2c111010d1c7e037823107361c7a6d1c6130d4123be11888ee9b43008c0e380889b3f151c2434b5784562d5a477c39111dd367605485a09b3701b46914d658c8635926ccc6630ced063609c81bd0319365e31b86569b2b18dc246c45d00ce1232390c7cd0e410e3e0ed838e9b27077c01b80989b23183c6ae4d8f8b7e17426aec5311ab91dde3e9877707d136362f3865899b308ac1388cd89b0313d46c08d8a811b182c0464d8b8c5213d42424d898bde1a226c3c23111dd36160e9809888f7116c23d4d83890a360607987250f3535fe2d9820a9afb19646bdc5df0d1135e631c88969adb0dfc12a439588b635b21c7c559072a06ba15dc38b071e0aea6bbc139031935d61758d489ae717ac2f6801c9ae30b4c0834b5f96be1e7a6b7c45d0c1635b602084db08f135ae26c84d30b410b9e17382af01560a6a6b4c637112d359e3058658811b198c33d408b886e0ffa000c08b000202326b2c39304c5358e22b802708d5358633186889abb116c6ae45658aca19da3c7c60b1ab508b6116878e8c5f08ac317838104a93576022847a9ab718e432c4d17845618c412a4d098c72352a67ac23104c5336e21c85c70ddd336616a825299830bb46a44c9183c6026a640c43918f7171c1114bd9801e006430c852f08f52f1e298817685770aec15683fe978b34643cc4b7b8d9618ec22a4b5f8f6a1d625adc2bf09b6038a2a9c5530aa216825abc2d704a52c9633c85658bde1aca2b1c5630b2a159258bc0731a512c2e30c852f000d2b0622d8cda954318b42a584868e2f1ed438b4a3f83b2123e0318098874b1904033848e87470e8c1f983a486a308a41a84a398d660d0c35b47558eaa1c963e0872492a3004c00781aa8f73003c0d6448988ba1222395c7b90e550dee036848c86ef0dec1f68376924b16ac2de85cc91df01cc68b489b8aaa122244bc60f0cad22464ba8401080624d20d9c1b316ba071c5ec41b3838a072c5af41af8366005c0d7488f911e22445d3827f17b52246141828b173d223e55d8ab305022ab2446caa315820d54556486f845e00fc12246b987960f1c42f41c383862d7c5ec81bb16f5070e35c8b5d03862d5a35cc1c9037a2dda35bc6b90bc21ada33fc01b0196254233ec67f0bbe19f23afc7bf0ebd217635789a890030a4417147c78c3a09323d1c52b0b4108961f883eb0b820892132c431086a09923cbc5bf0b990a96217839c847708a401582a504751dce09f817a8ec30294071474783ea33d42d0471f8c860992385c6f50ba5175622d85ab0b5a11f22e9c5d50b1a174a384c7c90ee5083e0f9820e8e0717042e646fb84660a5400e410380a6040a374c42908951a96318848588b21212326c64d0db61b64640464d99221b7c660460d86f20f7a2fbc6d10d9e31ea299c04502ed14b6118863f0bf114a6085871289fb051c2a8851889bb04840918aa086bf20b4357883c861f021c159c747045b1f3c38a41518a3a1e8a081c459090a021c051c7970f9a1c4a003c45b007611ea002c6130cee19e4263800509b6135c37486e70a5208b400385cd0a5e1ae435985e913d20fc41fe8a4b0daa028c16383690d3a29da051c34d053a0ae4518802b02a21d24381871f014602fc050868905de2802051c1f903ea043c08a811f1402274c17780610205001e30986770cf2001426d86e70dd614a411683f107fa0fec37b82b3000e028c22582b906e214e430642b38c8e1ae429782c4845b184c3518a4082a308a401585ff047d028e207836908920b1a003c40f0652356c68540058c2619dc33c80e1098e1ab4337868105661ba437386eb09ba0d8400282bd05720abc68183ff06761a9435986b50a5a14cc1a6835f067e33cc2fc86870c6618f400386f50145053632887048147028c4cd899109fa265a051c705076a19445ed400786020a740038bf517d22f6c2498029061d001e37b857d0ad21944327864d061e00a4384800702a100a61db83c9130d001e1168b13173e2f545ae80290146)) (q (ReplayFast.packedGroup 6 0x4cc2c280ef05b603c403280bd165a34845a0809900762cfc01a8b09006e2cac3db8b4519821f2416e47b780ba189459387c70a961e345a5851d1aca121459e87c903761f04428828716751616078806505b603bc05e87b70136026401a8d2102662dd4660858505b91ede07880651a420b6c07780bd0f7a1edc5d147c7805a33ea3dec0651a42026401d80350f791ede27782dd85ba21b2235c60508d503c632f80f08efb1df44658183131d1df60c3818511810b764d98187030a263416e88c88ef7061c24340f181e22d1405e8b2d05b603bc3db40f1817a0b6c27580f10ef603bc232877c81e303bc27582db017a03c42778b8d188a1ede328877d8efa0b743db40f1973603bc16d84eb0136043c3e3812b174621b402a8d8b0f361c9407882db030a26ca078c0f101422c3a3e3c2db017a2e3c32889168ef72e34277877a8f6f214448d818511611df6428891b030e240a333c2d504a519761f583a6801b0034079435380760846307847883fb165c2e8413b80ca0262077c0ef06a607f4095813b0f6d07f63be835309d602f40fe80ef006a19745968b391682077c59581e3167a1edc02e82770cce1b6c1088753169234645858b3f006213e442a43538efa13ac0fe80ef017a197c0f18035174613bc1a9865d02562e7c48b87c7174d0d4e0f183528fdf10ac10f47c7850e2e723bdcb8500ae2e345c78b8704e633621a9cb75173e2e6c1bf8b9f174e2e6c13b862700ae09543ac877b1b162e8a108c37f0f8d07f65a380bd03fa2cb41088d051682126c5a181df03c62c2c6bc8b2b167a2d241bb8b3906a60dfc3f787c910611fbe30786a28423019c3da82108cbb019404b41fd89d607f40ef8aa083fb13ac05e87ef03c62c2c1bb81fd0c1e35e432e8ba316b22e7c5cd8bad09de0dfc1a9883192d60e8c31a88968cbb2e245c886d10cba18d45c9482b90560ef44184835868a05223f7c4eb154103be0778b2e8f6f197c5a247078b6a082a077cb0f017a1edc3be81df168e36cc2758ba116ea028401684cb1b6a03ba174c7910bb217d2077c45700aa26cc3f787f1106a1fcc048808f05d223240c48ba30df21c1c3c687a101dd2d7e2eb85f4968f13ac5d1849317410036392800c8efb1df45974b27805a189467d8bc5090d2c362e3822094bf165c2e6497980ca1f023decb0d171e2e345c5862509de01640168dab19f51df627587b70efa1ef403387b5188230fc2548c4a8f6f2cbc16d84eb0f6e077c0f18b0b06ee2e8c277897914be2e7a174c2210b2a0ba252fcb5906a62eb23dbc4eb0f6d296e2e082208f6f0b6c3bec0bd174613bc4d98ba3174a151c5ba458589e613bc62344f18a722b02275c06709150ba610f822107e60fd42cb814905d10b76218821e85b7197c0fec1fd00ce2d1a108cb4516be078c5858b3d0db62d220fec48b168d07ee26080ae827b29742d040ef8bea175c24240bd817a04f403187b7002606c40d6843101de00d401d8b2f09de36ea05ec0bd00c61ed45d1413d81de018c05e87b50f6e00d46db40ef80c602f43da87b70076004c3de81d9035a06c4218858519a502f63db801300c635f46dc81ad0362026c67980bd1a4e0e440778b4516821f243e0813b8d3a2cea077c4ef188a312436a8c32817b043c1088037006a00ec00f8b2f09de13ac2788c4514b6297c5938c3d16d23094050845719f608ac02b878d0f221be43908d1d027a04ec05e80ef03fa07ec16d82dd0ef933ce6dc80630f6e004c0d881ad086200ec01a8cf31b77334c2c6859709c226bc5d084cb161d36e66be87b7007600d46798db7812236cc41a8b2f1b6b13bc5d14db3965e04545874cf380c633ca6bec063091533ce2458cf3188a12a461e4c418966129c62047b780c61edc04c81d7173d353631284849a0b2d1424e8b4096bf2d0c2598b448f6f28fc3db47c78d4a2d7c3e347b78f6e018c2458ba5165e2a845d1805909de26cc2a28baf0c6a025c48b8d27021e2e6c352826f0f362e74392812b161e028407982d305be35f45d547b780c6122c51f87b7174a2cbc5d18ba709de26cc48b854504ee2ebc6938b9a99f7132c42a4cf3893a124c6204cd98c620b543adc75b0d49310e30a8478968f2e9c24e8ba295432e9424d8ba28fa7030c00e47d19b1618c416a875a8f9f170466947cd8b5e082a3e4c4ef09da2d1a3aac0f30eaa094a3dbc7b718861274625475b8f421d6c12947c185da1efe31f82608f7b1ef46218493187d1ef6253849b18791ede259849b18891ed631b8d22828f33cc0a340058cc60012330c6610f791ec60288cd88f4b116455045f78d9a17da3cfc2291a9908060f78200842707c4109421983e208623c5c5b51a0908fe114823e847b08a411e420383de080a0ffc1ef03fd119e22b846688db115c236477f875633ea10dc1f10435085e0f88216842b07c410a42578456095a243c459090d094e11582528907116424147758f161dd239dc78b0e751cc63db87308e0f1dfc38347198efe1c623bdc7b50f3d1d763df875c8ed31f243b447018fa21c022c5c7d30b151dbe3e9876e8ef31f043d2471d8f9e1c7237cc7cd0df1162e3d8858a87d31dec1f447018ef20fa2006c70100191be637c800c8e0f1c1c0064b258c262c926c5c63100be13bc2424d7f83e635fa6a9c63d0911353e02c8d8a9a2f16bc38149258afa) (q (ReplayFast.packedGroup 6 0x8401389f29c7f0fc41fb844a9b1b182c6c6867a9c7b18a40814e3b84f60a1452b4e39804a00844f5424d8086093271bc69d146938d61698e1c987f09f461f4e3380a6121a718c1f703e6010c0bb4e2f8cc614b25a5cb4b0f4938b612082c691df014c028804f14f2299c4778a289c570a2c1418a77172229526b9cd67104134c6029827f0396022266ec4e10cf5250e0fb81f91ae524ce16f8a6691130ff41fb81f903ea18cc31c82f70219216e30d8246904328d434d8a428107013c0dc808288db028408980be823724cc49e803903e6222400f88e11c2a1efc08d885b02a6055423687951a62195411f8a608237024408d8820926700ec01c803719ba07cc44483f10b260fec2ce83790a8224cc0ac89429c5312dc6258a8e951b127c25a8a8c9c4f17d4712c22d010d388e1c88950835707dc0fa81b7038a06e452b8a25072206aa50ac045142935de02781b91aed38860868d3a9c3f387c16c82d514e5387e2cf85990b26167450282d71a7538760fc81f50219386e53582d5141538660fb81f91c312e1e0fc81f5021a3434169810f170d3866124822f0bc600723ebc41f08811f560fb81f90faa1f5c00e4e179c2e099c13d89d69c2f294c13889d49c2b385413e827314a53856530826714e108560c28214965f19140398b2e848f0da41234e138176080a708c7090f09383e33485a09c1b16cc05685a0834f068c0d3801c849b0dbc1264e0b886217140d48222833317140cc82209c1317140cc822285fb10c40d2821e849b186c12642f985fa0fd417c416b82d635fa0b4c41502d1162e287858a92d30ef41d989689c0f100c18e843e99c716bc6714e0581ae082a701c5bd0afe1732700c6af136d0f4e21686f507a537fe321825e87a710341e9844e9a4301ac12e4291852203b4171439f892234841cf4db98b0236e2637c651063231ba387c70f0dc937f6328891c86b7101c11c83c106b505a60b482089bf7185c12446a78d4e14626fcc5af1b1f1bd46c747438e860b8a6fbc06f04b91d9630b82468e871d0c3b24db78b5636da68ac0d71a2937d62df86f28e1f1c3c3e54dd1812204da4c7c427131d36863e186e28df7105c06a820902ba059c6d08591011e007437d8dd1025202ba6f9c5ad0b9937c60688df09bab0ee46ea4df1818a00726f7c33f06e937b62cb84e49bd713846f4c61508f5379e3b78de58d7a1dfa3d5c70f0f55378e2d78cc9088e00f4064815d0039378630c84789bbf18fc12f4db98b7e36e26eec06b05f52d3e0848b4e9ba7105c6e94ddb8a260522629c26b18a5376612c80fb05e91cee39d87aa9baf1e243e54dd5864610fa6e9c5af1b41374606a8209059a0b1c0b38dcf8c2e092a6e6c5110abd173e2de857f0b9d372e52f84e482e305c41ba4dc1881e37026e4c061021936ce0998137058e01846d94dc78b82065a6ddc4351b75371632084889b87054c1004a3f92a228fa6e0c42d0dea11426c4c4550b5636dc21685bf0dde2dee5bd863b1b1136fe216844e9b7b0cb42148450830f061c1c34db78b7a36da6ddc0fd0f9d36e62d585ce9b6f15f42e74db58c72097a6d9c039013136ae320848c9b4b13142d04da181aa083a396c7350e5935f630986b50bde19da665c427079a332a122c043048935c63088246801316bc0044d4f8b5e083a692c0710915347e02884a30c6202240518486968b18245a24d0580720922103c03d02fa07cc10385a099ab01a466a4cfb968a04741874aa180d62a821f4c5ff004a1c543898d3502161e7c11e8701080e0a441f44cf395420bcc0d4810c87d3189c028870104aa0cf421082e30ec60fa266cc5bf0ddd312e03685548a3f04dc40a446b8a3e11aa3dfc06b0f7d31262f48d88988f010426c8478988b18740238248975b18745d64b9380862e4a597c61d008e2cba620c04108ed30fe2ff8b44987b1874023847c88bf02a422f4c33855619ae3358232984b00840268da4978b0da41254bad808e11ea394c72904792e9630485f50a4e131c14e876089e301142784b578c562d5a5d1c29f017d2e4e3088b9186ce092a5c7c4c7171b18242fa4b8b8c52008408f84ed02052e2625f866c8e531ca40ad4b87810e14a41294263970a098c2ee824b04920d7415582e507fe0e3412e4b85856a0d941224b758c8a09825b4c2ab07fd2d660268d4f1697028c042409583b202525a4c4cb12292d1e0308125014a2c1a5a2c02b053e149a5a1c58d0ac12d0606c84e2967f064c0a44b3d80c6075c04c4b3b8c22092259cc5950b992cbe67a8261049633ac1244b2d8c3a092a595c2b704912c9e03181d701252c3e01c8244961334d41d6823c8e97019c04b47298e521d2a482c03b012d0dfe1d483a306fe24123b8c4cb0f8e347c05f47018c4e09e4129434f8e2a1c4c69a810b047a149c1298255080e0d3c14884210e021dc41c344e980a209e46d044e389c61644274475b8c62017c16b84ed0eb52c1e318805f021635c41294aa185e618fc69247bf85e61efa4d9c05d160d263e1e8844a931b131c33b444d884e11324b5c33f06e1232e3218260919314e423e48c185b2209a42ac5e70ced21463198d609063182c35147d1899221520a8c6a502a214323dec43307fd1ede1f7820e8b0b18f469142dd80ae1f4216dc43901e3171c66940ef8b5a137a05ec0ef01e2019404d8099006a) (ReplayFast.packedGroup 6 0x40fb81f90bb2147c059801d048e385446d829f14b212a453042478b3e16642c9859d048e34cc23345d983ee07e422d803b0039147e51a845707ee0ff417a81ab07e2053c163859f0b26138428f88e888cf119c536451f9c2a167c2cc85930b3a34cc71a846784ce04f222bc3f707fa0bd40d5814f000228d44fa89ed13c627ac13382d508ba07dc0fc82470fb20072123c59f0b2600ec27088ed11d213dc47541ab829e28d41fe83f7048e0bd40d589ed13c627ac13384ef05aa23b20d5c3f707fa091c17a859f03560fc40a782c7000228d42c984670a3e138422b84cb1c5204845298db1140618c427780a105aa360a28fc3f707fa0bd423381f703f200ec4a1801d0be61f943448e1e88cf07dc0fc849308ae00ec4a1801d0be61a2470f87e10fce0a7c3e4445794b2282c535829f09de0b54497424787e20ff40a782c7000228d42cf859313d208b412384e1049a12741c7c4931511093670a8b491475091e70a803b14620a7c3ea422d9042182c12341ad87fa0fdc70e41ab87e20ff40a782c71042167c2c9845b0bc617c466e414f83f207dc69f859f0b26138411780010072007405989e903f207dc1178039003a34fc51d84cb09261fb2059c45d1479000600080b3035613e40a740c1818227d20d5c1f703f238e469f89f2829f02cc322814f13ea127c51a81230002131c4108e37045a182c0d586291b3227ea0d5c05302061214138827b050a1e844f689eb13e21c645c98d09010a27940dc89e6829f28d471b8645045a0004265814f104228d434a88311515053e0598021146a048c00084c71c6e1914116882107fa07dc1f881f91a7e0b1c04686950a0a298c548827b00a6040c2eb8cfa816700042638a351c6e1914116882107fa07dc1f881f913a2132c4ee8d3f058e02344f04001904228d471b8645045a000441889e08003208451a8e370c8a08b43058001093e1a543518a90800328d471b8645045a000405940c189da27ea059c8210c1628d434a86a313f500060008a35016609ec1f883fd046e0b1c46f40b38002008451a81231c6e191411688210b3e0ff40fb83f10b32164c2ce81f901660b1c09e805301820a1470b8e3b029e08c46848d650f4228942b38a650e32152c04287e3128a06ac00e8a1506c103063058b8b08ad02ce51a88211c6e1914116860b0b3e07dc2c981f91a7e1384059891504e2356c53640b38b3e164c0fc81f71a7e13840008021146a048c71b8645045a014c05987990f42346438e871908da0304043808504e20a140db89af09da06b4233851b02aa38c412641ad951606b4505424d8f62285c3df89fe8167167c2c981f903ee34fc2708001146a048c71b8645045a208405982850b3e164c2708821146a38dc322822d0c1620540988247911219620d6c7bf14d502ce02981f903ee34fc01080b3035a1e3c12386a5090a2d7c535424789da13bc418859f07fa16641fb85930b3a07e40fa82f71c4106b65c980530f2a1c64043808504e21e3c0db81f703ea285c0dc81c7144e29bc1c781ad14ea150c3168e328167014c0fc81f71a7e008453f80b304e229a41238715010a09343c88d1d08da28243df8695150909360db81f903ee34fc53f81f50bea119c2eb851b1c6638c42a18a1b035a06e451542479a321c742fa846d0bae282424287bf09da2a12059c1f903ee34fc53f822f03e6021c47088810fbe1c5400e8d19008609042338a1b02b223da000c021146a208471b8645045a182c2cf81f70b2607e414e829f00021c543898d190a3a02cc0a78d3f09c202340fc81f71a7e1a5454587b1150a11ac1238a9c829f167c2cc85930b3a04f452b8053029e34246b28a250f4a29920a7c0531c2e0932059c0010e2a28d414f8021104238dc322822d0c160a1428f814f171602cc22bc6a314c509365298d8b0c622e1c50140b39716116468c829d0042167c0fb81f30b2607e469f84e1011a2a2c2fa85d90c0a2a7412680b31441053e68c829f053a167c0fb81f30b2607e452e8d3f09c22a1c22b85f50bb21814549824d143a02ce44080b3029d147e51a8285024619142cf81f70b2607e40298a5d1a7e138428f4001946a0a7c14e81231c6e191411687eb00a601440278a6d14ba28b470c8d0900862a0450e8285038a00023f5ca350042048c043831914691ec65318a8517262882116c59f03ee07cc2c981f903ea27e44ef8a8f0042048c24f845900a61ec4116829f14c208bc69f84e11512227c3f587ed016600740218a1f029e1c54043808504e20a140db81b914e2388c541414f9a321bf40a78466845b27e44ef8a8f02461ec4029849f0042167c0fb81f30b2607e47218a61045e34fc2708a89113e24f43f6801d0086090450f897702a60564042822d08cd390e3d88053093e00840fc81f504f62e2c0438cfb152e1c542eb871d08da283c5c3810d05e629c23d8c053093e00840fb81f909962a2469f8a6104f633ec2eb84f90205191671b8a411042182c3d886450cb1278634a89e09c6b29ac52984cb1c530a7c49e47b19a6611fc71b8a3507fa07dc1f881f913f2277c5388021023a09c40288695152e1ec45448d3f058e298414f880b026238a467d85d7170d1ec60288271023a008426584ab010e1c543898d19021617d42eb87b104a638d45074e41850a2a0a711ce23145d387617b8e1c93e7)))) (q (q (ReplayFast.packedGroup 6 0xff41fb81f505ee040c084810f010e1c4c08582d882070da423f812304fa040a233ca4310620daa1b4c6290c6229ca16cca4516ae28ca0d6c4c705b1007e51a836b022e007a096c4ed1c79045e31c8368803f121422c800f0002290c1b5860b0032119c0078001008229ac5368499003e29cc0d68629140a045c096448588b2003c0008a4306d6182c00c848509ea119e331846689eb093c00f800f035a13d4506875b142113d60288117010e1c4c085851d16ae362c5484485801e0004020846d8956127c54344678cee037c33c445986d618dc1b4cd6714850d9e0288a3285b30a74072422d89de040a0d5c5fd0be904b627a810280eb0004036811300ee006409881ab07ee000403683fd00e60bd409e8a428033290c3d280750fda08b41b482c3000201cc03a87ed06d20b0c000812d045a01ac03783fd0b320fdc2ce836705122a3c5178a0f08b200643f482fb152e159c54d82d90fa911662778a8e86cf01d43f6822d06d20b0c000806b0c2e003c124829d025a092c1b3806f0096044c2338a79140e121450c89ef1452028427a8023037229f404286630e2a1c744c680be86d30da453d828314a90da6144827b14c10066331807507f61674116863f025a346c242828904f62a3c5078a2f14c2116402981170c2e0b0c00089f90032003c01080a10a5a092c124836706d20a7450f86ab0272367c16980f30e461c9438e86fd0f3611b42ed8755098e34e4544448580ea04b42338a2914f229ec47782830c4a2954242861705861e84000811313de1c640078021010a38ac0dc8a18825b04b4145828914ed04b67208a7a80eb01d414387df0586274c000806f00e201a441885e50a3e04b453c827114d9147e5038271140904b6000806907ee01bc1fe82f5022613d40968e1f126504b6096882680eb1f7c1618001050e0ff41fb81f51ace18dc31c863300ea0bdc28f42c3807e0b0a3efc2870f1e1f7a3f4c3fd07ee367c6ee8d648fbf385c5338a5504d627623d2c7a5148517ce3ef85f30fd11f7e4ed87df13bd1e96143859907ee1e9440a87ea8f4b167c2c98795057200fc02387a4902b182c418880798061bca3f3c10d025d091e02282468fc31f9c3f089de8fd71fac4e947ed850e274a3f5ca31050629023f4ca830506295a2f9c28b0be51f9e3f38a7104d629823f3c2790506294a3f0c9d704da27523efc281051627522f9c9df04fe2982162c1d301250b0e30b82c304910a1e14382c50f1e28ca162c2c5146e09bc13485f2850f0b1451b8a4105020a1c2f9ca310c1a28d2162c5f303c61f843ef8d650f1e0b123f2cd0d0fc7049409480008fc301943efc7df049a1f643068a308fbf182c4188c0307ee1664379465b806a02621c7c38f151d183601c87948be717cc00f803b007200d401b860d0bbe179c3ef829d0ce627a45188a3b0c121f8411f874d1a6e1f1c32d8a408fc3284c1a683551afa291a3efc7df0be518362f9860d0fbf167c01d8593006a1e96270867c8c1b026c2f9800f006a000401d859f0b260cbc27085f3006e00e41f883fb0cee184c30645f38f4a026208dc1f703f2046a2f8c1f703f217c42f9801c8f4b01943d2865f14621f66519826d14811f562a5895e8f4b185c3ca87a504911f2631d86888f4b0b0c3d247b184fa209a3d2c3fd07e236cc04d4795857237ea394c61b17890d4630383550e510ace15983508eab126424246a583ee07e4118807300390c3e3048033061e149a315c26b010d13ce16f862b09e61d52322c57f091118b64a18d2e8c0b003c08645ed80d604322f2ca7d04e229ca2eccccd0881147e09b810888cf29ec2528a7888af245c47480ed116109f613e84f309de2a4216ac07316e909f62cf85990b26167469d84ed1419093651a8a4104e628ca123c1f703e62f1a116c22d14ce0a24538422d84e209e453d41ab83ea201c2cf83fd0b320fdc2c9859d05f6205c40680ed140e34ec70f84ed00e628320a7c0fb0d1104f631e8d60823b07042a38d1e8227000451a89e902260474500806113a50306019860901822d1208dc5e30bca0072060cd130be902ce24e84a9150d000651a869d104202cc2cf8593000208c42ec84e1018220c43df8a35027a0ff40fb83f103f22a24265814f08ba007401c8037058e298450f829f0c12046a0a7ca0f0bb22a24547849309de26ba09ec0c1104238dc41889f8818328d400080b30462176441081f703f2030430b80390496250c00e8cf5199604f451d84cb13d104f62cf859309c21f7c19187e8818328d400080b3027a053c11885d907fa0fc41638d290b3e164c27080c11282238c0d584cb13d609f44fc41ab951209f452c40c1818206ac265893d092612a454741ab950e13b4545414f853a053c01c8e18829f053c4fc869113f5053e14f869514c504f605986391ae502ce05981ad016606ac1f883fd029e0b1c0008a35045a38541238c4b027a119a123ca35029e08b42cf859309c227a451d8a410952093209ec59f0b32164c2ce89f5053e04f2116c22d01670fc41fe814f058e000451a882107ee0bd422b80b31c3e214470a8247053e0b5461f874d1a6e119c3e38e1a88cf00ec3ea42d5941e0b54538424794a60b5450140b3946a115c1fb83fd05ea06ac1f8814f058e02cc2f687e1053e34bc52e40b3946a115c1fb83fd05ea06ac1f8814f058e) (ReplayFast.packedGroup 6 0xe124f5c3ab13d527d65e58bcd0d162f222c3c58704011b8635e856d0dc127ce00d8017020d262635789cc8e6f10240a9873709e925b64c4896d12e526261de83ad131127c61a283a0842b03ac10a48c1886623021acc1590d5e0d624b6c3b312d927be1de843c8707108c3b7873d0706084c12780e705e90bc61ff80ab85e202aa164cd5919b6331c3e4403f85263404164803f13db184412549eb8efe384421e49e98812169c0ac82008883106c22045f1884617c24f3c5dd0d6927966ff8ddf0de5250e1418c8a8ed3011c59647378e6e1da41ab48e192862f6a342c59709c11936342864c81c7278c47080e282ef003c0bb49e3802a003c07144e78b62139c2cd854093bf277c01c837093c317bc2f386ca8eeb1dd43e549df86e2186c12446598c1619642f38678834b06940d0801c93bb18fc67a466b95762abc1368aac815702ac33541878d7a061a4edc5150b41276620184428e7f1cfc39781cc8c370dc430d837493af19f45e54739806e05da154c739055127562158cd289bf16c426f47438d061d0a2a6c6bd0a1e15b40c5854c854f1ce415349d195a62b1c1408ad4926724cc46583a091d323a45598bb504f22f6a4c6c57703a125de67c84408e5b1cb40e849458b4e251249ec93d1856314c56e493d927a09e41418c2092bf169c202894582aa08024a1c26d17692506030806505e924f6564826d15a124ce19f839c925f088c0348cd28127024c48b80370411245e01a8092900f1a8c403491587f20b1a47bc64300d60982477c5190b4123b6476827f04ea2e6a476caaf04d22ab2474c8e904ee09d455d48e997720a2c55748e385022e6a470c0130361237e6358c670d1631a2464c43519c90b8617083e70705230636386f2913f1e04222466d8b3e19b22edc4130bb60dc2343c6871aa1226e28189c891130fd4167488183b6088a418c41f0d5508d611a87b0904f16346f64821852e0ffa1b1c19506c51fb62dc87ec820307dc1a08ce481ff040407f475f8dee336a316c0e9084a18b239cc75f0e71205666980a50e31065e2e381968fe71acc1ba47f1883e0f242ec82d68fdb110c10ccccd04311fa626087188fcb17746bd47e387fe0a5c34440ff81fe00723efc2230e8e06c23eacc1518321a2c60747b186820072078c43701e11d0e3d784250e8518e636286388f4b00fc59d47a1841e111c01e87608f3733e4222478f823e2c421aec3ff06ba0b1a358c34307fd187e358861e8f1717842ee86ca8eab176c1bc472587fe340c14b85f88e4717646aa47198446334c03481068e03333421e46fb88260d745b446d5803606c2369c06504b908ce05582328d5703ac2dd82188d4b336c3e48d588cff0d741ff46678b8e10e4379464d8d0e17e231dc35d059d18e636085f886cf16cc1b34637852e2e22316c5b90431184e20f82188c0f00fc59545f1831617962dc82168bb70fe416744f3882a111a0b4c1690df5015e02b84f28acb07cc7064539894634c2296c06f19e5147e02c8d80871f004433f41038c0e040a059c0b3071d13f60298754842b16e410a40838046020a27ac4091b8513a625c84e889af01045ad448580ae199a1b5c40b06d511ae0198b8c806300c4235446d88ba226a233c42b0f9d116632686cd0daa1b4c63f445783e61e2a106c411041904c630c813087ef011c27e436f8c761b2a1b5c5a91c250da62d48d6d1c250d9e223820f014a05921aac4171bc505a606a816885b30f2422242d78b72061410b427d8b6a083a132c4d109ae1682117c265044506b602887008263011446441178c261592081c355047901d60078d2e803f01a4086401980c21f8a000c0750002019c081862c8003007c4e981171486040c00c8001072a02cc51e813109de1f94500413183ee07e43f887f30039006608b80190d3a0fdc03283fd00c20bd40fa8a79140e127422b41178cbe2902081c00f006a000203ac9d3003f290c1b5878f14860dac418801f08b22a340d68a3500ea0b5c521801f08b201d41fe83f705ee28d41b58077003211b41ca8d910002044c0258103026201a411787590e2e045c010802313c908be5ab81ad893e29b208bc49f143a020c516410383ea04243d84075893e2a4200fc11700ea007c1b58019148611743528d6f05b206b4686810f06ce28ec22e86a503f207dc00e822f020607cc01380870e2a34645c385d70bea131c072829d061e28c2081c10314d506b622e801f0d4a06b4028804d140906b61fb845d003e1a941fe82f5146a07e40fb82d9003a08bc2f8807506d6290c6b7863700321a2413e410383e607e45298103035a0c3a16cc07506d6290c6b7845d003e1a9451a801907fa0fdc025806d05ea0b64161827c85b318dc6b0427d82461a540f981f914c62a2c012830f010e0a7438a80e51a322e3a081ca5314d600947128b8c80eb01d400c8a350206000408982d90096290c1b5860b00ee27d401080870e26042c13e806b14da2d5c6cc8a9084fb044c1fe83f7141a04c44188a9104fa0bec46042d986c20dac6b48117820628d41b58a4310621a545484103803e0dac0fb81f302060084011811713e638e44f28d91172627dc4f8836902fa0dbc16c436986d6045c0818021004627944f98d9113ee38e45c989f10a720b6636e89fc822f040c0128a310586290a081c467146a0dac00c811700a6)) (q (ReplayFast.packedGroup 6 0x193207fc45b01fd18e622d863886cf116c1b34a8f88b638ba1aac45b06a9069e22d81a682c3116c0b0416588b60592546c45b1be105a622d81688bf3116c2fc401d88b60072545c62700a209fc0128a8b04aa2a341db8088951b17fc5848714951701442ff827f004a1d4c3ac8d350e2e08f41e18088951334bc2f384c487d301441f4862a950f2fd45fd86db17ad08b608c822c919737a42728476874300ec23b425d91960e8412e4a859b56157a541c32b012d2a064be8671126919e601b8063027e06c4492817a8c17182c33c462b80a218aa53fc12b19211d1e700897a8287050c3a383eb088d28661dd8a188a7714442be853a925b0fe41f783708a3f028428f48f388b6031c49647d388b6033c3e9487d96ee2acc0dc8b5c8f731ee442783bd10951ee61e183c911e5055e0ab887c8f1f004c3dc42738f1e09cc55d8271177109ce1448273155d29f62008dd494f710142204a798b7e1bb253bc4330de129d65df8c1705be2cda539c0d5058d29c6205894494df0a2c1408ace927b0c6449e4a6d89de2cd24c7c411131d28c6555849f172d1c061e88d0a8caf1c0416b444d881a11322f5caf10cae2be22f1c4cb09922c6a22dc5eb0bc6116a3fcc41f1461195e24b8b0488b7195c22d87f89437107c2028cec81fb03f416d4a1985ae33343eb472d928a05543964315862a27622a0c5b10a81113e1e6844e839b054c0e6473b8b4e1abc678452393d21cec291434b9436286457142f186960bc2535cdd70dc911361e6844c8d131a243334a6988723822533c5b51c09286e50d84a5096231c252ec3c717b525c624c8aba91db0de40f08372847f23b411f460386523442150c6030541186e30d84a3097212bc64a48fb892a1284576445d8b96168222dc45d08b623ec5f2849d17d123ee24984a917e922161968cca899b1034228438d899a2faa1c4c38d0711055e0ab8153110921f647d887d02aa212a469c04d023212dc043477b821614743bd82548c03013c5a5457388220d9a060c4cb0181152630089708a8f2974600849d17e515162b7857311a514fe29f8b790a922ff229fc5470a8a2e0229ec53d1bc214fa234c13908d1299669c80d918892976259849b17e9261e2d585cc858b018c162405980b213bc6a64971805a2972434c05300460714044404380862e421bac53106e9028e051848290cb17f42588d62805300a443283b310d125a64b48987075a25c2531c13f03aa06c2530c021023e021a52ec4cf0be929662ab8d2485430a842934a578c3228ca52ac67110710826208820894a719ac14182791735291e67b8dd319d10b8e20e831308860f8c17144418766110251ec5c10856088a3f1c41319ca1f8a51bc063006e3612315c0250c5528d615b8c44847f2e7c5da826b156500ce019823e82ef005c0bb48e58ce22392519c5ab0afa334231dc41307f218ea518c31d13b105c619f83cf02e128be21a85c705b6088c0c780fe945b0eac21f474381da1d0a2a6c5b90a9914e60128538871f07cc1c7421b8846086a081c02f02050ff61fe80010cde0fc4166434f805e0d3a1f4c27907d10e7e0198ba486ff06041bf407180e20e7a4bbc40512ed28ae57584a915f528a62058202944f005400780e492ef25dc101434182be0d02512c53109bd288630c847c86eb14bc1ba42d7883e0b5a50fc0711a452876693855c94372b7c24b8ae0943331d424c8c788d631ac423b471f8c362bac38f8afa93a327442a046e9881a1ba23c7cab1179209e45d94755880a080a30dc61b193a1264654471f892e2bca30dc4a50962324a28ac61914710d0628a83408a2f145c30d46b39a7211d437f861906ed1ac6023875486d3102c18a83688c871ac4359412182421e3a117c6430e3e08ba4e8cd3906ed24b6069801c91c3185c682434186822cfa46ec41f088522be03588af1a41236e4708b9e917f199c21c849104451c962098724915f232c21986f2915b185423a4307860e0f1c1d988ac809305b4024467f880a100c4454057814209b402b4219883e08621b2c3650cfd1ef619f87bc909b21341d9884e913f227c45f88af04da0a0c4e848bf913e0a2c13b89d0915f2b2c13c8c22913f227c457826904fe2742457cc5504d62b8a44fcc35184e09d45664755882601040228754824304840918a9e904b0fe41f783788f1f1e3c558481f8e7a227a3d8cd230bd21462182c34102be0522181c30506050c5e68187b107fd0c36033813486070c5c186830311b90c5e49688e7062e2092190c3f30de50c161908304903b17a42ee86b284fb035c13e4307915e0ed445f430386060c1c40847f3878a0ec4407461b8c361fca182c305103a0c54406432186360c4419088da8dab005436a4305860a0c2c405430d861a0c0c40f421b8b72062c10d4a1786d633e44ec4a15859a010c6e74a11988a1d9443784e2941f0f4404e4a0d84720c646184a0b8ae2061439f82d6872f21bc122820885cb0e5c17248919122333a4c4c9891309281e06d816704110e661cc8a0693d7106c4f54a098c6635ea503c1450d531aa41a549ff8b6a059c4ff438383060e0a502c65f181d139e12284e6940708e45ce4a01962621bc5cf49ff81ba082a4fec2bf066927ee56d8add09422b623f4c5970fd127e64e18671129927de1dd879b09e91aae2ec86aa870b0cf420d84411c22) (q (ReplayFast.packedGroup 6 0x2ebc32f8c0d04da056c0258ac300a2298402b852f0cbe30345b2802f0e2a34d43cf823b053a2c946094255845601645d7865f181a09b40ad804b1586015c1878b21069e095460d434f80a2197c606826d16ca040c3a6871714c10c3e1158059175e197c606826d02b6012c561805101822f445b2830f1836040c3a2874d02161c5c129862b05a6043c60f844913fa0a7a187c05704ab1864297847a80972d94017805701822f4401d8b0b1b5e078c6d3809914fe1f7460d8b371702012c5908103014211a20adc0570cbe30340c68ac30076056a0c6c65f096e30320adc1e30132019c24e8bfc80b303045e880470c3a0924525824b0df61e54609865f181a307c34586eb182d015e32f8c0d180a06345f1815b0cbe30340608bd100b22ff40c68be3037a301402b8ac316ca008c5248a4d0bfe0a0c1878bbf00a213a41a787150e26060469a810b03ce08f412a834d06fa0f642248c1e861f197c60680c117a201645fe807305bb1f040e3c691182d06f63138623177e305c03987c0831b197c58d8c0c80b3301432f8c0d1626197c6068b65180a015c56180c117a201640adcbaf008e1ca416e40598752014c312847f038e12e40118a49149a17fc14180890e2a1c4c60f8d350a3a112411e8e3313660d3429f834f177e0e441eb4057980a0c3c5d7835100ae2ff40608bd10cbe303436f8be300b21e7439587990e4e307c22486d9183618645b2802f00762cf423d8b810a7e158c28d813900ba06f40c6899d1236056c136837e80b3197c6068625007603045e889b317022c9c0948059166d015e1878baf0cbe30340608bd10076019c04b848d021e04a40958b170c7a2cdc5908bbf00ae305a1a8c65f09663032187c65f181a3014589845305bb1b6460d40c18cbe0302116cb59182d06ee24f822c822b2cdc6ca8bfd0c1e1a8c60b849b03762c8408a851f1af229d20ddcc17072a1a34609404d809a0214389851d1b162d645df8cc1182d028e59b804d00ee01cc5fe853f1526128c27780a3010904b66bc8bbe820b00d45e88123158609ac082849f021e049c315812d16421c5460b8d3505de214411d8c12820b06ec606803517a2048c561826b05ba0094028860f1496204c3ed811f164201040528c4708f611e400e84d30a26168408287b517fa2c1c389874501122c446028d910a5e2d940818c1a85bb183c24f8d9717f906ee01a8bd103762c84052812709ae0a7e34b8c128377039c01a8a49149a06ec56184b7023e1a441f441bb806a2f44091c06102522412046cb0b00bf1b6c60d403580be2b0c01a8bfd00ce1a746998c0c80bf06ec5f784ab00be30340dd8bef0c12014413381230a522ab41878c17098e132414e808d1825017e0dd8bef006a2ff434c805f0d26304c169813d182d06ee0608035012b35a45fe405f80a2099c25881ad02160b7201ac03500be127c561405f806a017c2498bee80bf00d4060863104ce00ec1a9860f08f6131c28d805f021e126c6028b0b1b22306c5b2802f02061d143a4810b1a3a121459b812500c22c8414f80bf00160d440db809880bf03043078035007611ec28d82670936301404a8c91161636445c08be318362d94017813903760d4201ac05f006a2b0a02fc025018218c402f82670eb6048c60b862b0c661c543898d3502160a841298c1305a6358216ec0250bfe1c4c3a28087063e149a060c69d181900d613382dd166e01840608b21006a2d1c09287450f1a0e7c4828bee8183099c3ad8c170d3a303431982670182225c5f74529824618ac29486d496371b7c6024b138dbe2f8a588c1c703822d9454f8b809613003c2454aaf8026003c0d84039807204ea50cc40f1b7923260fb8a8d07f90dfe200837e8fbf100450c473b82b21cea3d9c1f511911b560288aae858b00dc162453b8afa1eca26ac5ab0a75016624e80588067182401940a989aa02a231bc6730c6d0e1649787de86ff0eac1c240e38daa038a127c24f06fd1ac645686b093d710044f54187876e061a45fc5c7117d116e63d845b05b52bc61a28191054929ce20b8a7295d7062c5c14ae98b7e1bc2570c5191b492b6e0ed83dc95b310142d482008d3f194434f4ad58b5a1e5a365c6cb19b52b4e2d587fd8b021e5a3fac7f509fe1ff2568c5ad0e052b3e2df89868e7f15c439f40b5816a07fa547cdd70dc5295611c8c2e94a714946b548fb8b5a372a335ca530cd62ee41358ba68e7f16e40c2873e8da30ce45e7421984321112367c6d118fa1b3c64746d18da21b5c65f471f94aa208a17dc2fb151e0bd230dc61b0e3e129c47d8ae892ef062c1d686bd084633822ecc5d9042d1bbe00a800f0ddd02de2d480b712ed2b362e08a90959710d43e74ac9886a2b1a109c18104251bbe2e0836301f2088222dc0f508b5119e20885af1a9e119c22346bf8d861afc2fc4467947a2a7c233442d8b7e1bd421686ee958f17043e7845b04451cfe20f85238e7e085a160c5a702b2148a158c2b105820ffa557c27116ad2ab601384ab00a2389a54fc0a5007a116a54eccd307d6083a470cc4511c2138a54dc3df17852a5e036848a95272cdc08c8ac28f6716f43d94a918b5a174231fc63f05da0e2412f40a98cca02a4262445b88b633522b9c45b0ae528be22d8a2e8e4b116c392423588b608d218bc45b062d069622d81a486c7116c1b1464d88b6) (ReplayFast.packedGroup 6 0x25d229cc3b7120114a62c78b428a4f0cfc1d3408d8cea19cc0464231846217aa290ce0f0c6d064e0ce81928a3f06742af806703cd064e0c9801c82f7005c007817a89fb16ec27e451b87921e6c4af451381d6086227ec40319cd13b6341880089d31aec4f54123890a048a26ec581130d135e1d98750890b105c503448393fe048a234c65107821b9222dc23f08b623a2233c2ab056a0ffa22dc611100d114e2f485ef0d110b0641f8503138d06c604d889e81c706c4071813f0f9903262d780c8801b0b04006444185821be21f4c2c10df90f6620b803c873f310437f87cc872b0ec4391439188922e7a1c6c65106b60f04387403d8b5e353c223803d06ff10c40e380a50f9d0b861ef83a284a31dbc66b841b06160944170437d8c3211d21b3c4330d821bca1b1c1f50b410d3e33385110b8e0d3c58642918d06109414842278b8a041411343558802110206ec0cb01ba00720d5c4390355087e53380d70b6a27fc0ae821e86a7171428885b303e6088454e8d9d02090d461fa80ae869f312c2b3430f8322066c0b0421f841e0fac0d0821f153a06541878114834303e407a801c80b30bf421885b3043e334c0d0859702c2016418842fd81f20bf2159c2b305b50c460608d7e861f165c02c42b381f20aca179c5ad1b1d0bb625f808c85bb0b6c62588be85831fdc27f87fe856703d40608a66808716f402142a180822b0214fc48909161774007847882e311e426a40c9882e3324064844701b605c2140c5af082e3324064844701b609be21c816884db1abc160426b86221e4a131c7a70a41095603d83bf03a1094e37382fe849f226c420423b86461112118c231194e126465942318962129464d422d87660edc1d6885e84232f545ed849717ad01660b087b7015d015e02b8058839705740b041c78b820474111414383e6050c2d041c1853202ba0dec3f31a0d06ee0928916835b1fd446441ab8fea116a0d3c7f5153d06963fa86ee831b1fd435f41718fea2b220b4c7f5158d05963fa846682c31fd43e9415b8fea23ca096c7f50ae5048e3fa8a2e823b1fd40d241158fea0d8a088c7f50c9903fe3fa80fe82171fd431c41078fea0d9a082c7f5034d03ce3fa816081831fd40b240a38fea2a3204fc7f502d102563fa8354811b1fd42fc401d8fea007202dc05b0c5d02260238728810f16bc70140738b56160a035c12905b5019620a827c80bf194462c8aff04d6313202cc5e31629015e2f1838c809b104c3de404b886e2ba2021c5110afa158201acd87143900961208234801b0154050800c800b00945f7865f181a12a4002402f8c4a13f2002c65f181a00945f7802f1586009c01a8d190356131c4328d350bfa194434e84cb0d221f445e88b21182e304c60f82bf0cc6001433d8c1b0c2e1abc11e8bae806b00bc561865f181a00945f78a4b0ea61e640608bd1006a0a2c13c82830c962f8c5df8baf162e2ff427e84ed182e012c0218015001e377c5c28c330711010e32f8c0d05a60bb40d68bbe806b1c5432f8c0d0c9200d45fe81c7004a2fbc0178ac3004e197c6068c4b11a62cda01ac7990e2a00945f7802f1586009c02984fd0a06021a017c65f181a15e40178bbf0cbe015c606402f805e2ebc01a8c130c1a03045e840358cbe1a5c606402f8cbe3034136891c804b010c606812d005e010c6068d91180a0094561803517a2048c08a4035809a00bc0218c0d1b2230140128ac3146e14fc2b18b81006a2ebc5c98be304de093a02bc979038d01360128ac31b2a010c6064025805e010c6068d91004a2ebc5c98c0517c613c436e8c1a804b010c6068095004a00bc0218c0d1b22301403b84a300ae09ec135827f17a22efc5f18d751a122cdc5c08a930382028c0264057805e010c6068d91180a128c029847f004a01645df8057170214fc0e080890e2a1c4c69a851d1366120c3148c1700be13bc59b405f9aea0bcc5e888510542304a02bc059177e08c40178043181a364460284a300a6015c263802500ee011409f8d0900de2f8c00e81cb0a72027c38a87130e3a34d4390805f166e2a4c27781bb009a03cc2eb8bd10612149a02fc2311aea2a7c5e88b2109ba2e8a02cc025005e010c6068d91180a04743188b8103762cdc034810480af00bc0218c0d008a0842025c2890f822f42021c02f09e2306c02186d91809010e01780450a6237a414f40398c3a010a017c65f181a03045e88057005e2f8c025828b050209dc5618baf177e00ec58580390c3a2eb4124824b00ca0ad454181710da5012e0178be30cbe303402f804b17fa00bc5f180570cbe30345b28b0b0a5e2b0c5d684a510d20acc5d7404b805e2f8c02b865f181a012c5d78bad0a5e017a025c057005e2f8c32f8c0d00960234561404b805e2f8c32f8c0d162e2efc0c68a8a805f03045e8865f181a00bc31281bd17f900be02b80c117a2197c6068b651496012c5df8059158600bc0118baf008e18745c28b2f04c6181c1248bfd00d601bc59082ab094a2cdc5c0863f022206e4116402f80ae012c5df80c117a20164561865f181a0b7432f8c0d05062d94017806b00e62cdc0dd8bfc80b300ec0f1813a8097197c6068b65045601645d7826d02b6012c561805104aa00440078041164208ec60d81030e8a1d34085871704a618ac61282d3021e041c59b423b84aa0104590822b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x266c4b681810d7a1dfc384878504d50656276889a825b03ac276819719020b6c4d6899b030206540968421067a0eb435e8387139a1dbc3e182f8852320a4148810901d6371c640882f06260604325429181d604240b28832821313b442040eb8522042445d88290b7210040758cce85230a4419a850311a10cd6148810908020c4c2f7862d0e7a1e044f742918212202431387850e9e1e0466b8313066a05bc411829110750cd61a6835f107a15b4234881a82131d9408480e10e3a1dd4199898e821313b43b2834d135a2314419895501d203841818335133e15bc3bd858102122d323bdc53f0d6e2d3a3bac4ed041a37e446c8965139a266c074817e8ecb1d943ba871d09da37e427d89c28eeb13e44d1476589da269c6fc89c88ec713b44cd83e711b11c762768df910811c3e1f5822281d703ac38742fb883e0bea2f7c41f0e390ff61498329081e180c1fe85ee8e1f1c3c414420b90de0914105475b832220d23a8c0f90fde018c09a472187ae07b2370c115003d1556373855486d716c41b546cf88021b82313c4010c4d195e0688720819b033432b44e78d9e304a1fbc86f161e04da1e0c3f710b61d9443784e6872308e41e0839105511d364c08239124d1d26281897e8e8311a4443473f8e6627a445047378d820792394c23918a11c9e1e082390ca230e46b88c8687cf1abc1d683e68e3b107445d46e1883628b2334c8bd047222d2329c2390ca6197c5d346178c9e197c600418b8756062a2fccde70f010db60c0866885f31abc1d686e085e3199c62482f081f70cf41d682f8818f1b045138d2b01c90076063871d01f6056c6e8801c84cb19bc000826485f7106c46142d18a4a09920c5c18b0bb109fe13f861715cd09fe13f8943187509fe13f8a6f189d0b361b682d084b710dc08084130656036412d83fd0115096e2098293065603640638721059a17e417d801c81ef096c29340c7853203dc26080c7015d0bee07d82fa8e4734b46cd4699893e32a2144c28505122f6a349c06f19e91a3e46f86990d1e1a4c65a4699997a1a6465b45c78b8e2752390c32b0526104c7164427881a109a38ec1350266023c0ad4679812219e2387c0ed01d220ea28ac1370266018404c45098266372409b45018e3e275a276c5010a1226d2184c30909d908ce2f489e680930ddc024852f0a2902ae16d85c7087208cc0558cc70ccd1bf601b81368df731242b188ee8caf0a540fd4407883e195a1f3c9770eea1b82153c4070b520a9c1f3873686b3107c1ac46f994121a8a377c19113e11bae34b8bda8dd3272427f89ba85db138c6a3846f05d91b6636a8a2a8cbb0fb432e46c18026003c0da42758d8209d413b828b15ad09d662c827515fd1b5625384b3096a2bb2366c0691a82007a360cc8315ca09e462b46bf808a11e235cc011001e1f9a302c0110c091ac609f8532873b3484369812e84bb09741ce42e38f5e03b43a0873d0ec61e0434182e28d13277c0f245b38b66056a1b5c15b06d50fe632883c107f119ee5b88b6b0d9a2dba1adc3cb17bd0566357815913d2343c1ad43f998b635c4614439588360e5217cc73b0f560be21b3cc4906cd0dae27184e508e2130400e421b87921cfa0bfc54d02fe086a17dc3f906860bea1acc40506d50be6204835884a3094417c4679811e0072164c5c708720b22339c6bd0a9a15b43d68da08cd31dbc3bf46638f1219361de8e068427039c10981e68c4f0ef43a8415f82be05b400e426d8a1e15b413645c587b602722dbc7830f521cea2c5c5630ccd0ee62db858a86171714313407f90e201fc42b42f98f02107418583af0879083e17c848882c71054279816302c2083a1b5c9e9077235b2153c0bb054e0daa325c6bd13d5192608586f28c7f0cfc1bc430d9a5e0dec18642f9952e18f458b82f886231ee41e086b885fb219c1d9886a818303044394107835e2baa060c4f910e9010e0c086c70085016617e805901ea041c18880c107da033c0b0811d1bb50f96155892c817302e400642a98632280a088c671063a100c50b83e50551028e05181108c730c6411c8c2c8a4703dc07d801c86bb1ee41df86b884130cb4149820901aa0d721e6c4f911490ede1e686388147028c2fc418383060edc29142a986d602ec1544209882203545398a15041118c633888b6839b0f0c0e64251875e094202ec05d0c61071e21881c684770f1c11d41bb80c206ea31cc3290dd10d76685829308520ca41fe840f06b9176620f85d88c67074c33c46318c621dea0abc1b702ad18be20e841f117118ae20288a28c5304e40064627820a088a1a7c41b083a254a0d4c1a90d8e0d3a227c4591971109e213844e8c4700ec23e461794de2c122c6c58f0b1a157a304c5c31181181e14a80ae8bd70b342fc867681d703a4075426991b609a413b88e284d32e9c1348bb8839300ec510408d811a17aa0d9c1b315462acc0e48ab88bff177442a40eb81d625822fcc2cd0c2e0b1a2f7c347011917ae2098cee8baf11d430c86b0831b1b9c0c64561820a32020c6c637031915562b0855d033a155206fc47101be138a258c5d70962125c4b844b197ea12c455b45d797ca2fa42528ab48b6707dc4ed4579807601140f34573808a05f2167cbad1bd20b3a045c2930115158e33480ad098908b611685628acf1f24378456390c60f0c4b3453f90ba) (ReplayFast.packedGroup 6 0x172c30d80450bae1c8206fcc81031e0b6c21c81f501be1bec33340df83ea331c3538da480b30964205899f00b209641d5841d06260b6c07385c1087224bc640840b0342037c2d78dd302c633dc4b487930f02335c0e5818f02ce05843e641cb90da0c2442c41a180b209646e3887080b309640db81a11c16037c02c85831a2d037e4da825903420eac20e831305b6039c34188a1080a037c221878119ae200449f41a19322096452382590756107416d80e709ae1e0466b81a11142374c0e589b4834309641d582db01ce06844da841d0f02335c0e5c309127d068607380df080a09641d58c8103022644128891c81bf037c08ec9b509f226c206fc2591b8e1704218822310e21f3c07a811d080a0eac20e831308861e0c3c387350e1a25144db80df0cde26d448e86830d3d059e0d285c10b5e072c0b381a11539108626685c4881728f4216840b0ab21c2a205c6f51b760b2403943e788aa2dec21643ad9c16160c56843ab875636ec4ac43ab9b7613fc4b0438d883e1fb2172c1f715e20b94377436d8c62233a0dcca1313a606e451141c597ba2af40e28b6282cb05940cc434f977a09e455f402588260ffc18b802501a20d3a1a8c69b0d2a1a74661434f87da24521a5c517060903de21786c901ed0cf627689f882a313b40a8433589da1432191c4ed13850c7e27689cc863713b44b942f989da21e2178c4ed12990aee27688fc84db13b4488426b89da272212cc4ed137502d620580b4849f0f7c3dc815716b901ce2df85d300e617420dec99f037a26ac2b78617133d08361a88192837b13b44cf89ad0b7a37cc0de89a2840f1b0c34341838aee060a0e1c5c10f9e15940b441bd89ee269a088c4051ada257a081cb5d02062f8429781b70366070c01d848e81f72acc25b8bda81e716bc27940ab89da04444e7811101e60a7405585bf1152260c46b841f01f61932088c111033313b4374419789da22aa088c0f3053a0444055cdc71b763204055818f08320b6c21c81f507fe1aa4178411181e606f40cc8ad302220a7413689b7032e249a088c26d022226fa0ccc0f3037a2b4c43d841f0c9a229c3c2874f033106f62df889515a606f42d685cd117a0c7420f85b913b226044bd87810f06169c327873d0e6a28a430980b101ce04bc0f188ff0cbe29720dec11112f9065e508865281e703cc096c9c709fe26e207dc7830e6a27a426e89ca81e713b4374812d032e06946e38dbb037a320416d8181031e03d40d0809101f6160407940fb840e189c4b180fb12a5081e3c087830ede1ea46f2873b133106f61a783bd080222644498c810d7a0cf426b81811c220e1a0cbc12d037a16fc26e820704da25241958197124d081e10388bb11aa16dc313420784da258c17189c4837b04b443d85bf09ba107c45381990f961e2453e888683331abc2b68740825b13b44c288951306101409688bd1b8e36ec64082db12de0d3c4a7897f0302039c35e83b309ae0c4c3418710825b24d40cc812d129d066619588ff032f1944191865f179104b6171897e81e703cc3904095812a0b040cc812d1c11062e0c5844f08b2321c36b8cc483171ab42fb845919761b74644416f8db21b5425b84ab1939048e49386af11fd03a614885af012a380c160409589da0254671824e812b02543a4882c815b16bc3cb4095812a37e4074409581d216bc3fe809502de10041de818b015a266441e88d50d7a09aa056c0ad02460c9c0cb88c30906141c4ca419785f2375c3674123815a20bc40482f90836048c3e586631045062e20085b9032e062c4cc41978b720ef41f3882f064e144c4cb416f815a262c41989a907ce231424189a309f6269a04ac0e90b7e16bc1068207032e03a42a180ad077a025435b816f063616bc19c820b179e06f45ce424b91aa1abc2b6838d116906f6357874c82df252419386af0da102562df842f0b5e07cc20b8293012a3324070816f090a022c1a38015002e096428c85a108be13146058d51037a177c15b82bb00c201b4403847d113e0d2c48e420781d216fc2d78207041b16042e6420781d2065c103893b063e16bc35b853f0672082c52a8912840f16bc20b80e102de111c4d1853f1352052c2d2856d19e21ea43e284691225065e0748197104616bc19c820b0552206a0cbc0e90b7e02b421785af0a8607cc20b8293012a3324070816f090a022c2238347002a005c12c8519040e131422f85df181635440de880704960aec030889f103503a627680e9130903ae276898481d30cd407580ad01d208342418196841b13b42088397041a24ac4a6867d13f2262435b8728866b03ac05680e90246065e276820d0ec62732075c0e9015a0f44380820d09da24ac4a689890d6e1c9a074c4ed015a03a409189ad10821d7c4a6819719021aec18d899b030227aa074c10909da23644d6841f08020ef435589c8815b03ac14880ad19c6253a056c2911bf20a442a180ad066a0a4467180eb12ea22f42dc80e906da0384448436d99c6141c4be43358522338c075882c852313b4127416b94b6088c096c3eb0f4103ae075816b02ca371c096829112a6255435e8401075609ae20d8327087e1e041b68c8082d713b44b2812d81d604b42a180ad9902063c21c82db0b5e17040f988150e3205ac05685a10d4e114c28c412d852203ac09684ed080210ec1a681971902)) (q (ReplayFast.packedGroup 6 0x93c1ee40fb8046374c5688c81031a03642e08221159a197c023802906560cbc08e8c490dce080444f80fa831b14c435840fb831a0d7435a80fb0cf50636209837106ee14bc51c40fb86ba221c0a980fb11e9047664084390b5a03642e08ad1044204bc07c8acd0cbe011c0148dd300460cac19786670c6e0634117810b113e298c1c284d1038a176c1ae80df81be04740a9888309fe21fa08ec8f909fe23d206fcb6b0d162db2023c5c103ea0adc15582b50c3a011c3b485d50e06088409780f501bd00a601180c101b216b408e82b905560ad46d488fb1682139441380470ed2167c0148221025e037e07c8439062d00a601180c10b5a047415c80d909ca167c155832f02ea00a2026c92508f500a6197832b004603042d6811d01be197c1978023057203045a080d906561da415584e50b3e01341ce82130dd600a427f82fc84272eec603827717b9047632f832f0046030406c821306c22d04157811d02eb0f7402683de823b0cbc01180c10b5a036410984e10656374c0a284c11682087406f82bd055e0d8408e8301046a08c401b824102ea005c6c942418656013412f4231818216b427080df0b2e166c118824112d6097e1ce826884831ad4119836704be09a2118c0c10a820ddc3dd884710ee08c44214235825e17b444f421d8046030410985ad01b213842cb8145023a320421c806b100e016452c84b08427008c06080d9042617045688221025e0cbc1958c81043a03d432f8059048208d4127c1c708e20eb211ac9e5046908860948da70441090627f88528427197c08e802301820364195832f042616fc06f823506ce10cc120812f113e1f841ef833f009a1c9414a86c5003e0e9a120c32f0046047410980c115aa0cac06f82350252001c585857d0a6202f413487d907be2094026423587ba09a2118c35910c1084e01180c10b5a0364195832f073a084c0fe8a9109ca166415782bd0712037c13f803b0275084e1958023018203641ce82010c6e047456a85c9041b10cc32442018f7e25e4097411d804603042d680d906560cbc2f085dd0fca19d46d488fb16820bb430e8473023906f61f58888823b160c304825f0ac20f7402780df90a6211442482e3109d027e30a85310dd60712042c179049d014e32f8b7717b6193c3be404f8cbe09a2024cb77147e23a2018c9bf15b2229a011c32f046a0124327832f0656008c06f8049013e0904018804f1176014c34188d080a7197c02987e508ea05ba029ccb70a8a02143048ca5060e175c1eb8c84809f0124282804f0656027c120802301be00c40298048810b12b42578b0080a7014c27f895a80a70b8c4de404f804606f2024c0df0046090404f832b023a00c606c88fb028a04bc3028de8804f107c3aa82010162052c109812e80470cbc3dd80230c9e008c01384ff124500be55d84ab17d1009e0cc832f1ba615fc05584130046009c2e4865f0482027c018802f00920adc6a98645103a190419088ec809300bc54b812e806306640118301065e009c0248dd30afe02ac2e4865f0482027c19585d701b204bc01887bf115d00c65d68413113e18146f48ac10c7623b2011c65f0482027c195810f04c624743288abb0ad206dc11d83c70f0a2f6c3a781e103b61b943718b6116fa008c0278601010a2fd438a82d51a3219ac0188bad17d100ce06c8acd025e1814106402f805e12ac2498af4805f2bb424f8c94804f06642df8a91065615fc6e98241013e06dc087826b0cbe0a5c01387e508e9009e14e8231149e303c5288bff17e22b1402986250bfa009c04287150e26346469a851d1ac617d401784870b4a12f41dc873f00662ec415b82b91646133c60a42978cbe29dc37689e10f1619dc3ea426b88da354c53c414d829a2812131c32f0f7509462d585b104c509065698250846b197c12041fd8b2207f2106c5ad1522209c2cb8dea83f7164452f41a78a52380a0a2c5ad0d0a37ca04fc32f0f760cbc12881450f2e07640ef81e31c06197c09581290b7e137416d809f01220cac18080ab08260f9416781a703f207ec026820d09d60b241088057060e18bc31584430f021cf44ae87af13260ebc48f420d8c1a045c1bb41a78122023c33c82350695051632f812b025209440d385bf09ba027c048832f0b1e16442d685cb08ee181c33c820d09d60a5c0e98b3d028a09ac20983710c1a151c164c057136106f619781bc852f0c14135c0ab037908362c7855503262a142c88529041a1bca0d3c5d303b2077c2bf81a70b7e17442c78591015e19e40a483f3068a0d2466c836f0de1094632f825084c709ac27c832284a30cbc120c6f7029a303a062c295018a02bc26185ea83970ee413141a78b7e0fd414982970ace33620d2cce300ca03020d0c6f51aad063e20a8d4f01e60b6c0d38c8082c703d416d416186f634bc24480cd001e089a06fc0df0331056e020813681bf0164205816307560c4c024c04905b603d4640818f0cf229a416e8dbb0b820b240d080df02c2172c32f833102b506862e084dc82b727ec0ad8c63097231920adc4a3094a319a024c2db01ea32040c786791b761b845348439034a17040fa8ad1043e056c26e888103aa02ac09b804909c62eb42ed833080930b9c1988413048201241ff416388161eea0b0cc81031e0b6c07a86791b761b8453482dd1b8e1704164865f01be) (q (ReplayFast.packedGroup 6 0xcb401f840f05e20aa401f840f110a03ac024832d1ae20914587827307360e4c0f282f9077e21f201fc885009210a4196844b07260e2c01f805504e609346af8b0e80ab1844601403f8852114407584650c6a359c01f839105e10126442832d085a03ac3828049032e34542088209072e19f419e863905e10126216805507a20be44428429065a01ac178840f009101ae38280eb07520a7418c823902b20a9c18f832307820aa202bc64f1bf901261498049035a022c1a38389068a028c17b4055865a221404e8d0b00aa1bd438282f104720c641fc4055865a027437a888501d5014e4728920809310bc6ec404782e213540228a32806715f429d83991b9900c658f811f111900be3288a6b047500a60148c8d0d2e3212014c68d0d22320a011c01f093a2bea00fc00b0966126c57a400b896e12d434c40038332197c01785bf065e0cac0118029003e000c340800b00660f2c01840338016011c017812b065e008c014801f00061eec1e28032808f00bc09585bf0656007c00186810c6e2d0404f8675041a1b4a019c9b100ae0abc14381750d222f6a018c04707be0f7419f860908660d9c27586f30166151c362817508ce160c39282af0c3d002e017812b00160cbc19580230052007c001891d0062012401983c900ae0abc2ff848d016605d41084049805e04ac19780230052007c5a08361055e05d41e4804797b612a45ea4031921a1a0c473402f80061a0400f85bf006200bc48e403180460cac197803100aa0e74097843311ee1bca017c64f005d00ce48f890b11d60b8c45940318cd623a415c82ab07be0f740ba82430cda0832005c5c103ea0cbc1958023003e000c34082db087201ac640866700d208bc248865f09622474335845b05560d941ef40038b7e007c014802306560cbc0878003006224740298049181200cc0428611175611ac0238791157e002c3bc812914da0cd2042ca45100e0fd40ba835a8093008c195832f053a043c3f286a3148202f46cc8c07099201541008b19005a15243c88d1d017e028459981290cd6012447440318062014e5f686f917d100c6255849300161f9401886a3157500c63518dad17e9002e6048abf1b2a2fe2001c32b053a014c25480850006034448e40038952043c0958031163a000c005877081a329141958abf069e011c1458bab17be0adc15582b507120e72042c4a9123a191c254808506561f9405e8d991362178c26482b7157a0a0c5d440bd81b2080404f408586561f9400f812b12f2021448e89b1013f007c011832f16820d8415782b902ea09a202ac023065e04ac15682b7111e1fac0ba4053803e2fb400f832b013e014c55a80551239014e19587e5021e04ac094806b12f202145988bb700a62d0409e8be509de054204fc4b7093a2ad46d68be480ab28ec141828b04f22e845ea8055176d02162638d9900ad015615582b50712377a029c957135e03b446340478cbe0a0c60440338992132c60882bf163900c6094812b021e2c7459a8031005a132c0508b7f017e015438d8d1d05d21102018c10f025604a40318b1d166a00b426580a1017e1c6c68e851d0f221f1c6048d951a922ef45fc84931b15007e00f85bf1be6261c61e80330046374c0bc8413026214cc0a083730752011c1958177003604342e68593029600a4197830102ea0ab409780770f7611143c187850e6a1cbc4c680308067007c0198ad50b7e00ec4c38476809f163c59c4033865e011c00f802903660cac011804f159e2b541ee8c3d006603e409786051441013e1ef81b280930aac0ba403381b2034415b8a2101f1007e00f80470052008c1978033025604a401d8b0b027602142d589250a6201241ee83df01f20ae41558d3909ca167c0ba40498cbe14c401d809900ce2c2c02784131bde014c1e5804917b62f5c24e877c80a7014c02ec3c90a71013e32f803b0132019c3b4835d017a013c5ed8bd7176a040c5bb849d00ba1d12042c033004600ec09d8099161600a46e9832b065e2eb400381770fca183c2c1860907ba0ddc13480848067007c02380291ba6008c195832f00662eb408e80d90b5a04bc32f860508f62b046f487e51b5204340bb85830c120f7443e8377046a1ee2019c01f0052008c19785ab0a6214bc29280331a72027c1ee80f907bd027e4e8835d10f900ce2928531124a16ac00f80470052008c195832f01b211bc09780730cbe06e42e485a10a422a5c26085ed00660f7443e83c907960c1c484890f030a193c51840338866042c29382e0803f011c0148dd300460cac1978da7031a00cc32f85cb003e24940d7878f01f614bc69c847901f20f7c1ae809e803f047406c812f0c0a007c6f48da881f70364366812e8067369c0238023065603ec019811d88ee310435c40fb924a01ca07cc4130c7d037e1bc833f07b9011e06f80fb008e17040fa8023065e058c1ee83df038e10c4209833f008a20841bc84c50c3208343f185351039037e16d832f0046374c0148129023a03e40b180fb008e17040fa832b190206340de85ab0a5e149432f89d10b420d7426285630bce199413081c5113e037a0decc8108ea17040fa85e10bbe1184262845d0d4904762e0898703661ac464040fb808e170401180d915a2088409780f501f619d42378473037a0c2c2c140fb81b217045688221025e03d4011832f01f6) (ReplayFast.packedGroup 6 0x5245f241ed879e0cfc34483eb04b907960b78874811b023417c409f813e2a6a0ebcbd7029a2aca0e6c325064e244a0e3c00f08f5070e5f480ed180106f62758a97026906ce46784f911a106a60cc86f5035106b637a8198835306642df8199152202040b789bc834f11540cc41a1960605346584197944e04ba0c6cc4501de0b0c3b640cd819a00cc39641878c7a287a0c2c23f1b6a223a0c1c403080d05fe3568a33024505e62e9819882eb05e40cc81e303ba013c56a817482fb16fc0cc41798cbe05c40f184eb027505c60cc81d703c605ca09dc13b17ea30040988be882a305840898be6827704ec0a8817117c904ee5f9813b17cd05d601d817508ed05de0bb8141023e32820bbccad01da32620bac5ab0a7905ce2de804f150a042a00ec4af003905c6256801c80f301e400e416f89fe00720b3c50b0039058e255801c82c312a400e4159896a00720aac56b0039054e251801c82a3128400e414d893e00720a4c49d0039050624d801c827b126400e413b892e0072098c4950039047e249801c823b12dc00e411389660072088c655003901666968058821715fc0d3410782e6070a081c1b706b904060ae8166815710ec05540ff83aa0632003c60f000d03ee2e1820681f30eec1d888f081db129c00e40eb98ba1a5c62d40d18662000c19b40cd8aea0072062cabb02322cca03ec07d003902fe1a889f4816f07b40d980c0816b197c2a3801c802f004c00b8098816705bc00e408b803a197c0b740818a0a0072035c06b17961a74603406b8d2e1a6c5e4405d8c2a001a02cc7a31b360bd2021c481003900ae01583cb078e0ed4431402b80ba2132006c13900560032019c0810039002e005801c805f29943d280238962007200fc57b003b008c4cf808b003a016441b806b10e1007605f801d119a031412c80431142033420484f513d2054c1e185890b5226dc0ff89b1016200bc05a893f081e02cc4ac842906520a4c3018113058e08dc158833b06ae1d9c3b5801f0e62264405b83fd0b7a34b401940b3817e031402188a1019a27a44db83c302a6233412c8425141626e437a8db6805f02fc06280431142033427a85a9136227a44db83c302a6233412c8023016610940178a0b1371033600e897a811b0bcc060401d803a2334062808b0086228443889b7128a055453883e307c224fc0468991030616ec4da408d84b21bd41db8959089a0c043a189b4803b00740468426803b096400e86f5132223340458db7020e0b0200ec6f5003a3622062c0c5017e1ccc39e88cd136a096401187af0b7602cc6aa8215132206844dc40c584b228f437a842d018a15642e940c58dea022c03940bf811621c205bc2590116010c4508871137215c40e68181030a28f4466408b816e0f4c05b808d01161adc3a38c1c816f0534046c6f504b1010e12c8df9008501ae48e865f00ae026c03d8aba8087267c011c0230086016446682e3136900be2df806a804725640178837011a008c27e89b4805f02dc4d882590b7e37cc2b485ad017e023401188710ff2380c2c08781137226dc3d6854d1322197c48e8057078e00bc5ed83cf0e8d02fe12c80b7011a107c011840307921fc44d889b9136a0c7449285bb136e0e542ec8219022226440c080e711421b1c304827d01ae19741008132816f131c011829d0cfa19c432f8057180d023646682591b76010e41b85031369008e011808d016e2284466810f01d20c9c43883c90086111205bc0b7011a233205bc0231436010e3c0873d106226d2011c259004624fc6e988368047010c3c188a1080a023441b893f119a008c3eb83bd12f5010e4508405011a096439a8837127e2334011897b136a27a42dd89b7016e21c41ca83bb0fbe26442ec8043137102de5698258811b09646dd883703ea02fc450893f018a0234675897a811b22840628259086a36ec2e0899108360ecc53d87810ede023470482230582060435e838706761ecc4bd408d914203144c8841b076602dc53d87810ede096421a8dbb0b820344160820712f6040404680ff044e03344d8408d92f626c414987b306860232068c97b0f660cec0c38870818b10d412c8dbb0b8203146e38e091322088c1608355030217e2062c2591b760c9c06282c110e20c9c0a982d90f0a1cbc2b882551239031612c84350b82081c43889f70a3616a44db89b10afa14440d481610abe15744c8818109d102fe12c80c9127d00f601e83d5156502f619b80c9067102ce4ac899f009220da051c48b002a005c570409f813e0f141df831a813f09b41dd82ba81171bd46dc40859ba603a2035c57d1be500d62de804f0069015623c8a5708ed012e21b8df4804b05f40f340238826000c32b843704b60a4c0808523018a008c4a080030269008e0d68024803f108c0f88777051e0e0a005c01f0016008c57940498dea007201fc4e30a6223ea00ec32d013a10a422883ed009200742668a191b7600fc1fb85d30afe16040f1820f026a04dc0738c410096197c55084b108ca2464458890302fe246a00eca91003a174c2ca81db03c20522024c429065a108401fc055065a00fc02488851bf21bd46e085bf141e02745488393018201ac445888718de35c4506406b8cfa054c60a8bc117a62d9c0298267048a2ec202ac32d007e221437a8dc10b7e2a4433e8a81182900fe382888501d6)))) (q (q (ReplayFast.packedGroup 6 0x24e1ef803e8123350c295810680c7138c27084bf0c161fa401183390e4501860308063058a245c3e640618b82296c111806107d6024a047c4d90b65021e0018136803b00740b0811f195d00766518149192d006e2ee830c80070074001812c801b0f7c5004003801a06a43dd81990b5a006c1038003060206cc2d7867f0b5616b42d188dd0f061cd404383cd0535021e4a28086802b1afc29b85dd041a0054697400d833216f400685cc8117037c1ef40878406252405d89be80e32ad40b08aba80cb2a9c0a48aa4807f00fc0b1816115c500b60168ab2807f2b7c08e8c74801b06a400680d0805b058c5ea402782c62fa200bc16317290036013801b079600340d48209033215f400d80270066044432f803f001a06a40018abb025623840b78b19174e24e44d2889d05460332006c1990cbe009c088801b00660b4c2be8569036e000c180810f078a00b401f844515761e14094812b002e238439c816f0e5e2ccc58c8ba716c2073c114800c807f006c0db81a900ca299c086817b1b2500b600d8027078a066432f811100660b4c2be85690602043c2228abb0f0e1e14094812b074205bc3ae872f16662c645f4828d03a2073c01682290c51009e0b78922803b009c103801c804f009c00d8003060207fc1e4867f080d009e180801b007e009c0ff83c90305009e01f8027003606a4001830100e224c41e4881f05ad01c6180801b007e0f0c03881a9000624ea038c401080d00fe1038003116e009c10388bd0332000c10380710cde0db406b8a67007e052c1254071833207fc0138003040e006c1e485af036e06a41ef88b5041619a43288c370cb230d2013c207004e01940d94027833203cc0a5801b043607fa00dc207003600760b788d08037066400e81e50352006c01389ff14ce035c04381df025e148c068402782de066400e81e50b02006c2d68e030352000c180810f01a20b4c3dd867f114a23743c18735138e009c3aa85a71389009e46e87810e7a107c1c685e50312251c3fd80b8804b2b540cc401d83322b5400dc0c1004e0074038865f01220664001808b025602cc02080e50036023c0cf89250049023e04580910006197c09580b300820394053800b144e049c107842f0b0a1e8c17f408b835203440cc81fb012206a4001808f025e05d420c808a811f197c048800302520bbc059800b011e028c2bc847d0c1202d2051c091033e028a047c199124a0a7a045c42f025e0704172867880e3030400e802700e2066404580ac80e30304013801d00e206642c0808f0cbe008c1cf80ad833215fc051408f8332023c2d7857f0f4602b40f084471b8a1972056c1990afe1e8c6e283a2811f06642bf80c700e306642bf8581009f0e8432f80ac803b009c0cc80c100060cfc1e7801d011e013c2c0857f03b2077c1d081ed00e202ae32f81f0809f023c09581290332000c02781fb015619e40af875a81570f3c19f80af03820fd41f789df03a624ca00ec0c1004e0f3c0cc81a501f607ac05b8cdf0302067c09e87a30296000c0058d8d0156007209ec3cf033207ac0cd80b702be05b40c881a90ba6034421785230532094c6a240fb8182009c1e781990b0215fc359833f0352197c068802300e310bc3d180710549031e001813c8117075418787cc806b058c57f40278116030401a8027033215fc2c080c703521eec1d48003060219fc20f80fb087a1e0439e841f02a617c449489c106d2252a0a9c907126e0da44ca40fb9152221c4538899022219ca063c1990afe15a40ff820700060bec46b88b5116e230c35e8210811700d40458198804f00d40cc8027011706940d483d6804f031c01a80c10006009c33e81990b7a06a4027892502ea034432f808b02a603ec37f851f1a5d009e0cc8e030b460ea41038003060207fc1b682010cfe11143c087830e7a1cd40b88026818f00d406380c082a7015c57f8cb502a632ba09ec48b152e065a063c1a9040e05d4063813108ee022a098cacf0331031e008800f0d82079c0af83d6816b17746918d9b032d007637f801c8157081c001830103fe0db4100867f083e110c3c087830e7a1cd42c38216803b007457b8afd02622bba00ec01d193e054c64b401d803a04f4655408782ba1f3201ac0c1006a021c0cc865f015616041d080ad89d607c2055c08f091602d2051c0ab03fd021e04380c1006a028c0cc865f040e16040568022814700d458480c1033200d4043858101461e8c32f81990006122c54b8489002a04bc2ee80e50492069444f823302463072051c0c1006a021c0cc8581000617242e5848b152e122400a812f0bd2179c07281f3014502b623b86ff0e6d021e0608035010e02460568198810f07ac10380b7027e06d40348003018e04ba01ac0c1006a06a406881990afe249404380910cbe084a048c1990afe07ec094812b012207040c98172806b06a406080d1033215fc1a08035025204ac33c81fb038100d60d480d1033215fc05b81eb033a057c14c81f9068205b429185bd0006174c01a843705fe0b34373845b0cfa014c273421383d602dc059813f0ae508460888315078e2a3a107c1a901a108362ef846f098908260b780811341081e0d480fd01a108064458671114507fe0d487ba821b0f7c32f8ae281ef03dc08641c398820e8409b415182a2070a0f8c1f117d2047c5fa41f182c2) (q (ReplayFast.packedGroup 6 0xc2928d6b0a29008605a800307f60fc400083750cde0082026c0b100ee07c2023c06308f500d60018060802b02d40318de90029007605a8003038604d432f80231896069a00ac01d0cbe005434b869b000602fc56e8163029a31846328d53000604d40e18c4b0099007602380350006197c00e8dad017d011e0018007017e00d46d680dc806b000c01a800700731a6c04740358006197c05f869b0d2e318408f8dad18c90086001865f07be0c4434d80ea802b00540a68abc802b2fdc32f801502c200d200ac01500ae02cc58b804700aa31641158051004209c403c805f04ea31b45d68089007228d40658b73165212246928a971aa637143108b9916aa027c6098381027202840634021962e316452180b9014629642368b9918260e0402d87530eae34d439580830a8602ec2a780b71aee35ac5d68b73165231346ae80210bf6177411e8d2f069a05ea041c0b908da304c58b8c5914b22e6402d87590e2e01ec54b853116aa2dcc08c80828173056465a40559ad2011e02b865f194500565218beb053e02ec00a80550022003c6978a890bba11d429a80468167015c5778d6915fd005600a86fe80f7122c03d8488814702c405a80c9091601ee2ee81c6804b02e4039401f9966047457c400b803e0094098800a806f09440538c40803f197c01b801f016500de059807b006e02f409280db014502f65a9816116a1028e03a80a280f7197c09d800300f606f405d80030cbe04ec31e80e1019a17fc347407b8cbe02f4073807a81c3039c0018135003f03cc00f4037800600dc0b08c5e803f007c0f240c380ae2a62039c179016a030c03940938622024a06ecc0702922fda06acaa902c22aaa03ac0810cbe035403a81f081ab03bc04040bd891a04ea03ac0631885002e6a58475074211dc2ee80750015027e62c8b5505be330a030c1ad013900ee05880d50076018407080bb013e020201dc0bd01ba02ec058809f007605d45eb40dd800e02ec058809f00762fd436f80bb0162027c01d8007195203340e486db195900ee01d874a818f0fa43a9825681471a7434d8cb4810b029c0fc8cfe80c3031c0538085018e02f403080ed016202cc0ee81d301ba368c05140e98162033a051c0b10cc1018603080bd018e029c08b406181ea05d405881e9018e029c05e8061010a03e405180e90dba05da07cc55b031503d607a80bd018e029c45640f58162031c0538085016503b60228d3c814703b40a080a281e705f404f40ef800603ba01bc03718cd03be2ff830c81db31dc08f8c7281d303a46498149193903a608f8161195100b6016819881cb06340cc40e382fe0662070c0ef0331037e179819880ab01540cc4047808e0662024c04903310376085819881b705140cc40d783fa066206ac1fb0331034e2e7819881a30f9c0cc407380e60662067c70b033103366f98198819728cc0cc40c98c8a0662063ce03033103166c78198801300240cc40c39b6e0662060c7cd033102f64928198817716f40cc40b98b92066205bc57d033102d62c08198816315fc0cc40af8b820662056c5d1033102a62e58198814f16b40cc40a381da31c204fc199013e37cc00180a317e613740e1811f17cd028e0cc809f1be6066400184dd038605040768be4813f36540cc8df3000613740e181508097012c0cc408f97961a5c5e4404d833216f4001813701a604d4011804d09b6134c2ee85df017e053c047409585a237a2048c19914b223ea040c167010220e2042c5ff1acd01ee001813480ef000c0de4063800600ec0ad40618c2a188a02cc0570189014e0b3816f105500f62878155039500de076811318c100b637a8dbe801b0664006803701d200342da802d088e115c6a780cb04dd00b6006803700c217042da83eb07de08944978223005a03744f981a30286134c03b80590cbe008a016c415001a1c1c1f585c1044604fc048822507de00dc03080e10b6a05940318e0b07aa00ac01640378006035c13e82b3043e299c09b83eb071e00dc0b4400d801a066404285c10b5e025408087cd088e033c06181150e1d00360cc818f01820594006810f039a00f402983d500ee040c5e1407782ca02f2029c0c1001a00f4087806102ca07341ec807a807b0654006c0ad01820594006803d0006027c06a886f019e03f40018165014e0dfc03b83d5015e2f0a01ec00d015a059401e80db016d00f608485af015a0dfc01e89e301461d84071822506a61dcc223403d85020422006c0ad02ca00f40298109001a204405480b101920c4c40640b186061d8456540a982ca014c056803d0212003440880db063a202a006c0b102ca09ec14280a901b60032054c28504f60dfc1ea828913da2e7a029c03d00ee02b40b280d5019e21bc0cc85af06fe0f5405a80cf06fe03f40c280c30b5e170406a80c107d6081418583850152014c0e240b58356111a01ec0ad018200f40cc80a781aa21bc06780fd02ca16bc1bf80a707aa2acc057c18501f208b201ec0c102ca042403080af082e0f6401e87f3045902be08480610cfa1c7c55e40ad816a02bc66480ad0182059433e871f07be040c5ee40b78672140205ac0af199202b403080c102ca073403dc3390cfa2ac45e5807b00a502be14880ad8332000c3e685af0b822a7407a8d4f07d61bf40b440a78376089452d8633088d028e2d785c102d5) (ReplayFast.packedGroup 5 0x2df2007c0010b050026004817d0866003c2ab8491030e1bca007c0211b4e003602b8bf5029a2aea004c0211b4e003c2ab8019001e15442ab80b10176009c01780211b4e000400684771582021408280110026002467e8058801300bc0108da700022eb4004803101fe0dda008c0a9018a2b6a006c0a9001e155c0588027005e00846d38001175a00444a881f50aa600cc0068adb0b8e112409082cb017e208c296893d103500360228bad00560034018403389a222b2018c6b706be00da006c6b7001a00cc44780e302ae00c4425403380ca01f403f402b83ea01145d686b306ee24b42398041002700ac0eb400f804e00bc0108da700022eb42318033002612ec2cf80d7001e2f64278837d1582186406084d10b061b0405181db0d6e24b42ed803d02420ce4020c42b081a190a01ec6ad0582010437389dd113e205c40c8805101e010c0f785a70d7a2a5401e40418d42199a007c0010b06009c0108da700022eb40ed81d506ee003c23b8de908f602442ee805500a1003e0008021175a07540ed83770066004c6d3800f0d82010426880a300a2227c6fb89dd01e20bac05f4051824600da020c4750f16162c16d40338042000405380a908ee11d436085e10bba1b2a009c027004200040198013155e232a019cac10d8207d405781468027076c0008021175a07541bb8033004e369c00985e10c2a1184272847702fa0d8c3604013824611ec009800f0d8207d405785a10f6200de02b81a08067369c0008bad0be6227c0378cf50bd21774230847b0b4202bc3604027805e008400080370082310415084d308f61784230803300a2009a02ac693113d0146000847b1b4e2eb40fa83fb07e2046c0d788ed00de076c44f8123018500ce000847b175a02c42a983fb07e2091c08d837900de0f6c0d880e3018500be0108da70002021c020847b0bc211846208003026a01a408d802782fa35aa010ca5903e1005e06a811d002d007e02b8027157500060b3801f000202d40b788170066200a00fc0010cbe02d404d80571575006600f8019029a2c1200cc149003d0006012805100060064099800114a6018405540018006006409980b500a2036403983f10b3e0004072866f09be28942978021035a022a00cc06100a2000c05a805507e207dc2cf8001003219bc04384df144a0dac06c802f0a5e0084034808b0372023202ac05100c202d432f806b00aa018c0f8406b804a0494529802280c3000c02fc0b70379016e00181350266019c32d40518cbe01d4001806a80430094028802080ab000c28a405188e200940018525016a38fc0248d6b010a142404387510131008601080b508e2))) (q (ReplayFast.packedGroup 3 0x6400a800304ca004600180108033002c00380bb004a006200ac00b0006017c001801b008d004601c80dc801f0dec03680f6800b0014007400d8132025c003c00b000b197c00280b50162003403d801e800b076405884eb015602c427580150042078c0ef80b5000e2c2c02e801109d6001c00e82c1175a0ddc01380050dce014c01440278a962a1a00ac0f30cbe00540264021804e05e405a8021009d009e058803b01a611fc2c64021814e05f4056401d804e007401081ad005a02742078332804f00841e880e901a10076067803502ea037c00e402181be012404040198b06002a009c03f037e01c2008cb790292) (q (ReplayFast.packedGroup 2 0x5bc41d40018cbe00040018007026a008c62581a70009001e00580091902001c007805b00ce0e94625800d00961812007c00103e10016000800b0012005c00381e5002600140118003026e04d4052809307ba382c00740018022002c00180010385004632f801900160054031801b0b3a0254008401b8cbe) (ReplayFast.packedGroup 0 0x1670002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19862 : (runProg 6 (evenMask 217) (s19862,get4 s19862 0) p19862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h62 h64 h80 h84 h100 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s19862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4735 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),(R (R Z6110 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49)⟩,⟨⟨Z161,(R Z5079 u84 84),Z161,Z161⟩,⟨Z1004,Z6498,Z1004,Z1004⟩,⟨Z1770,Z7716,Z1770,Z1770⟩,Z2787⟩,⟨⟨Z343,(R Z5352 u84 84),Z343,Z343⟩,⟨Z1201,Z6870,Z1201,Z1201⟩,(R u56 (R u40 Z2038 40) 56),Z3321⟩,⟨⟨Z512,(R (R Z5636 u62 62) u126 126),Z512,Z512⟩,⟨Z1380,(R (R Z7305 u16 16) u80 80),Z1380,Z1380⟩,Z2281,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4804,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),Z6218,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z7489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2575⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z6729,Z1108,Z1108⟩,⟨Z1826,Z7751,Z1826,Z1826⟩,(R u113 Z2921 113)⟩,⟨⟨(R u40 Z369 40),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1218,(R (R Z6944 u16 16) u80 80),Z1218,Z1218⟩,Z2157,Z3382⟩,⟨⟨Z550,(R Z5717 u103 103),Z550,Z550⟩,⟨Z1409,(R (R Z7401 u16 16) u80 80),Z1409,Z1409⟩,(R (R u109 Z2328 109) u125 125),Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4896 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z6326 u16 16) u80 80),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z7525,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2615 113)⟩,⟨⟨Z273,(R Z5248 u100 100),Z273,Z273⟩,⟨Z1139,(R (R Z6790 u16 16) u80 80),Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z7830,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z440 65),(R Z5473 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z7086,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2187,Z3464⟩,⟨⟨Z574,(R (R Z5805 u62 62) u126 126),Z574,Z574⟩,⟨(R u60 Z1428 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2412 109),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4989 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z985 u84 84),Z6378,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7646,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,⟨⟨Z293,(R Z5318 u84 84),Z293,Z293⟩,⟨Z1169,Z6830,Z1169,Z1169⟩,(R Z1972 u104 104),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z489,(R (R (R Z5564 u62 62) u103 103) u126 126),Z489,Z489⟩,⟨Z1342,(R (R Z7196 u16 16) u80 80),Z1342,Z1342⟩,Z2238,Z3536⟩,⟨⟨Z607,Z6014,Z607,Z607⟩,⟨(R u29 Z1468 29),(R (R Z7441 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4782 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z718 u80 80),Z6126,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7475 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2532 49)⟩,⟨⟨Z165,Z5093,Z165,Z165⟩,⟨Z1008,Z6546,Z1008,Z1008⟩,⟨(R (R Z1812 u100 100) u103 103),Z7721,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z350 u103 103),(R (R Z5363 u84 84) u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 Z1205 56),Z6887,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u56 (R u40 Z2047 40) 56),Z3328⟩,⟨⟨Z525,Z5658,Z525,Z525⟩,⟨Z1388,Z7309,Z1388,Z1388⟩,(R u45 Z2300 45),Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4824 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z7501,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z5181 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,Z6769,Z1119,Z1119⟩,⟨(R u40 Z1830 40),Z7776,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z385,(R (R (R Z5406 u62 62) u84 84) u126 126),Z385,Z385⟩,⟨Z1229,Z7022,Z1229,Z1229⟩,Z2170,Z3417⟩,⟨⟨Z557,(R (R Z5736 u62 62) u126 126),Z557,Z557⟩,⟨Z1413,(R (R Z7406 u16 16) u80 80),Z1413,Z1413⟩,(R u45 Z2338 45),Z3708⟩⟩,⟨⟨⟨Z87,(R Z4938 u84 84),Z87,Z87⟩,⟨(R Z932 u84 84),(R (R Z6341 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1650,Z7537,Z1650,Z1650⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z281,(R (R Z5269 u100 100) u103 103),Z281,Z281⟩,⟨Z1143,Z6794,Z1143,Z1143⟩,(R u40 Z1936 40),Z3045⟩,⟨⟨Z455,(R (R Z5492 u62 62) u126 126),Z455,Z455⟩,⟨(R u93 Z1299 93),Z7092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2199,Z3491⟩,⟨⟨Z581,(R (R (R Z5830 u62 62) u103 103) u126 126),Z581,Z581⟩,⟨(R u60 Z1432 60),(R (R Z7428 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2467,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5002 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,Z6406,Z991,Z991⟩,⟨Z1735,Z7668,Z1735,Z1735⟩,(R u113 Z2719 113)⟩,⟨⟨Z308,(R (R Z5330 u84 84) u100 100),Z308,Z308⟩,⟨Z1179,Z6839,Z1179,Z1179⟩,(R Z1976 u104 104),(R u127 Z3245 127)⟩,⟨⟨Z497,(R Z5588 u100 100),Z497,Z497⟩,⟨Z1348,Z7206,Z1348,Z1348⟩,Z2242,Z3566⟩,⟨⟨(R Z614 u80 80),(R (R Z6042 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2512 113),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4788 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z6154,Z724,Z724⟩,⟨(R u93 Z1529 93),(R (R Z7479 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2552 113)⟩,⟨⟨Z178,Z5110,Z178,Z178⟩,⟨(R u29 Z1044 29),Z6586,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z7730,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 (R u40 Z2846 40) 56)⟩,⟨⟨Z354,(R Z5368 u84 84),Z354,Z354⟩,⟨Z1209,(R (R Z6934 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2110 109),Z3341⟩,⟨⟨Z541,(R (R (R Z5670 u62 62) u100 100) u126 126),Z541,Z541⟩,⟨Z1394,Z7317,Z1394,Z1394⟩,(R u109 Z2315 109),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4851 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z6294 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),(R Z7511 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2591 49)⟩,⟨⟨Z247,(R (R Z5198 u84 84) u100 100),Z247,Z247⟩,⟨Z1128,(R (R Z6781 u16 16) u80 80),Z1128,Z1128⟩,⟨Z1834,Z7784,Z1834,Z1834⟩,Z2992⟩,⟨⟨(R Z402 u104 104),Z5432,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z7072 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2177,Z3437⟩,⟨⟨Z562,(R (R (R Z5759 u62 62) u100 100) u126 126),Z562,Z562⟩,⟨Z1419,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u109 Z2360 109),Z3733⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4942 u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,(R (R (R Z6347 u16 16) u64 64) u80 80),Z941,Z941⟩,⟨(R Z1656 u80 80),Z7558,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z285,(R (R (R Z5290 u62 62) u103 103) u126 126),Z285,Z285⟩,⟨Z1147,Z6806,Z1147,Z1147⟩,Z1956,(R u60 Z3056 60)⟩,⟨⟨Z470,(R Z5522 u100 100),Z470,Z470⟩,⟨Z1321,Z7130,Z1321,Z1321⟩,Z2219,Z3498⟩,⟨⟨(R Z591 u16 16),Z5954,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R (R Z7432 u16 16) u80 80),Z1445,Z1445⟩,(R (R Z2485 u80 80) u104 104),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z6426,Z995,Z995⟩,⟨Z1756,Z7688,Z1756,Z1756⟩,(R u56 Z2750 56)⟩,⟨⟨Z322,(R Z5340 u84 84),Z322,Z322⟩,⟨Z1190,(R Z6847 u64 64),Z1190,Z1190⟩,(R u40 Z1986 40),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z501,(R Z5598 u100 100),Z501,Z501⟩,⟨Z1354,Z7246,Z1354,Z1354⟩,(R u60 Z2252 60),Z3574⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6058,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2516 113),(R (R Z4558 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4792 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z6186,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2556 113)⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5136 u62 62) u126 126),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1082 93),Z6662,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z7738,Z1822,Z1822⟩,(R u56 Z2853 56)⟩,⟨⟨(R u40 Z360 40),(R (R Z5375 u84 84) u100 100),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u56 Z1214 56),(R (R Z6940 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2133,Z3359⟩,⟨⟨Z545,(R (R Z5691 u62 62) u126 126),Z545,Z545⟩,⟨Z1402,Z7383,Z1402,Z1402⟩,(R u109 Z2321 109),Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4874 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R (R Z6307 u16 16) u80 80),Z894,Z894⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7519,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2605 113)⟩,⟨⟨Z264,Z5226,Z264,Z264⟩,⟨Z1134,(R (R Z6786 u16 16) u80 80),Z1134,Z1134⟩,⟨Z1838,Z7820,Z1838,Z1838⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u1 Z408 1),(R Z5456 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1253 u84 84) u120 120),Z7082,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,Z2182,Z3455⟩,⟨⟨Z567,(R (R (R Z5777 u62 62) u100 100) u126 126),Z567,Z567⟩,⟨Z1424,(R (R Z7417 u16 16) u80 80),Z1424,Z1424⟩,(R u45 Z2395 45),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4956 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,Z6362,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7618,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z289,(R (R Z5305 u62 62) u126 126),Z289,Z289⟩,⟨Z1158,Z6820,Z1158,Z1158⟩,Z1968,(R u60 Z3066 60)⟩,⟨⟨Z478,(R (R (R Z5549 u62 62) u100 100) u126 126),Z478,Z478⟩,⟨Z1330,(R (R Z7188 u16 16) u80 80),Z1330,Z1330⟩,Z2225,Z3505⟩,⟨⟨Z600,Z5982,Z600,Z600⟩,⟨(R Z1462 u124 124),(R (R Z7437 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2494 49),(R Z4258 u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z5049 u62 62) u126 126),Z157,Z157⟩,⟨Z999,Z6458,Z999,Z999⟩,⟨(R Z1761 u100 100),Z7699,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z331,(R (R Z5344 u84 84) u103 103),Z331,Z331⟩,⟨Z1197,(R Z6855 u64 64),Z1197,Z1197⟩,(R u56 (R u40 Z2033 40) 56),Z3317⟩,⟨⟨Z508,(R (R Z5609 u100 100) u103 103),Z508,Z508⟩,⟨Z1358,(R (R Z7298 u16 16) u80 80),Z1358,Z1358⟩,(R u60 Z2261 60),Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6078,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2521 113),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4743 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z695 u16 16),Z6114,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7471 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49)⟩,⟨⟨Z162,(R (R Z5080 u84 84) u103 103),Z162,Z162⟩,⟨Z1005,Z6510,Z1005,Z1005⟩,⟨Z1787,Z7718,Z1787,Z1787⟩,(R u56 Z2797 56)⟩,⟨⟨Z347,(R (R Z5353 u84 84) u100 100),Z347,Z347⟩,⟨Z1202,Z6871,Z1202,Z1202⟩,(R u56 (R u40 Z2040 40) 56),Z3322⟩,⟨⟨Z518,(R (R Z5641 u62 62) u126 126),Z518,Z518⟩,⟨Z1381,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1381,Z1381⟩,(R (R Z2292 u100 100) u124 124),Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4811 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z773 u80 80),(R (R Z6234 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z7490,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z5163 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R Z6749 u16 16) u80 80),Z1112,Z1112⟩,⟨Z1827,Z7754,Z1827,Z1827⟩,(R u113 Z2927 113)⟩,⟨⟨(R u40 Z372 40),(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u56 Z1219 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2159,Z3384⟩,⟨⟨Z551,(R (R Z5723 u62 62) u126 126),Z551,Z551⟩,⟨Z1410,(R (R Z7402 u16 16) u80 80),Z1410,Z1410⟩,Z2329,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4919 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,(R (R Z6330 u16 16) u80 80),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z7532,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2616 113)⟩,⟨⟨Z275,(R (R Z5256 u62 62) u126 126),Z275,Z275⟩,⟨Z1140,(R (R Z6791 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z7833,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z441 65),Z5474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z7088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2189,Z3465⟩,⟨⟨Z575,(R (R Z5809 u62 62) u126 126),Z575,Z575⟩,⟨(R u60 Z1429 60),(R (R Z7423 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u127 (R u109 Z2420 109) 127),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4991,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u84 84),Z6386,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z7653,Z1712,Z1712⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,(R (R Z5319 u84 84) u103 103),Z296,Z296⟩,⟨Z1172,Z6833,Z1172,Z1172⟩,(R Z1973 u104 104),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z491,(R (R Z5570 u62 62) u126 126),Z491,Z491⟩,⟨Z1343,(R (R Z7197 u16 16) u80 80),Z1343,Z1343⟩,Z2239,Z3540⟩,⟨⟨Z611,Z6030,Z611,Z611⟩,⟨(R u29 Z1470 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2509 113),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4784 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z719 u80 80),Z6130,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7476 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2549 113)⟩,⟨⟨Z166,(R (R Z5100 u62 62) u126 126),Z166,Z166⟩,⟨Z1009,Z6554,Z1009,Z1009⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7722 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z351 u103 103),(R Z5364 u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1206,(R (R Z6902 u16 16) u80 80),Z1206,Z1206⟩,(R u56 (R u40 Z2049 40) 56),Z3333⟩,⟨⟨Z531,(R (R Z5661 u62 62) u126 126),Z531,Z531⟩,⟨Z1390,Z7310,Z1390,Z1390⟩,(R u45 Z2312 45),Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4830 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6250,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z7506,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z5185 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,Z6773,Z1122,Z1122⟩,⟨(R u40 Z1831 40),Z7777,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2942 u125 125)⟩,⟨⟨Z391,(R (R (R Z5410 u62 62) u84 84) u126 126),Z391,Z391⟩,⟨Z1230,Z7039,Z1230,Z1230⟩,Z2171,Z3427⟩,⟨⟨Z559,(R (R Z5741 u62 62) u126 126),Z559,Z559⟩,⟨Z1414,(R (R Z7407 u16 16) u80 80),Z1414,Z1414⟩,(R u109 Z2356 109),Z3715⟩⟩,⟨⟨⟨Z88,(R Z4939 u84 84),Z88,Z88⟩,⟨(R Z933 u84 84),(R (R Z6342 u16 16) u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1653 u80 80),Z7546,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u60 Z2637 60)⟩,⟨⟨Z282,(R Z5271 u100 100),Z282,Z282⟩,⟨Z1144,Z6795,Z1144,Z1144⟩,(R u40 Z1937 40),(R Z3049 u124 124)⟩,⟨⟨Z459,(R (R Z5497 u62 62) u126 126),Z459,Z459⟩,⟨Z1304,Z7093,Z1304,Z1304⟩,Z2209,Z3493⟩,⟨⟨Z585,(R (R Z5841 u62 62) u126 126),Z585,Z585⟩,⟨(R u60 Z1433 60),(R (R Z7429 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2473,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5004 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z6410,Z992,Z992⟩,⟨Z1736,Z7669,Z1736,Z1736⟩,(R u113 Z2720 113)⟩,⟨⟨Z309,(R Z5331 u84 84),Z309,Z309⟩,⟨Z1180,Z6841,Z1180,Z1180⟩,(R u40 Z1981 40),(R u127 Z3246 127)⟩,⟨⟨Z498,(R Z5590 u103 103),Z498,Z498⟩,⟨Z1349,Z7242,Z1349,Z1349⟩,Z2244,Z3569⟩,⟨⟨(R Z616 u80 80),Z6046,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2513 113),(R Z4553 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4789 u84 84) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),(R (R Z6174 u16 16) u80 80),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z188 u84 84),(R (R Z5113 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z6590,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1819 40),Z7734,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u56 Z2847 56)⟩,⟨⟨Z356,(R (R (R Z5371 u62 62) u84 84) u126 126),Z356,Z356⟩,⟨(R u56 Z1210 56),(R (R Z6935 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u109 Z2116 109),Z3351⟩,⟨⟨Z542,(R Z5672 u103 103),Z542,Z542⟩,⟨Z1395,Z7318,Z1395,Z1395⟩,(R u109 Z2317 109),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4857 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7513,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2602 113)⟩,⟨⟨Z255,(R Z5199 u84 84),Z255,Z255⟩,⟨Z1131,(R (R Z6782 u16 16) u80 80),Z1131,Z1131⟩,⟨(R u40 Z1835 40),(R Z7786 u64 64),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5434,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z7076 u16 16) u80 80),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,Z2178,Z3451⟩,⟨⟨Z563,(R (R Z5762 u100 100) u103 103),Z563,Z563⟩,⟨(R u60 Z1420 60),(R (R Z7411 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2362 109),Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4944 u84 84) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,Z6350,Z959,Z959⟩,⟨(R Z1657 u80 80),Z7572,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 Z2647 56)⟩,⟨⟨Z286,Z5292,Z286,Z286⟩,⟨Z1148,Z6807,Z1148,Z1148⟩,Z1957,(R u60 Z3060 60)⟩,⟨⟨Z471,(R (R Z5530 u62 62) u126 126),Z471,Z471⟩,⟨Z1323,Z7152,Z1323,Z1323⟩,Z2222,Z3500⟩,⟨⟨Z593,(R (R Z5970 u16 16) u80 80),Z593,Z593⟩,⟨Z1451,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1451,Z1451⟩,(R (R Z2486 u80 80) u104 104),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5027 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z6434,Z996,Z996⟩,⟨Z1757,Z7690,Z1757,Z1757⟩,Z2770⟩,⟨⟨Z323,(R Z5341 u84 84),Z323,Z323⟩,⟨Z1193,Z6849,Z1193,Z1193⟩,(R u40 Z1987 40),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z503,Z5603,Z503,Z503⟩,⟨Z1355,Z7278,Z1355,Z1355⟩,(R u60 Z2256 60),Z3575⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6062,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2517 113),(R (R Z4560 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,Z6190,Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113)⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z5138 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1091,Z6666,Z1091,Z1091⟩,⟨(R u40 Z1823 40),(R Z7740 u64 64),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u56 (R u40 Z2856 40) 56)⟩,⟨⟨(R u40 Z363 40),(R (R Z5376 u84 84) u100 100),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1215,(R (R Z6941 u16 16) u80 80),Z1215,Z1215⟩,Z2136,Z3372⟩,⟨⟨Z546,(R (R Z5700 u62 62) u126 126),Z546,Z546⟩,⟨Z1406,(R (R Z7398 u16 16) u80 80),Z1406,Z1406⟩,(R u109 Z2322 109),Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4881 u62 62) u103 103) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z906,(R (R Z6310 u16 16) u80 80),Z906,Z906⟩,⟨Z1606,(R Z7521 u64 64),Z1606,Z1606⟩,(R u113 Z2612 113)⟩,⟨⟨Z267,(R (R Z5233 u62 62) u126 126),Z267,Z267⟩,⟨Z1135,(R (R Z6787 u16 16) u80 80),Z1135,Z1135⟩,⟨Z1871,Z7821,Z1871,Z1871⟩,Z2999⟩,⟨⟨(R u1 Z414 1),(R (R Z5462 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,Z7083,Z1254,Z1254⟩,Z2183,Z3458⟩,⟨⟨Z568,(R (R (R Z5781 u62 62) u100 100) u126 126),Z568,Z568⟩,⟨Z1425,(R (R Z7418 u16 16) u80 80),Z1425,Z1425⟩,(R u45 Z2397 45),Z3828⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4957,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z6365,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7637,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,⟨⟨Z290,(R Z5313 u84 84),Z290,Z290⟩,⟨Z1160,Z6822,Z1160,Z1160⟩,Z1969,(R u60 Z3067 60)⟩,⟨⟨Z483,(R Z5551 u103 103),Z483,Z483⟩,⟨Z1333,(R (R Z7190 u16 16) u80 80),Z1333,Z1333⟩,Z2235,Z3506⟩,⟨⟨Z601,Z5986,Z601,Z601⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7438 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2498 49),(R (R Z4274 u84 84) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5071 u62 62) u126 126),Z158,Z158⟩,⟨Z1001,Z6470,Z1001,Z1001⟩,⟨(R Z1762 u100 100),Z7712,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2783 u120 120)⟩,⟨⟨Z332,(R Z5345 u84 84),Z332,Z332⟩,⟨Z1198,Z6863,Z1198,Z1198⟩,(R u40 Z2034 40),Z3318⟩,⟨⟨Z509,(R (R (R Z5615 u62 62) u100 100) u126 126),Z509,Z509⟩,⟨Z1359,(R (R Z7300 u16 16) u80 80),Z1359,Z1359⟩,(R u60 Z2262 60),Z3594⟩,⟨⟨Z688,Z6086,Z688,Z688⟩,⟨(R u93 Z1494 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2522,(R (R (R Z4641 u62 62) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4752 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z714,Z6118,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2530 49)⟩,⟨⟨Z163,(R Z5081 u84 84),Z163,Z163⟩,⟨Z1006,Z6518,Z1006,Z1006⟩,⟨Z1788,Z7719,Z1788,Z1788⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z348 u103 103),(R Z5357 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1203,(R Z6873 u64 64),Z1203,Z1203⟩,(R u56 (R u40 Z2042 40) 56),Z3326⟩,⟨⟨Z519,(R (R Z5645 u62 62) u126 126),Z519,Z519⟩,⟨Z1382,Z7307,Z1382,Z1382⟩,(R (R Z2293 u100 100) u124 124),Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4815,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z6238,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),Z7492,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5170 u62 62) u103 103) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,Z6755,Z1114,Z1114⟩,⟨Z1828,Z7755,Z1828,Z1828⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,(R Z5398 u84 84),Z380,Z380⟩,⟨(R u56 Z1220 56),Z6947,(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2164,Z3385⟩,⟨⟨Z555,(R Z5725 u103 103),Z555,Z555⟩,⟨Z1411,(R (R Z7404 u16 16) u80 80),Z1411,Z1411⟩,(R u45 Z2334 45),Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4921 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z930 u84 84),(R (R Z6334 u16 16) u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z7533,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,(R (R Z5266 u62 62) u126 126),Z276,Z276⟩,⟨Z1141,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1141,Z1141⟩,⟨(R Z1920 u103 103),Z7840,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z446 65),Z5475,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),Z7089,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2197,Z3488⟩,⟨⟨Z579,(R (R (R Z5821 u62 62) u103 103) u126 126),Z579,Z579⟩,⟨Z1430,(R (R Z7424 u16 16) u80 80),Z1430,Z1430⟩,(R u109 Z2421 109),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4992 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,Z6394,Z988,Z988⟩,⟨Z1733,Z7654,Z1733,Z1733⟩,(R u113 Z2713 113)⟩,⟨⟨Z298,(R (R (R Z5325 u62 62) u84 84) u126 126),Z298,Z298⟩,⟨Z1175,Z6834,Z1175,Z1175⟩,(R Z1974 u104 104),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z492,(R (R Z5579 u62 62) u126 126),Z492,Z492⟩,⟨Z1344,(R (R Z7200 u16 16) u80 80),Z1344,Z1344⟩,Z2240,Z3542⟩,⟨⟨(R Z612 u80 80),Z6034,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z7444 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2510 113),(R Z4382 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4785 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z6134,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2550 113)⟩,⟨⟨Z167,Z5104,Z167,Z167⟩,⟨Z1015,Z6574,Z1015,Z1015⟩,⟨(R (R Z1814 u100 100) u103 103),Z7723,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u56 (R u40 Z2843 40) 56)⟩,⟨⟨(R Z352 u103 103),(R (R Z5365 u84 84) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1207,Z6918,Z1207,Z1207⟩,(R u40 Z2052 40),Z3335⟩,⟨⟨Z536,(R (R Z5664 u100 100) u103 103),Z536,Z536⟩,⟨Z1391,Z7311,Z1391,Z1391⟩,(R u109 Z2313 109),Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4836 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7507,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u65 Z233 65),(R Z5196 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,(R (R Z6779 u16 16) u80 80),Z1124,Z1124⟩,⟨Z1832,Z7779,Z1832,Z1832⟩,Z2946⟩,⟨⟨(R Z400 u80 80),Z5420,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,Z7054,Z1235,Z1235⟩,Z2174,Z3433⟩,⟨⟨Z560,(R (R Z5745 u62 62) u126 126),Z560,Z560⟩,⟨(R u60 Z1417 60),(R (R Z7408 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2357 109),Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4940 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z6343 u16 16) u80 80),Z934,Z934⟩,⟨Z1654,Z7552,Z1654,Z1654⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z283,(R (R (R Z5275 u62 62) u100 100) u126 126),Z283,Z283⟩,⟨Z1145,Z6800,Z1145,Z1145⟩,(R u40 Z1940 40),(R u60 Z3054 60)⟩,⟨⟨Z460,(R (R Z5501 u62 62) u126 126),Z460,Z460⟩,⟨Z1307,Z7111,Z1307,Z1307⟩,Z2212,Z3495⟩,⟨⟨(R Z588 u16 16),(R (R Z5845 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1440,(R (R Z7430 u16 16) u80 80),Z1440,Z1440⟩,(R (R Z2483 u80 80) u104 104),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5013 u100 100) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z6414,Z993,Z993⟩,⟨Z1737,Z7673,Z1737,Z1737⟩,(R Z2731 u125 125)⟩,⟨⟨Z320,(R (R Z5332 u84 84) u103 103),Z320,Z320⟩,⟨Z1181,Z6842,Z1181,Z1181⟩,(R u40 Z1983 40),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z499,Z5593,Z499,Z499⟩,⟨Z1352,Z7244,Z1352,Z1352⟩,(R u60 Z2245 60),Z3570⟩,⟨⟨(R Z617 u80 80),Z6050,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2514 113),(R Z4556 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4790 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z6178,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z189 u100 100),(R (R Z5125 u62 62) u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1076 93),Z6595,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,Z7735,Z1820,Z1820⟩,(R u56 (R u40 Z2850 40) 56)⟩,⟨⟨(R u40 Z357 40),(R (R Z5373 u84 84) u100 100),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1212,(R (R Z6936 u16 16) u80 80),Z1212,Z1212⟩,(R u109 Z2122 109),Z3352⟩,⟨⟨Z543,(R (R Z5678 u62 62) u126 126),Z543,Z543⟩,⟨Z1396,Z7356,Z1396,Z1396⟩,(R u109 Z2318 109),Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4860 u100 100) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z6302 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z7516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2603 113)⟩,⟨⟨Z261,(R (R (R Z5206 u62 62) u84 84) u126 126),Z261,Z261⟩,⟨Z1132,(R (R Z6783 u16 16) u80 80),Z1132,Z1132⟩,⟨(R u40 Z1836 40),Z7818,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z5441 u62 62) u126 126),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1251 u120 120),(R (R Z7078 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2179,Z3452⟩,⟨⟨Z564,(R (R (R (R Z5766 u62 62) u100 100) u103 103) u126 126),Z564,Z564⟩,⟨(R u60 Z1422 60),(R (R Z7412 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2364 109),Z3756⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4945 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z960,Z6354,Z960,Z960⟩,⟨(R Z1658 u80 80),Z7582,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u60 Z2648 60)⟩,⟨⟨Z287,(R (R Z5296 u62 62) u126 126),Z287,Z287⟩,⟨Z1154,Z6812,Z1154,Z1154⟩,Z1960,(R u60 Z3061 60)⟩,⟨⟨Z472,(R (R Z5540 u62 62) u126 126),Z472,Z472⟩,⟨Z1327,Z7158,Z1327,Z1327⟩,Z2223,Z3501⟩,⟨⟨Z595,Z5974,Z595,Z595⟩,⟨(R Z1460 u84 84),(R (R Z7434 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R (R Z2487 u80 80) u104 104),(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5034 u62 62) u103 103) u126 126),Z139,Z139⟩,⟨Z997,Z6442,Z997,Z997⟩,⟨(R Z1759 u100 100),Z7691,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2779⟩,⟨⟨Z328,(R (R Z5342 u84 84) u100 100),Z328,Z328⟩,⟨Z1195,Z6850,Z1195,Z1195⟩,Z1996,(R u127 Z3300 127)⟩,⟨⟨Z506,(R (R Z5606 u62 62) u126 126),Z506,Z506⟩,⟨Z1356,(R (R Z7293 u16 16) u80 80),Z1356,Z1356⟩,Z2257,Z3579⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6066,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2518 113),(R (R (R Z4582 u62 62) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z767,Z6198,Z767,Z767⟩,⟨(R u29 Z1555 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113)⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z5140 u103 103),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1095,Z6690,Z1095,Z1095⟩,⟨(R u40 Z1824 40),Z7748,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u56 (R u40 Z2859 40) 56)⟩,⟨⟨Z365,(R (R (R (R Z5380 u62 62) u84 84) u100 100) u126 126),Z365,Z365⟩,⟨(R u56 Z1216 56),(R (R Z6942 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2151,Z3373⟩,⟨⟨Z547,(R Z5711 u100 100),Z547,Z547⟩,⟨Z1407,(R (R Z7399 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2324 109),Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4887 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R (R Z6314 u16 16) u80 80),Z907,Z907⟩,⟨(R Z1627 u16 16),Z7522,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2613 113)⟩,⟨⟨Z269,(R (R Z5245 u62 62) u126 126),Z269,Z269⟩,⟨Z1136,(R (R Z6788 u16 16) u80 80),Z1136,Z1136⟩,⟨(R u45 Z1873 45),Z7823,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u1 Z415 1),(R Z5464 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1255 29),Z7084,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2184,Z3460⟩,⟨⟨Z569,(R (R (R Z5794 u62 62) u103 103) u126 126),Z569,Z569⟩,⟨(R u60 Z1426 60),(R (R Z7419 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2409 109),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4977 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u84 84),Z6366,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7638,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,⟨⟨Z291,(R Z5316 u84 84),Z291,Z291⟩,⟨Z1165,Z6823,Z1165,Z1165⟩,Z1970,(R u60 Z3068 60)⟩,⟨⟨Z486,(R (R Z5557 u62 62) u126 126),Z486,Z486⟩,⟨Z1335,(R (R Z7191 u16 16) u80 80),Z1335,Z1335⟩,Z2236,Z3512⟩,⟨⟨Z605,Z5990,Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z7439 u16 16) u80 80),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2506 113),(R (R Z4275 u84 84) u100 100)⟩⟩,⟨⟨⟨Z159,(R Z5075 u84 84),Z159,Z159⟩,⟨Z1002,Z6478,Z1002,Z1002⟩,⟨Z1763,Z7713,Z1763,Z1763⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z334,(R Z5347 u84 84),Z334,Z334⟩,⟨Z1199,Z6864,Z1199,Z1199⟩,(R u40 Z2035 40),Z3319⟩,⟨⟨Z510,(R (R Z5623 u62 62) u126 126),Z510,Z510⟩,⟨Z1360,(R (R Z7301 u16 16) u80 80),Z1360,Z1360⟩,Z2269,Z3595⟩,⟨⟨Z689,Z6090,Z689,Z689⟩,⟨(R u93 Z1496 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2525 49),(R (R (R Z4642 u62 62) u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4768 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z715,Z6122,Z715,Z715⟩,⟨(R u29 Z1505 29),(R (R Z7474 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49)⟩,⟨⟨Z164,(R (R (R Z5086 u62 62) u84 84) u126 126),Z164,Z164⟩,⟨Z1007,Z6534,Z1007,Z1007⟩,⟨Z1789,Z7720,Z1789,Z1789⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5361 u62 62) u84 84) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1204,(R (R Z6886 u16 16) u80 80),Z1204,Z1204⟩,(R u56 (R u40 Z2046 40) 56),Z3327⟩,⟨⟨Z522,(R Z5653 u100 100),Z522,Z522⟩,⟨Z1383,Z7308,Z1383,Z1383⟩,(R u45 Z2297 45),Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4818 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,Z6242,Z776,Z776⟩,⟨(R u93 Z1580 93),Z7495,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z5176 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1116,Z6758,Z1116,Z1116⟩,⟨(R u40 Z1829 40),(R Z7758 u64 64),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u113 Z2933 113)⟩,⟨⟨Z382,(R (R (R Z5401 u62 62) u84 84) u126 126),Z382,Z382⟩,⟨(R u56 Z1221 56),Z6950,(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2165,Z3413⟩,⟨⟨Z556,(R (R (R Z5730 u62 62) u103 103) u126 126),Z556,Z556⟩,⟨Z1412,(R (R Z7405 u16 16) u80 80),Z1412,Z1412⟩,(R u45 Z2336 45),Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4935 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z931 u84 84),(R (R Z6338 u16 16) u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z7535,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2628⟩,⟨⟨Z277,(R Z5268 u100 100),Z277,Z277⟩,⟨Z1142,Z6793,Z1142,Z1142⟩,Z1924,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),Z7091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2198,Z3489⟩,⟨⟨Z580,(R (R (R Z5826 u62 62) u103 103) u126 126),Z580,Z580⟩,⟨(R u60 Z1431 60),(R (R Z7427 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u127 (R u109 Z2424 109) 127),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4994 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z6402,Z990,Z990⟩,⟨Z1734,Z7667,Z1734,Z1734⟩,(R u113 Z2714 113)⟩,⟨⟨Z300,(R Z5329 u84 84),Z300,Z300⟩,⟨Z1177,(R Z6838 u64 64),Z1177,Z1177⟩,Z1975,(R u127 Z3242 127)⟩,⟨⟨Z496,Z5587,Z496,Z496⟩,⟨Z1347,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1347,Z1347⟩,Z2241,Z3563⟩,⟨⟨(R Z613 u80 80),Z6038,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z7446 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2511 113),(R Z4390 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4787 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z6146,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2551 113)⟩,⟨⟨Z172,(R Z5107 u103 103),Z172,Z172⟩,⟨Z1042,Z6578,Z1042,Z1042⟩,⟨(R Z1815 u100 100),Z7724,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u56 Z2844 56)⟩,⟨⟨Z353,(R Z5367 u84 84),Z353,Z353⟩,⟨(R u56 Z1208 56),(R (R Z6932 u16 16) u80 80),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u45 Z2084 45),Z3339⟩,⟨⟨Z539,(R Z5666 u100 100),Z539,Z539⟩,⟨Z1393,Z7314,Z1393,Z1393⟩,(R u109 Z2314 109),Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4847 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z7509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49)⟩,⟨⟨Z244,(R Z5197 u84 84),Z244,Z244⟩,⟨Z1125,(R (R Z6780 u16 16) u80 80),Z1125,Z1125⟩,⟨Z1833,Z7782,Z1833,Z1833⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5423 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1241,(R (R Z7068 u16 16) u80 80),Z1241,Z1241⟩,Z2176,Z3434⟩,⟨⟨Z561,(R (R Z5753 u100 100) u103 103),Z561,Z561⟩,⟨Z1418,(R (R Z7409 u16 16) u80 80),Z1418,Z1418⟩,(R u109 Z2359 109),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4941 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R (R (R Z6345 u16 16) u64 64) u80 80),Z936,Z936⟩,⟨(R Z1655 u80 80),(R Z7556 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z284,(R (R Z5283 u62 62) u126 126),Z284,Z284⟩,⟨Z1146,(R Z6805 u64 64),Z1146,Z1146⟩,Z1943,(R u60 Z3055 60)⟩,⟨⟨Z466,(R (R Z5519 u62 62) u126 126),Z466,Z466⟩,⟨Z1315,Z7115,Z1315,Z1315⟩,Z2217,Z3496⟩,⟨⟨(R Z590 u16 16),(R (R Z5855 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,(R (R Z7431 u16 16) u80 80),Z1442,Z1442⟩,(R Z2484 u80 80),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5015 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,Z6422,Z994,Z994⟩,⟨Z1755,(R Z7677 u64 64),Z1755,Z1755⟩,Z2734⟩,⟨⟨Z321,(R (R (R Z5338 u62 62) u84 84) u126 126),Z321,Z321⟩,⟨Z1184,Z6843,Z1184,Z1184⟩,(R u40 Z1984 40),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z500,(R (R Z5596 u62 62) u126 126),Z500,Z500⟩,⟨Z1353,Z7245,Z1353,Z1353⟩,(R u60 Z2250 60),Z3572⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6054,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2515 113),(R (R Z4557 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4791 u84 84) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z6182,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2555 113)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z5133,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1077 93),Z6658,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z7736,Z1821,Z1821⟩,(R u56 (R u40 Z2852 40) 56)⟩,⟨⟨Z359,(R (R (R Z5374 u84 84) u100 100) u103 103),Z359,Z359⟩,⟨Z1213,(R (R Z6937 u16 16) u80 80),Z1213,Z1213⟩,(R u109 Z2128 109),Z3357⟩,⟨⟨Z544,(R (R (R Z5685 u62 62) u103 103) u126 126),Z544,Z544⟩,⟨Z1401,Z7364,Z1401,Z1401⟩,(R u109 Z2319 109),Z3642⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4866 u62 62) u100 100) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z6306 u16 16) u80 80),Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7517,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2604 113)⟩,⟨⟨Z262,(R (R Z5220 u62 62) u126 126),Z262,Z262⟩,⟨Z1133,(R (R Z6784 u16 16) u80 80),Z1133,Z1133⟩,⟨(R u40 Z1837 40),Z7819,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z5452 u62 62) u126 126),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z7080 u16 16) u80 80),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2180,Z3454⟩,⟨⟨Z565,(R (R (R Z5772 u62 62) u100 100) u126 126),Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z7413 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2393 45),Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,Z6358,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7583,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨⟨Z288,(R (R Z5301 u62 62) u126 126),Z288,Z288⟩,⟨Z1155,Z6813,Z1155,Z1155⟩,Z1967,(R u60 Z3062 60)⟩,⟨⟨Z475,(R Z5542 u100 100),Z475,Z475⟩,⟨Z1328,(R (R Z7173 u16 16) u80 80),Z1328,Z1328⟩,Z2224,Z3503⟩,⟨⟨Z599,Z5978,Z599,Z599⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2490 49),(R Z4256 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5040 u62 62) u126 126),Z141,Z141⟩,⟨Z998,Z6450,Z998,Z998⟩,⟨(R Z1760 u100 100),Z7698,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z329,(R Z5343 u84 84),Z329,Z329⟩,⟨Z1196,Z6851,Z1196,Z1196⟩,(R u40 Z2031 40),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z507,(R Z5608 u100 100),Z507,Z507⟩,⟨Z1357,(R (R Z7296 u16 16) u80 80),Z1357,Z1357⟩,(R u60 Z2258 60),Z3589⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6074,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z7456 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2519 113),(R (R (R Z4583 u62 62) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4802,Z35,Z35⟩,⟨(R Z771 u80 80),Z6210,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2574⟩,⟨⟨Z194,(R Z5148 u100 100),Z194,Z194⟩,⟨Z1107,(R (R Z6716 u16 16) u80 80),Z1107,Z1107⟩,⟨(R u40 Z1825 40),Z7749,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u40 Z366 40),(R (R Z5382 u84 84) u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u56 Z1217 56),(R (R Z6943 u16 16) u80 80),(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2156,Z3375⟩,⟨⟨Z548,(R (R (R Z5715 u62 62) u100 100) u126 126),Z548,Z548⟩,⟨Z1408,(R (R Z7400 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2326 109),Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4892 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R (R Z6322 u16 16) u80 80),Z908,Z908⟩,⟨(R Z1628 u64 64),Z7524,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2614 113)⟩,⟨⟨Z270,Z5247,Z270,Z270⟩,⟨Z1137,(R (R Z6789 u16 16) u80 80),Z1137,Z1137⟩,⟨(R u109 Z1905 109),Z7824,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z7085,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2185,Z3463⟩,⟨⟨Z573,(R (R Z5800 u62 62) u126 126),Z573,Z573⟩,⟨Z1427,(R (R Z7421 u16 16) u80 80),Z1427,Z1427⟩,(R u127 (R u109 Z2411 109) 127),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4980,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u84 84),Z6367,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,⟨⟨Z292,(R (R Z5317 u84 84) u100 100),Z292,Z292⟩,⟨Z1167,Z6829,Z1167,Z1167⟩,(R Z1971 u104 104),(R u60 Z3072 60)⟩,⟨⟨Z488,(R Z5560 u103 103),Z488,Z488⟩,⟨Z1337,(R (R Z7195 u16 16) u80 80),Z1337,Z1337⟩,Z2237,Z3531⟩,⟨⟨Z606,Z6006,Z606,Z606⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z7440 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2507 113),(R Z4280 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z5078 u84 84) u100 100),Z160,Z160⟩,⟨Z1003,Z6494,Z1003,Z1003⟩,⟨Z1765,Z7715,Z1765,Z1765⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z340,(R (R (R Z5350 u62 62) u84 84) u126 126),Z340,Z340⟩,⟨Z1200,Z6869,Z1200,Z1200⟩,(R u56 (R u40 Z2036 40) 56),Z3320⟩,⟨⟨Z511,(R (R (R Z5630 u62 62) u103 103) u126 126),Z511,Z511⟩,⟨Z1368,(R (R Z7303 u16 16) u80 80),Z1368,Z1368⟩,Z2275,Z3613⟩,⟨⟨(R Z692 u16 16),Z6102,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2526 49),(R (R (R Z4643 u62 62) u103 103) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19862 ok19862)
