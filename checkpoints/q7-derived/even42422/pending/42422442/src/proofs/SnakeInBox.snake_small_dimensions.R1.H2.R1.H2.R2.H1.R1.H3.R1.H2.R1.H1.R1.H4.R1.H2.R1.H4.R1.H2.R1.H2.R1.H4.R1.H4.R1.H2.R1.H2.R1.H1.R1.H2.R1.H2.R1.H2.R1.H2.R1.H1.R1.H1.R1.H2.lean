import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s21539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560447045686) (lf 155653) (lf 155653)) (node (lf 16308953267) (lf 7969741118750436147220) (lf 16308953267) (lf 16308953267)) (lf 5973385289) (lf 3539287)) (node (node (lf 1140957193) (lf 138546787237928) (lf 1140957193) (lf 1140957193)) (node (lf 101717040857240) (lf 1153051258119880742) (lf 101717040857240) (lf 101717040857240)) (lf 1990891) (lf 94568939094056)) (node (node (lf 6509764625) (lf 963869282075738164) (lf 6509764625) (lf 6509764625)) (node (lf 126458200121538) (lf 1153055658179723332) (lf 126458200121538) (lf 126458200121538)) (lf 7449976881) (lf 819734302253563920)) (node (node (lf 130304007577765) (lf 7969741112153366380552) (lf 130304007577765) (lf 130304007577765)) (lf 6510223377) (lf 17249001711) (lf 7822284261949826400280))) (node (node (node (lf 11074084997) (lf 16912449608) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025301) (lf 1044953870738587668) (lf 134702591025301) (lf 134702591025301)) (lf 761939) (lf 3252619)) (node (node (lf 97316510998665) (lf 8265006130714777223212) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362575917) (lf 1044949474571059248) (lf 4362575917) (lf 4362575917)) (lf 16443547813) (lf 112163272900684)) (node (node (lf 810742502000967812) (lf 100060793208886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1679437) (lf 1044953874765119568) (lf 1679437) (lf 1679437)) (lf 8389566517) (lf 98966247473176)) (node (node (lf 11142328842871013457958) (lf 1153022668803866632) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 102762974726248130400632900) (lf 3293449) (lf 8265105198911463276568))) (node (node (node (lf 79791760605864921497911300) (lf 783720896249823272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669491) (lf 1044936279626022948) (lf 135802102669491) (lf 135802102669491)) (lf 15101305045) (lf 3539325)) (node (node (lf 117108257235077) (lf 7896026214343152943150) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543153) (lf 1044942878038065208) (lf 4362543153) (lf 4362543153)) (lf 1908966) (lf 105562780467216)) (node (node (lf 26940786663433) (lf 1008923970718318664) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 1108013066178445400) (lf 130306155323533) (lf 130306155323533)) (lf 16577880279) (lf 1008889885857480728)) (node (node (lf 35737416622121) (lf 1062977064535949320) (lf 35737416622121) (lf 35737416622121)) (lf 9003002018649834406084) (lf 3424565) (lf 100067101294636))) (node (node (node (lf 112709673787531) (lf 864791188308672552) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655833) (lf 8707655927592038826022) (lf 3825655833) (lf 3825655833)) (lf 141302345474257) (lf 12886237248)) (node (node (lf 1677893641) (lf 954858784151945262) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 9076897063737167347768) (lf 1613893) (lf 1613893)) (lf 130307900154029) (lf 6715389541134645952528)) (node (node (lf 1417261) (lf 1044912088490803208) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 2072701) (lf 6715425574329711493144)) (node (node (lf 106114751783085) (lf 1153018271025725452) (lf 106114751783085) (lf 106114751783085)) (lf 16577650899) (lf 3490121) (lf 117659421818926)))) (node (node (node (node (lf 1597573) (lf 12885491776) (lf 1597573) (lf 1597573)) (node (lf 64325255864357) (lf 9002803822876323872788) (lf 64325255864357) (lf 64325255864357)) (lf 6510288921) (lf 3440993)) (node (node (lf 5435957261) (lf 7084333445201925619756) (lf 5435957261) (lf 5435957261)) (node (lf 499763) (lf 1153022671488221232) (lf 499763) (lf 499763)) (lf 1990819) (lf 10939383848)) (node (node (lf 319523) (lf 9298077846437966217268) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 8781587036667273412678) (lf 48933703852103) (lf 48933703852103)) (lf 202317522370608) (lf 79170072281104)) (node (node (lf 130304812884133) (lf 7231916385199915925512) (lf 130304812884133) (lf 130304812884133)) (lf 14027423888) (lf 2015470) (lf 918817891968155672))) (node (node (node (lf 13221601413) (lf 123158993305676) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424759972) (lf 1071984264596013076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 680011) (lf 3449251)) (node (node (lf 1220755) (lf 1008900880974069804) (lf 1220755) (lf 1220755)) (node (lf 8389107757) (lf 1044953872617635888) (lf 8389107757) (lf 8389107757)) (lf 16577798375) (lf 6420151563962208682000)) (node (node (lf 8412526040113556504708) (lf 1008906378532208694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 1062977069367787600) (lf 59928551661581) (lf 59928551661581)) (lf 134706483601589) (lf 112160387203096)) (node (node (lf 11879702699) (lf 1153029265873731592) (lf 11879702699) (lf 11879702699)) (lf 134704738771155) (lf 3178789) (lf 12080021544))) (node (node (node (lf 9664798852) (lf 963864884028997672) (lf 9664798852) (lf 9664798852)) (node (lf 16577388723) (lf 1044942876695887908) (lf 16577388723) (lf 16577388723)) (lf 16980353237) (lf 864780748316999696)) (node (node (lf 954846693886673028) (lf 7527136368864564609070) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 141300197728433) (lf 1044943977549709368) (lf 141300197728433) (lf 141300197728433)) (lf 15906726059) (lf 116557896908816)) (node (node (lf 31338833158153) (lf 8265096220299510841420) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 1108015266275442796) (lf 130306960629901) (lf 130306960629901)) (lf 16577650871) (lf 7527046284777389129752)) (node (node (lf 4362477615) (lf 8781713103371979554824) (lf 4362477615) (lf 4362477615)) (lf 9003002017000365523092) (lf 3473719) (lf 11543363628))) (node (node (node (lf 112711552835717) (lf 918839882200645672) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638497305) (lf 1044936279760240678) (lf 31339638497305) (lf 31339638497305)) (lf 140752589652184) (lf 13691543628)) (node (node (lf 3825410057) (lf 7896161322331974303790) (lf 3825410057) (lf 3825410057)) (node (lf 117111747289221) (lf 1153030369411907652) (lf 117111747289221) (lf 117111747289221)) (lf 139104127393965) (lf 774698305979777040)) (node (node (lf 59926403915789) (lf 7231790284410349322248) (lf 59926403915789) (lf 59926403915789)) (lf 53331750412361) (lf 14020088513050138345532) (lf 7822230218754297856024)) (node (node (lf 864788446912544912) (lf 7969876222341210996748) (lf 864788446912544912) (lf 864788446912544912)) (lf 53332287348821) (lf 3490125) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 117660629778496) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 7305793440084505690132) (lf 101716973740197) (lf 101716973740197)) (lf 123709622509721) (lf 3285391)) (node (node (lf 44533509398537) (lf 7527082324569524437036) (lf 44533509398537) (lf 44533509398537)) (node (lf 417835) (lf 8707746005082144538672) (lf 417835) (lf 417835)) (lf 15906709733) (lf 918841537910636588)) (node (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1044953874094030918) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 8265060158517142978576)) (node (node (lf 8707709976289488486564) (lf 1044931879700398088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5839167571) (lf 141304224555201) (lf 918817892102406168))) (node (node (node (lf 7231862348606289805445) (lf 15033172046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857885867424645268) (lf 6789149506826970382372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14765670602) (lf 3187075)) (node (node (lf 14161436819) (lf 7084360467899201519662) (lf 14161436819) (lf 14161436819)) (node (lf 12685058221) (lf 1071984266475061296) (lf 12685058221) (lf 12685058221)) (lf 16040911047) (lf 684626313432203280)) (node (node (lf 1035927981531652258) (lf 954868679756595264) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306155323595) (lf 140753059315792) (lf 130306155323595) (lf 130306155323595)) (lf 134705544077493) (lf 123155503644696)) (node (node (lf 16040452267) (lf 1153030365385375752) (lf 16040452267) (lf 16040452267)) (lf 134705007239381) (lf 3162407) (lf 13690830888))) (node (node (node (lf 13624254603) (lf 1008901980485435432) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558581) (lf 8707836070477622345764) (lf 35737953558581) (lf 35737953558581)) (lf 6510338127) (lf 1597480)) (node (node (lf 1499289) (lf 8265006131814288850990) (lf 1499289) (lf 1499289)) (node (lf 140750441906360) (lf 1153035866164822072) (lf 140750441906360) (lf 140750441906360)) (lf 1071986469458493610) (lf 774698303698042896)) (node (node (lf 1400875) (lf 8265105231896812109908) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 140753864818804) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986683961) (lf 7084333434206809341976)) (node (node (lf 3288703017) (lf 7969732107153134878732) (lf 3288703017) (lf 3288703017)) (lf 12618104422856315822162) (lf 3375425) (lf 138550008840236))) (node (node (node (lf 918828891648401546) (lf 1008911876090232872) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362543145) (lf 1153022670817132582) (lf 4362543145) (lf 4362543145)) (lf 1925349) (lf 14228414548)) (node (node (lf 12416393365) (lf 7084369478396991160372) (lf 12416393365) (lf 12416393365)) (node (lf 954875284410613892) (lf 9002947964452679057476) (lf 954875284410613892) (lf 954875284410613892)) (lf 1135037413930401964) (lf 7084333429808762830864)) (node (node (lf 90673421238059478307602444) (lf 1044916486537379848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 53331750412305) (lf 141304224719037) (lf 7084369463003828371480)) (node (node (lf 105564995960976) (lf 1044949472155140108) (lf 105564995960976) (lf 105564995960976)) (lf 53332287348809) (lf 3490127) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 639048) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573461) (lf 1044943975133790228) (lf 134702322573461) (lf 134702322573461)) (lf 119311374647448) (lf 3457393)) (node (node (lf 14026940557) (lf 819749695013699628) (lf 14026940557) (lf 14026940557)) (node (lf 1466539) (lf 1044943977012838448) (lf 1466539) (lf 1466539)) (lf 16443613413) (lf 1135012670153392192)) (node (node (lf 88255274378863047984037892) (lf 864791189248278582) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 1062977068696698950) (lf 5302231115) (lf 5302231115)) (lf 16577880243) (lf 9298167898639304491024)) (node (node (lf 8707709976289488437388) (lf 7674674271766769500168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14430134419) (lf 3482023) (lf 1008889885857792024))) (node (node (node (lf 40133852274697) (lf 138552693194836) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544570728498) (lf 1153012775078117412) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 8389402717) (lf 3416479)) (node (node (lf 99516071190675) (lf 9297969756748374245422) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592311) (lf 1153055656837546032) (lf 4362592311) (lf 4362592311)) (lf 15503777959) (lf 94567664025616)) (node (node (lf 26940786663461) (lf 1008918473160097864) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871693) (lf 1153055658985029712) (lf 130305886871693) (lf 130305886871693)) (lf 1103514964915290292) (lf 819738698689347608)) (node (node (lf 26941189365801) (lf 1153035862943596552) (lf 26941189365801) (lf 26941189365801)) (lf 134704738771093) (lf 3440943) (lf 15033172008))) (node (node (node (lf 42334217707533) (lf 954862082686615592) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737953558553) (lf 6789194543922755797030) (lf 35737953558553) (lf 35737953558553)) (lf 6510321745) (lf 12080930868)) (node (node (lf 1761427) (lf 1135002771931070510) (lf 1761427) (lf 1761427)) (node (lf 1614019) (lf 1099005864776204344) (lf 1614019) (lf 1614019)) (lf 7315497005) (lf 79170072018960)) (node (node (lf 15772000427) (lf 127557845344344) (lf 15772000427) (lf 15772000427)) (lf 12322848423588720623686) (lf 1693418338862694456) (lf 7822203197156533583896)) (node (node (lf 35737416572945) (lf 7674638245168773726220) (lf 35737416572945) (lf 35737416572945)) (lf 14564384979) (lf 3506497) (lf 11677532206))) (node (node (node (lf 1433745) (lf 1008918473160097832) (lf 1433745) (lf 1433745)) (node (lf 106115288719513) (lf 1044953871946547238) (lf 106115288719513) (lf 106115288719513)) (lf 1925351) (lf 15033720928)) (node (node (lf 14564139161) (lf 9297978767246163886132) (lf 14564139161) (lf 14564139161)) (node (lf 47834058006599) (lf 9002983993249698086980) (lf 47834058006599) (lf 47834058006599)) (lf 16040943791) (lf 7822230214356251344912)) (node (node (lf 130303739125925) (lf 1153011673687425032) (lf 130303739125925) (lf 130303739125925)) (lf 53331750395921) (lf 1153060609204256956) (lf 9297978751853001097240)) (node (node (lf 12282405043) (lf 8707836057283482812428) (lf 12282405043) (lf 12282405043)) (lf 48934106505241) (lf 3359063) (lf 105565330604086))))) (node (node (node (node (node (lf 90119) (lf 117659958689846) (lf 90119) (lf 90119)) (node (lf 8929043885775664726162) (lf 1044926382947483668) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 48933972287513) (lf 3318163)) (node (node (lf 26939175837705) (lf 1008922871206674472) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532897432) (lf 7674674293757002055728) (lf 105565532897432) (lf 105565532897432)) (lf 1925315) (lf 95668450738216)) (node (node (lf 6510092313) (lf 1008905279020531764) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453701) (lf 7969930297422576746566) (lf 44535120453701) (lf 44535120453701)) (lf 7449747505) (lf 9297978747454954586128)) (node (node (lf 103915728511117) (lf 1044926382142177288) (lf 103915728511117) (lf 103915728511117)) (lf 123709085556881) (lf 17181884654) (lf 7896071238244798824472))) (node (node (node (lf 13221568645) (lf 13690847308) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 9002983966861419020308) (lf 103915996881045) (lf 103915996881045)) (lf 761931) (lf 3375481)) (node (node (lf 114908697043081) (lf 963864884029227052) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389140541) (lf 8707800048277673082928) (lf 8389140541) (lf 8389140541)) (lf 15369543845) (lf 1135019269370642508)) (node (node (lf 1026919682631049378) (lf 954863182198407222) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 59928820162629) (lf 8707836094666878156880) (lf 59928820162629) (lf 59928820162629)) (lf 7852433461) (lf 100065759117336)) (node (node (lf 11142328850567662002218) (lf 7305793433487435923464) (lf 11142328850567662002218) (lf 11142328850567662002218)) (lf 102762974726248130400632852) (lf 3244301) (lf 9298122867041077215256))) (node (node (node (lf 84122371432581) (lf 864785690750451752) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416639143) (lf 8707691955289546227748) (lf 12416639143) (lf 12416639143)) (lf 15101305037) (lf 3383707)) (node (node (lf 117110136316053) (lf 8264961095818015064110) (lf 117110136316053) (lf 117110136316053)) (node (lf 11806208975238779568176) (lf 1153029269094957112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1908964) (lf 9664266256)) (node (node (lf 31338833174537) (lf 1135024762163740744) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 140753059381336) (lf 130306960629957) (lf 130306960629957)) (lf 16577880247) (lf 1134990677302902808)) (node (node (lf 26941189333009) (lf 1071984263790706696) (lf 26941189333009) (lf 26941189333009)) (lf 8117540287063797563540) (lf 3359031) (lf 105564659515436))) (node (node (node (lf 95117487743109) (lf 100060390408232) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953542185) (lf 9076590809066900946982) (lf 35737953542185) (lf 35737953542185)) (lf 141302345441489) (lf 13087801408)) (node (node (lf 3825410069) (lf 963865983540903982) (lf 3825410069) (lf 3825410069)) (node (lf 46734412161093) (lf 1044943978355015748) (lf 46734412161093) (lf 46734412161093)) (lf 139104127590605) (lf 7084324422609508073488)) (node (node (lf 26941055082509) (lf 8707493781512778776584) (lf 26941055082509) (lf 26941055082509)) (lf 53331750412365) (lf 14020088513050675347548) (lf 7084360455804573614104)) (node (node (lf 97318524526737) (lf 7674674273965792755724) (lf 97318524526737) (lf 97318524526737)) (lf 16577650887) (lf 3391821) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 112163071557696) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 1153018271562596372) (lf 64325255864341) (lf 64325255864341)) (lf 5973286937) (lf 3473761)) (node (node (lf 44533509398541) (lf 783720897994670124) (lf 44533509398541) (lf 44533509398541)) (node (lf 499755) (lf 7305793455477668479024) (lf 499755) (lf 499755)) (lf 8929278100447367282850) (lf 138549404860456)) (node (node (lf 1351843) (lf 963869282075787316) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 9002947965552190685254) (lf 44535120453641) (lf 44535120453641)) (lf 1657385143260282928) (lf 963849490866438160)) (node (node (lf 130303739076749) (lf 7305703361494888349704) (lf 130303739076749) (lf 130303739076749)) (lf 123159329734800) (lf 17249050849) (lf 83568118792216))) (node (node (node (lf 11074183301) (lf 138552156323916) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424759956) (lf 1108013061615042580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810643) (lf 3473785)) (node (node (lf 14161191059) (lf 8265096202707324796972) (lf 14161191059) (lf 14161191059)) (node (lf 12953559221) (lf 8707836077074692112432) (lf 12953559221) (lf 12953559221)) (lf 15638257863) (lf 6715299469142098378768)) (node (node (lf 30239724216359) (lf 963875879145504832) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947140) (lf 1071984268622544976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104664461525) (lf 10201186328)) (node (node (lf 11879702695) (lf 7674737322161552801800) (lf 11879702695) (lf 11879702695)) (lf 119311307530389) (lf 3195173) (lf 12214255656))) (node (node (node (lf 10201669764) (lf 1008900880973791272) (lf 10201669764) (lf 10201669764)) (node (lf 16577388711) (lf 1044943976207532068) (lf 16577388711) (lf 16577388711)) (lf 16980353229) (lf 10939990040)) (node (node (lf 954862087250813074) (lf 864786791201767470) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 141300197695665) (lf 1153030368606601272) (lf 141300197695665) (lf 141300197695665)) (lf 16040943819) (lf 117657408552976)) (node (node (lf 31339370061833) (lf 9298167931624653324364) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 140753327947884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1112522164304265398) (lf 8264916047727113371672)) (node (node (lf 3288719377) (lf 1153051256106614792) (lf 3288719377) (lf 3288719377)) (lf 9003002018649834291348) (lf 3506487) (lf 116559775957036))) (node (node (node (lf 774698310208405636) (lf 105558351282216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825639465) (lf 8707691956389057855526) (lf 3825639465) (lf 3825639465)) (lf 140752589652176) (lf 13691805772)) (node (node (lf 5972893705) (lf 9298113871936450363438) (lf 5972893705) (lf 5972893705)) (node (lf 125907840311429) (lf 7969930296323065118788) (lf 125907840311429) (lf 125907840311429)) (lf 1135037413930598604) (lf 8264916043329066860560)) (node (node (lf 90673421238059478307651620) (lf 7305577260705321746440) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436465225) (lf 114852565098911132447113276) (lf 7896017195049270280216)) (node (node (lf 105564995961004) (lf 8707745985290935238668) (lf 105564995961004) (lf 105564995961004)) (lf 48934106603593) (lf 3359055) (lf 12080185396)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (node (lf 134702591025331) (lf 7674728321559367811092) (lf 134702591025331) (lf 134702591025331)) (lf 123709622493337) (lf 3375473)) (node (node (lf 5436219409) (lf 7896017206044386557996) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558540946620442) (lf 1153029268558086192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 1135001675037114412)) (node (node (lf 1351717) (lf 9298122882434240004148) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 8707836089169320017990) (lf 48933166948361) (lf 48933166948361)) (lf 16443662547) (lf 9298077826646756917264)) (node (node (lf 8707655931444491223180) (lf 8707655911099364409352) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430150867) (lf 141304157438144) (lf 7822338305145354944536))) (node (node (node (lf 2617319431) (lf 16912449614) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 7969741127546529169444) (lf 1499191) (lf 1499191)) (lf 1810525) (lf 3219847)) (node (node (lf 46732801155093) (lf 810743595270570030) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 1099005864239333424) (lf 16980091061) (lf 16980091061)) (lf 16040911015) (lf 7895891089861657165840)) (node (node (lf 126455515504802) (lf 7896161332227578953792) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724082829) (lf 8781713142954398154832) (lf 114912724082829) (lf 114912724082829)) (lf 1135041812513980628) (lf 138548666662936)) (node (node (lf 16040452263) (lf 1044949471886704648) (lf 16040452263) (lf 16040452263)) (lf 121510599237781) (lf 3424553) (lf 639016))) (node (node (node (lf 1400971) (lf 864790088797028392) (lf 1400971) (lf 1400971)) (node (lf 31339772813353) (lf 1062977066414997540) (lf 31339772813353) (lf 31339772813353)) (lf 6376054863) (lf 11544059948)) (node (node (lf 1761433) (lf 918829986596061230) (lf 1761433) (lf 1761433)) (node (lf 140750441906352) (lf 1044953873154506808) (lf 140750441906352) (lf 140750441906352)) (lf 1941613) (lf 783705503087001616)) (node (node (lf 3154485291) (lf 9298167936022699835476) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 1153052362329145452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852466233) (lf 783709902878392344)) (node (node (lf 35737416605713) (lf 6789194529629104635916) (lf 35737416605713) (lf 35737416605713)) (lf 12618104419557713788998) (lf 3408193) (lf 98967723868206))) (node (node (node (lf 918828891648401540) (lf 5235081256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362543129) (lf 1044942876830105638) (lf 4362543129) (lf 4362543129)) (lf 1990885) (lf 14228676692)) (node (node (lf 14563877013) (lf 819754093060210740) (lf 14563877013) (lf 14563877013)) (node (lf 1026932878448541828) (lf 1153035866970128452) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1135037413527748780) (lf 783705504831881232)) (node (node (lf 97318390292645) (lf 7969732104954111623176) (lf 97318390292645) (lf 97318390292645)) (lf 5436465169) (lf 141304224653533) (lf 819738699897421848)) (node (node (lf 105564995944592) (lf 8707800028486463782924) (lf 105564995944592) (lf 105564995944592)) (lf 6510288983) (lf 3539279) (lf 117659824472116)))) (node (node (node (node (lf 4630814725) (lf 14227767368) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447589) (lf 8707754996888236507156) (lf 103916265447589) (lf 103916265447589)) (lf 123159866687640) (lf 3482023)) (node (node (lf 11879456905) (lf 8264961094718503436332) (lf 11879456905) (lf 11879456905)) (node (lf 12617924778) (lf 8707755012281399296048) (lf 12617924778) (lf 12617924778)) (lf 15906676933) (lf 112163272884296)) (node (node (lf 88255274414894044026257412) (lf 7822284278442500816950) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772262603) (lf 1071984267951456326) (lf 15772262603) (lf 15772262603)) (lf 16309182643) (lf 10200875032)) (node (node (lf 1433647) (lf 7969822176946659196936) (lf 1433647) (lf 1433647)) (lf 8929188018558074372242) (lf 3547567) (lf 1134990677303214104))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512781245968695334) (lf 6789194542823244169252) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 6241820749) (lf 3441021)) (node (node (lf 117108257235091) (lf 819750794525327406) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362592303) (lf 7305793459875714990136) (lf 4362592303) (lf 4362592303)) (lf 15638249700) (lf 95667175669776)) (node (node (lf 31338833174565) (lf 117653516173384) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301381) (lf 1062977069904658520) (lf 121510062301381) (lf 121510062301381)) (lf 1135041811574325428) (lf 864774695634141208)) (node (node (lf 35737416622125) (lf 1044953869933281288) (lf 35737416622125) (lf 35737416622125)) (lf 134705007206597) (lf 3457327) (lf 16912449576))) (node (node (node (lf 81000834017446539126980612) (lf 963869282075574312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362543159) (lf 7674638259462424887334) (lf 4362543159) (lf 4362543159)) (lf 12986944728738600517712) (lf 13087703092)) (node (node (lf 1761463) (lf 918829986730311726) (lf 1761463) (lf 1761463)) (node (lf 1630403) (lf 1108013064030961720) (lf 1630403) (lf 1630403)) (lf 68726792233005) (lf 1008885487810969616)) (node (node (lf 11745452171) (lf 6493884492663606050824) (lf 11745452171) (lf 11745452171)) (lf 12322920481182758551622) (lf 206716105588792) (lf 7895990173451506008088)) (node (node (lf 4362477609) (lf 7969786150348663422988) (lf 4362477609) (lf 4362477609)) (lf 14564384967) (lf 3522881) (lf 112161863598126))) (node (node (node (lf 1433739) (lf 1135019264605519912) (lf 1433739) (lf 1433739)) (node (lf 106115288703129) (lf 1153040263003439142) (lf 106115288703129) (lf 106115288703129)) (lf 1990887) (lf 15033983072)) (node (node (lf 119309428007049) (lf 864790089333997620) (lf 119309428007049) (lf 119309428007049)) (node (lf 14362927298) (lf 1062977068562481220) (lf 14362927298) (lf 14362927298)) (lf 16040911023) (lf 8264952072126085890064)) (node (node (lf 130303739125901) (lf 6494001586253917896712) (lf 130303739125901) (lf 130303739125901)) (lf 5436448785) (lf 1153060609204125884) (lf 864774696171208728)) (node (node (lf 12148170899) (lf 1062977064804384780) (lf 12148170899) (lf 12148170899)) (lf 5973401625) (lf 3424599) (lf 12214403126))))) (node (node (node (node (node (lf 1138821) (lf 123157516910646) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 1044931880505704468) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 3375457)) (node (node (lf 44531361882121) (lf 1135023662652096552) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532881048) (lf 1044936280431329328) (lf 105565532881048) (lf 105565532881048)) (lf 1925283) (lf 98966985670696)) (node (node (lf 6510092305) (lf 1135006070465953844) (lf 6510092305) (lf 6510092305)) (node (lf 48933166964805) (lf 1044949476047454278) (lf 48933166964805) (lf 48933166964805)) (lf 7315529777) (lf 864770298527350800)) (node (node (lf 130304812916909) (lf 8707610875103090622472) (lf 130304812916909) (lf 130304812916909)) (lf 15034097868) (lf 2097398) (lf 8265006119719660945432))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 134702322458773) (lf 1153040261795479572) (lf 134702322458773) (lf 134702322458773)) (lf 778323) (lf 3408249)) (node (node (lf 114910844559497) (lf 1008900880974020652) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074925) (lf 9076734929752535203888) (lf 4094074925) (lf 4094074925)) (lf 6912794663) (lf 83572547584016)) (node (node (lf 1026915284114751620) (lf 963870381587365942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8781623070961850581072) (lf 44535388872717) (lf 44535388872717)) (lf 68727329169461) (lf 105563317338136)) (node (node (lf 11142328850567662002214) (lf 1044942874816839688) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 102762974726248130400518164) (lf 3260685) (lf 11543085096))) (node (node (node (lf 83572548509828) (lf 94562832187432) (lf 83572548509828) (lf 83572548509828)) (node (lf 16577405111) (lf 9002839860469435924516) (lf 16577405111) (lf 16577405111)) (lf 16980386013) (lf 10939924496)) (node (node (lf 117110136283269) (lf 9297978763947629002798) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115557171377) (lf 7674737348549831868472) (lf 106115557171377) (lf 106115557171377)) (lf 16040960235) (lf 112159850332176)) (node (node (lf 31339370061861) (lf 1135030259721961544) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 1153051261475323992) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975) (lf 7084324427007554584600)) (node (node (lf 3288719401) (lf 1099005861554978824) (lf 3288719401) (lf 3288719401)) (lf 9003002018649834406036) (lf 3408183) (lf 11543314476))) (node (node (node (lf 112709673787525) (lf 100060793061416) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737953542169) (lf 7231952430489609371686) (lf 35737953542169) (lf 35737953542169)) (lf 1153045214430691536) (lf 1335368)) (node (node (lf 5972893717) (lf 1008901980485697582) (lf 5972893717) (lf 5972893717)) (node (lf 97926681115943859833552900) (lf 8707755023276515573828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 139104127590573) (lf 774698305577123856)) (node (node (lf 59926672416805) (lf 1152998479547695112) (lf 59926672416805) (lf 59926672416805)) (lf 5436465229) (lf 14020088513050675347516) (lf 7527082313574408159256)) (node (node (lf 106114751783057) (lf 1044936278015410188) (lf 106114751783057) (lf 106114751783057)) (lf 1108004270019068102) (lf 3440973) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 12885540928) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 7969822183543728963604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123709622509781) (lf 3490145)) (node (node (lf 3288473609) (lf 7527055302971760164908) (lf 3288473609) (lf 3288473609)) (node (lf 516147) (lf 7969876242132420296752) (lf 516147) (lf 516147)) (lf 7315693605) (lf 864785697394393132)) (node (node (lf 1368227) (lf 1008905279020580916) (lf 1368227) (lf 1368227)) (node (lf 48933166964745) (lf 9076734941847163109446) (lf 48933166964745) (lf 48933166964745)) (lf 202317522141232) (lf 1134986279256653840)) (node (node (lf 130304812884109) (lf 7674638242969750470664) (lf 130304812884109) (lf 130304812884109)) (lf 15034097808) (lf 17249050817) (lf 963853888912949272))) (node (node (node (lf 13221666949) (lf 14227767374) (lf 13221666949) (lf 13221666949)) (node (lf 9002839869819446395028) (lf 1153051256911921172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810635) (lf 3506553)) (node (node (lf 1466515) (lf 9298167914032467279916) (lf 1466515) (lf 1466515)) (node (lf 12953559213) (lf 9076770958549554233392) (lf 12953559213) (lf 12953559213)) (lf 15638257831) (lf 7084234350616960499728)) (node (node (lf 88859811084653856798556166) (lf 1008911876090298432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 1099005866386817104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104664461493) (lf 116558433779736)) (node (node (lf 131403519221927) (lf 1044943974328483848) (lf 131403519221927) (lf 131403519221927)) (lf 134704470319301) (lf 3227941) (lf 12885426216))) (node (node (node (lf 10201727113) (lf 1135001672419213352) (lf 10201727113) (lf 10201727113)) (node (lf 1107986675685277862) (lf 1044949473765752868) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1135030266232471756) (lf 13087473688)) (node (node (lf 954862087250813060) (lf 7822284274044454305838) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115490054320) (lf 7969930289725995352120) (lf 106115490054320) (lf 106115490054320)) (lf 16040943787) (lf 123154966773776)) (node (node (lf 10920724719606218145800) (lf 1135024762163740750) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8117504253868195217548) (lf 140753462165614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913369) (lf 9297933715856727310360)) (node (node (lf 35737416605737) (lf 6493992581253686394892) (lf 35737416605737) (lf 35737416605737)) (lf 1761367) (lf 3522871) (lf 117659287601196))) (node (node (node (lf 918813498284261508) (lf 954868679756480552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639449) (lf 9002839861568947552294) (lf 3825639449) (lf 3825639449)) (lf 140752589619408) (lf 1335374)) (node (node (lf 5973155865) (lf 8265105211006091182126) (lf 5973155865) (lf 5973155865)) (node (lf 125908377182341) (lf 1044949475913236548) (lf 125908377182341) (lf 125908377182341)) (lf 1135037413930598572) (lf 9297933711458680799248)) (node (node (lf 90673421184014633310388236) (lf 7674512142180183867400) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 44535523123217) (lf 141304224719085) (lf 8264952076524132401176)) (node (node (lf 97318457409680) (lf 8707754992490189996044) (lf 97318457409680) (lf 97318457409680)) (lf 5973401685) (lf 3440975) (lf 112162266251316)))) (node (node (node (node (lf 873787397950750852) (lf 138551351017536) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 99517816152213) (lf 1044942875622146068) (lf 99517816152213) (lf 99517816152213)) (lf 123159866687700) (lf 3408241)) (node (node (lf 9731940489) (lf 8264952087519248678956) (lf 9731940489) (lf 9731940489)) (node (lf 1548467) (lf 7674737344151785357360) (lf 1548467) (lf 1548467)) (lf 15638241477) (lf 1135014320024813612)) (node (node (lf 29140078370853) (lf 9298167918430513791028) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 9002983994349209714758) (lf 48933703852041) (lf 48933703852041)) (lf 16443662515) (lf 1134986279256702992)) (node (node (lf 8707709976289488486540) (lf 9076590792574226530312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16309199059) (lf 3416479) (lf 9298077831044803428376))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 1044926384021225508) (lf 65424767508519) (lf 65424767508519)) (lf 6510321749) (lf 3375485)) (node (node (lf 10182981059645284720658) (lf 810743595673223214) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 16980091053) (lf 140753059053616) (lf 16980091053) (lf 16980091053)) (lf 16577781959) (lf 9297843639466133225488)) (node (node (lf 126456052375714) (lf 112155421147208) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886871749) (lf 9003074071839315427408) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513980596) (lf 783709901133512728)) (node (node (lf 1071953480082866342) (lf 8707800026287440527368) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 134704738771141) (lf 3457325) (lf 14227767336))) (node (node (node (lf 1663115) (lf 98960878764072) (lf 1663115) (lf 1663115)) (node (lf 3825655861) (lf 140753058955300) (lf 3825655861) (lf 3825655861)) (lf 1843297) (lf 13087637548)) (node (node (lf 14429905049) (lf 95662746697774) (lf 14429905049) (lf 14429905049)) (node (lf 140750441873584) (lf 1062977067757174840) (lf 140750441873584) (lf 140750441873584)) (lf 8389501005) (lf 819734300642836496)) (node (node (lf 11745468587) (lf 972891874627551259) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 1153055660864077932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 206716105818200) (lf 7527055291976643887128)) (node (node (lf 4362477613) (lf 7231916387398939181068) (lf 4362477613) (lf 4362477613)) (lf 12618104422856315822150) (lf 3440961) (lf 100067235512366))) (node (node (node (lf 1187979) (lf 116553870278696) (lf 1187979) (lf 1187979)) (node (lf 3825541145) (lf 1044943976341749798) (lf 3825541145) (lf 3825541145)) (lf 1876163) (lf 14362632278)) (node (node (lf 12416393353) (lf 819754093462863924) (lf 12416393353) (lf 12416393353)) (node (lf 1026937276495052932) (lf 1044953873959813188) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1957999) (lf 7527055287578597376016)) (node (node (lf 97318390292621) (lf 1044925282630533128) (lf 97318390292621) (lf 97318390292621)) (lf 5436448841) (lf 141304224653501) (lf 7822239225953552613400)) (node (node (lf 1466419) (lf 1153035863212032012) (lf 1466419) (lf 1466419)) (lf 53332287348761) (lf 3391829) (lf 123157382692916)))) (node (node (node (node (lf 9463472261) (lf 14362001480) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 1044949472692011028) (lf 101716973625493) (lf 101716973625493)) (lf 123159866671256) (lf 3506545)) (node (node (lf 14026940553) (lf 7527136367765052981292) (lf 14026940553) (lf 14026940553)) (node (lf 1548349) (lf 1153030368069730352) (lf 1548349) (lf 1548349)) (lf 15906676901) (lf 13086867528)) (node (node (lf 99517413499013) (lf 8265006136212335362102) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980235) (lf 1099005865715728454) (lf 13758980235) (lf 13758980235)) (lf 2007157) (lf 94568200896536)) (node (node (lf 11142112670088899674150) (lf 1044936277746974728) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 1744981) (lf 3383707) (lf 7896161310237346398232))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437512784544570728486) (lf 7969786163542802956324) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8389369941) (lf 3473789)) (node (node (lf 117110136283283) (lf 7527091332868290822190) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309039) (lf 7674728341350577111096) (lf 4228309039) (lf 4228309039)) (lf 15638249700) (lf 98965710602256)) (node (node (lf 22542605918217) (lf 123151745400904) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1071984269159415896) (lf 130306155323589) (lf 130306155323589)) (lf 2023543) (lf 83568118530072)) (node (node (lf 26941189365777) (lf 8707836055084459556872) (lf 26941189365777) (lf 26941189365777)) (lf 121510330671253) (lf 3506479) (lf 95669054717996))) (node (node (node (lf 9887797121270329483268) (lf 1008905279020367912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772715033) (lf 7969786164642314584102) (lf 31339772715033) (lf 31339772715033)) (lf 123709890961617) (lf 12215148598)) (node (node (lf 117659959230610) (lf 7822338317239982850094) (lf 117659959230610) (lf 117659959230610)) (node (lf 1663171) (lf 140753059119160) (lf 1663171) (lf 1663171)) (lf 139104127639757) (lf 1134986279256391696)) (node (node (lf 15772016811) (lf 6789032397843495747592) (lf 15772016811) (lf 15772016811)) (lf 12322920488879407095882) (lf 206715971371064) (lf 8264925054926368129048)) (node (node (lf 3288670225) (lf 1044931879968833548) (lf 3288670225) (lf 3288670225)) (lf 16577667287) (lf 3547567) (lf 11677581358))) (node (node (node (lf 11678122122) (lf 116553870327848) (lf 11678122122) (lf 11678122122)) (node (lf 105565532897460) (lf 1062977066549215270) (lf 105565532897460) (lf 105565532897460)) (lf 1892547) (lf 16912769148)) (node (node (lf 972878684850651272) (lf 7896071253637961613364) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 15436669122) (lf 1071984267817238596) (lf 15436669122) (lf 15436669122)) (lf 131407344877742) (lf 9297969740255699828752)) (node (node (lf 103915728511141) (lf 6789149491433807593480) (lf 103915728511141) (lf 103915728511141)) (lf 6510223433) (lf 1153060608667254972) (lf 7527136356769936703512)) (node (node (lf 16308936883) (lf 1153051256375050252) (lf 16308936883) (lf 16308936883)) (lf 53332287332425) (lf 3473751) (lf 112162400469046))))) (node (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 8707655917696434176020) (lf 31339638464533) (lf 31339638464533)) (lf 6510288969) (lf 3408225)) (node (node (lf 3288473613) (lf 1135030259721961512) (lf 3288473613) (lf 3288473613)) (node (lf 516157) (lf 8707691961886615994416) (lf 516157) (lf 516157)) (lf 1990851) (lf 105564055535656)) (node (node (lf 303139) (lf 8265060178308352278580) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8707800060372300988486) (lf 40136939708425) (lf 40136939708425)) (lf 202317522370640) (lf 7822284257551779889168)) (node (node (lf 130304007577741) (lf 1153012773199069192) (lf 130304007577741) (lf 130304007577741)) (lf 123159329734800) (lf 2097390) (lf 9298023787849274884120))) (node (node (node (lf 11074117765) (lf 117661435084876) (lf 11074117765) (lf 11074117765)) (node (lf 6936804533563976614036) (lf 1062977065341255700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778315) (lf 3424633)) (node (node (lf 936845489248239752) (lf 8265060173910305767468) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8389107765) (lf 1153035865627951152) (lf 8389107765) (lf 8389107765)) (lf 16040927463) (lf 684626310882066448)) (node (node (lf 1026919682161262724) (lf 1135007169977581622) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162573) (lf 9002983999846767853648) (lf 59928820162573) (lf 59928820162573)) (lf 139104664576213) (lf 10201137176)) (node (node (lf 97318524510375) (lf 8707745983091911983112) (lf 97318524510375) (lf 97318524510375)) (lf 119311307530437) (lf 3277077) (lf 11677319208))) (node (node (node (lf 83572548509828) (lf 918828887084204072) (lf 83572548509828) (lf 83572548509828)) (node (lf 12282388647) (lf 1153022670682914852) (lf 12282388647) (lf 12282388647)) (lf 14832804045) (lf 13087408144)) (node (node (lf 810731505810817156) (lf 864786790799114286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 141300197728441) (lf 7969885253729721565240) (lf 141300197728441) (lf 141300197728441)) (lf 15906726091) (lf 9664315408)) (node (node (lf 26940786647049) (lf 1008918473160114252) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 1071986469256413292) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943) (lf 774702703623634968)) (node (node (lf 35737416622097) (lf 140753058725896) (lf 35737416622097) (lf 35737416622097)) (lf 9002984002601856041108) (lf 3424567) (lf 112161729380396))) (node (node (node (lf 112711552868493) (lf 1008906378532012072) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362543157) (lf 7674674288259443916838) (lf 4362543157) (lf 4362543157)) (lf 123709823844560) (lf 1597512)) (node (node (lf 31337759285257) (lf 1135002771931119662) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377247941) (lf 9002902928456405270596) (lf 125908377247941) (lf 125908377247941)) (lf 130307497500845) (lf 7527046280379342618640)) (node (node (lf 59926672416781) (lf 6789068426640514777096) (lf 59926672416781) (lf 59926672416781)) (lf 44535523155985) (lf 14020088513050675216444) (lf 810731501045317656)) (node (node (lf 106114751766673) (lf 8707691942095406694412) (lf 106114751766673) (lf 106114751766673)) (lf 1777753) (lf 3457357) (lf 100067638165556)))) (node (node (node (node (lf 1597579) (lf 116561118134336) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 1044936278552281108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311441764505) (lf 3514795)) (node (node (lf 5435957257) (lf 8264925065921484406828) (lf 5435957257) (lf 5435957257)) (node (lf 516139) (lf 1044942877501194288) (lf 516139) (lf 516139)) (lf 6778560549) (lf 107213927022636)) (node (node (lf 1400995) (lf 7896161325630509187124) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1153035867104346182) (lf 48933703852101) (lf 48933703852101)) (lf 202317387923504) (lf 918813494055895056)) (node (node (lf 6936768500368374268044) (lf 7969786148149640167432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1728595) (lf 17248821441) (lf 1134990677303164952))) (node (node (node (lf 13221798021) (lf 14362001486) (lf 13221798021) (lf 13221798021)) (node (lf 9002857884217955877012) (lf 1153055654958497812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728715) (lf 3539321)) (node (node (lf 1728659) (lf 6715425586424339398702) (lf 1728659) (lf 1728659)) (node (lf 16980123837) (lf 1062977067220303920) (lf 16980123837) (lf 16980123837)) (lf 16577847527) (lf 7526956208386795044880)) (node (node (lf 100067236438178) (lf 918839882334961728) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724082885) (lf 1108013065641574480) (lf 114912724082885) (lf 114912724082885)) (lf 139104664330421) (lf 117657945423896)) (node (node (lf 16040468655) (lf 8707754990291166740488) (lf 16040468655) (lf 16040468655)) (lf 117112149942421) (lf 3309861) (lf 589864))) (node (node (node (lf 1155211) (lf 864786790262095912) (lf 1155211) (lf 1155211)) (node (lf 1515577) (lf 1044953871812329508) (lf 1515577) (lf 1515577)) (lf 6510338135) (lf 1335336)) (node (node (lf 1253523) (lf 7896071250339426730030) (lf 1253523) (lf 1253523)) (node (lf 1153027620096901296) (lf 1044949475107930168) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15772246187) (lf 138548129792016)) (node (node (lf 10920724719606218129416) (lf 1135030259721961550) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8707800064226900869260) (lf 1108019664321953908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986913337) (lf 6715398552731947221016)) (node (node (lf 26941055115281) (lf 6789140486433576091660) (lf 26941055115281) (lf 26941055115281)) (lf 12617996333166656897094) (lf 3391803) (lf 123156845821996))) (node (node (node (lf 7527046280383705464964) (lf 963875879145439272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953443865) (lf 9076626837863919976486) (lf 35737953443865) (lf 35737953443865)) (lf 1892581) (lf 1597518)) (node (node (lf 10268876937) (lf 9298122879135705120814) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276964839618) (lf 8707800059272789360708) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1067481769849749676) (lf 6715398548333900709904)) (node (node (lf 90673421238059478307651596) (lf 7969660047360073564168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510223439) (lf 141304224719069) (lf 9297969744653746339864)) (node (node (lf 864788446912544912) (lf 7969930265536739541004) (lf 864788446912544912) (lf 864788446912544912)) (lf 48934106603545) (lf 3457359) (lf 12080234548)))) (node (node (node (node (lf 872488965) (lf 13690830920) (lf 872488965) (lf 872488965)) (node (lf 134702322573477) (lf 7674737328758622568468) (lf 134702322573477) (lf 134702322573477)) (lf 1008925627905638552) (lf 3441009)) (node (node (lf 11879456909) (lf 9297969755648862617644) (lf 11879456909) (lf 11879456909)) (node (lf 1548459) (lf 7969885249331675054128) (lf 1548459) (lf 1548459)) (lf 15638241445) (lf 107214061240366)) (node (node (lf 88253503491431971867082756) (lf 864791188845625398) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460473106039095304) (lf 9076770970644182138950) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16577880275) (lf 9298113855443775946768)) (node (node (lf 8707709974640019669132) (lf 1153018270757289992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14295916691) (lf 3449251) (lf 963853888912998424))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437260579666835947558) (lf 8707610890496253411364) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6510321741) (lf 3391869)) (node (node (lf 10182981059645284720644) (lf 7896017207143898185774) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1135012671898681516) (lf 1153051258790969392) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16577781927) (lf 9664004112)) (node (node (lf 1035927981531652258) (lf 963882476215304264) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 1153051260938453072) (lf 112713566560397) (lf 112713566560397)) (lf 1135041812513849524) (lf 810731499300388888)) (node (node (lf 1450033) (lf 9076734907762302648328) (lf 1450033) (lf 1450033)) (lf 119311307415701) (lf 3359023) (lf 14362001448))) (node (node (node (lf 1155085) (lf 98961281417256) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 1153051257985663012) (lf 35737953558569) (lf 35737953558569)) (lf 6510321753) (lf 11678277678)) (node (node (lf 1499283) (lf 1008901980485648430) (lf 1499283) (lf 1499283)) (node (lf 565315) (lf 1071984267011932216) (lf 565315) (lf 565315)) (lf 8389500973) (lf 864770297587630096)) (node (node (lf 11611234443) (lf 972891876976427088) (lf 11611234443) (lf 11611234443)) (lf 61028331806791) (lf 206716105818168) (lf 783709903281045528)) (node (node (lf 3288702993) (lf 7305703363693911605260) (lf 3288702993) (lf 3288702993)) (lf 135804250415315) (lf 3473729) (lf 105564793733166))) (node (node (node (lf 11745239179) (lf 138546787188776) (lf 11745239179) (lf 11745239179)) (node (lf 106115288719541) (lf 1044949473899970598) (lf 106115288719541) (lf 106115288719541)) (lf 1876131) (lf 14362894422)) (node (node (lf 14563877001) (lf 8264961099116549947444) (lf 14563877001) (lf 14563877001)) (node (lf 8412670172895966150788) (lf 8707836088069808390212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449731119) (lf 810727102998806544)) (node (node (lf 130304007577771) (lf 8707601867903835865096) (lf 130304007577771) (lf 130304007577771)) (lf 6510223437) (lf 1153060609204256988) (lf 8264961083723387158552)) (node (node (lf 3691421747) (lf 1044953870201716748) (lf 3691421747) (lf 3691421747)) (lf 5973401673) (lf 3424597) (lf 138550545711156)))) (node (node (node (node (lf 10000343173) (lf 15033172040) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 8707800032884510294036) (lf 134702591025317) (lf 134702591025317)) (lf 778333) (lf 3539313)) (node (node (lf 14027202705) (lf 7896071249239915102252) (lf 14027202705) (lf 14027202705)) (node (lf 4362575925) (lf 7969930285327948841008) (lf 4362575925) (lf 4362575925)) (lf 16443547845) (lf 138551552344136)) (node (node (lf 125906229436549) (lf 9298023804341949300790) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053954476615417994) (lf 140753059233862) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8389566549) (lf 95667712540696)) (node (node (lf 91277957943850287122169894) (lf 8707691939896383438856) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48933972254741) (lf 3211529) (lf 8265096191712208519192))) (node (node (node (lf 79790579942186610048679940) (lf 138553498501216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416639155) (lf 1044931881579446308) (lf 12416639155) (lf 12416639155)) (lf 8389369933) (lf 3506557)) (node (node (lf 99516071190661) (lf 819750794927980590) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581121) (lf 7969876246530466807864) (lf 1581121) (lf 1581121)) (lf 15638249700) (lf 100065222246416)) (node (node (lf 31339370061863) (lf 1135023662652096584) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724033677) (lf 1099005866923688024) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575) (lf 954846689523728408)) (node (node (lf 3288719405) (lf 8781623031379431981064) (lf 3288719405) (lf 3288719405)) (lf 134704470204565) (lf 3522863) (lf 98967589650476))) (node (node (node (lf 95117487743115) (lf 1135006070465789992) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655849) (lf 1044931881713664038) (lf 3825655849) (lf 3825655849)) (lf 141302345474265) (lf 13087719478)) (node (node (lf 1253401) (lf 7896125293534955274286) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1153051259327840312) (lf 1728707) (lf 1728707)) (lf 139104127639725) (lf 6420241635954756255760)) (node (node (lf 8633859947400709554314) (lf 7674476113383164837896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12322920488879407095878) (lf 1024123) (lf 9297942723055982067736)) (node (node (lf 4362477585) (lf 8707655913298387664908) (lf 4362477585) (lf 4362477585)) (lf 14430134471) (lf 3293509) (lf 116559910174766))) (node (node (node (lf 1187857) (lf 123151745400872) (lf 1187857) (lf 1187857)) (node (lf 864792845495992472) (lf 140753058971686) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892515) (lf 16913031292)) (node (node (lf 4362280977) (lf 8265006135112823734324) (lf 4362280977) (lf 4362280977)) (node (lf 126458200121538) (lf 140753059217476) (lf 126458200121538) (lf 126458200121538)) (lf 7449976913) (lf 7084369458605781860368)) (node (node (lf 97318390243469) (lf 7674593206973476683784) (lf 97318390243469) (lf 97318390243469)) (lf 5436416017) (lf 1139544861982818492) (lf 864774696573861912)) (node (node (lf 12282388627) (lf 1044925283435839508) (lf 12282388627) (lf 12282388627)) (lf 6510288981) (lf 3490135) (lf 12214452278))))))
set_option maxRecDepth 524288 in
private def p21539 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee624585170861088622a859280b712642b684eb17de016a098c02d05e9016e24c856d09da147426984f50262160402d818502ee2e2c14d85150a6614d41d8821303f22e0c24584fb094e12cc25883b90b1e088217fc7b306de1ee2110c1b70442142430a85950c6e201417f88068443088412f859714d204ac3ec42218442103c3d787b30f6e1ee41be82f9160908861f387a70f761ee438d843904c208822cbcac9159e0c0c56043b98b26103420981b707ce142430a86170b2a165c31b86270aba220c1dc827304c2247a441c39f0546220a1dcc78704b61de211ac26104e6245a02dc4990ada04c4276851d09a613d402d8297053205540bc84fd08f6129c25985330a6a0ee411a82268bbf041c2ef811a8ac70aec16142358ac608d2515c63b0ab2280e2cb86269107203440888090ff20be41b5853f1619158e12783e70ac6157431385970c2e14240e281db0fad158e12783e70b1e09dc441856313ff18dc2ca86250ab9220e3f18805038a15960958a5e8ac70bfc3f2883306de071455042ff8872086211ac7bb046a18942ca863704320e7c21c82a30f72163c3d64235849e0f9c2ae42218aba189431385950b2e18dc30b82190f760714284405b8442160409883e7093215b4276851d09a613d42b1818f052a0a7415882ad0a6a14ec2c9847b090e0ee4209840d05fe2e5c27e81b30469000e001805a846b1594127824d11062fd450a89ff143228ac5028a030606051411a886297eb038c4acc72706d61caa441ca1d1542293453b80e302721c6a2b2c55d0c4a189c2ca85970c6e185c1cf850710660dac41045638932062414d8515042e14d21cfc55f0ac90ce6040808f011a2762110c131093215b42758339069210c45f683a90a6508662af8562831b129c25d418784260a6a098c4990ada13b42758131030e0ce41a4817b031a119c218829b0b26144c16682130a6904c624c856d09d613b428e84d3043211ec244851517ea10cc22184470b2614ec1568b75053605dc0bc82cd171e093c1108277097a04c41cf855d12b229e45548a4f0c4a04e42ca87bb0c6e158a1cfc39f0f3f0ffc204872c873f1e7c1cf8a0313fe281409c8741080a220a3cfca1501ca1cc21cfc0e5073e1e7a5fac4670b260ab45f9c4fd17e3055414d42198ada12642998535088e0ac4233834d0b2610bc1e1822104320b340bb829a97df15b424c8335068610c428983ad0a652fb628984308af714bc2bd407381520322038c071000a01ca5f5c5490b092fa6295852709152f9e15484db0ad12f96306860f0bb12f8e2c78585095e0abc222857d098a03321fec43507fa116a5f0c43f09aa2d8a5efc58f0b0d2f7639880ff10252f6e225857c819b15ec2be85110932122a065c0cb000e03325ecc02d05e12f5e265831e97ab0f842184b9183c22e4225ac2db07c60c0625a830097a712541774bbf85b62efa1ddc3ad077610c25e8c10d095a04ca5e7c44706a12f3616d84ab05fd2f2e0fc824c965f2b3c5908551165d2f2605480dc85f70b6c17d4bc7872610c25e2c4a3005e0bca5e1c5110a950bee1ed82fa978312ac17e4bbf87b60bfa5dec2db05f50bf616d82fc897312c425c81b49777184431a4bb9896e16225dbc4b702692ed608681368bd717ac3218604817702ec0608014976714642a54bb1890214d25d7c44707852eb616d83008c430e4c1e445a38c42168a308c6430bd5169e30885a6975714442994ba988860d322fcc6050bdf190c2fc45998b3217ba5d3c5f90c8618d22ffc60f0bfd17ee2cb85fa8bbf177c30185ae974b0ab45b74ba38a420a9c2b34ba1898a13b25cfc5970b8e08e25cec33108612e6e0aa81b4973312a425d4b97892614d423d84ba89831304261c46f09852e5631b84d70b2a18542874b93818a0ba41e546198b3218625c8c2ad05992e3e13d8b5c971b0b0c14482389717043c088829a96df05540ca49e5863a10c22dbc2b509d215fa0a7c38308c6110c2c5858f029e16da2cec59d0b8608e2385c2b916dd1bce5b882c2829f202438583610ff62ddc36188210572096c0ef82c30bae166430c86f30e4e053c3e284d70a1d053e12d81df05720b0c2eb85990c3217542cb86270b660d840aa8b8b0fd60ac43d7850f1712134c28e851f1036030c1e5833f05ce2dd40cb84c3022608444f28081029d2e2e12d81df05720b0c2eb85990c3217542cb86270a422e262ab8b878a1a2e1629e84f50b112e0e16e82df08612e061f6839107452dfe1c883d096fb01a408e819696f708445ba4b7983f22dd25bbc2a310412dd60aa82b105351b960ea81df0dc92dce2af82670a420b0c2b28b7196c2174a2dbc5b70e171c2c40448bb8abe0aa426b850b0c2618542ce85950bd618dc2b4870d883e2d7a385c0d10e1116de40485b70e131c9c379c0ff0d8516de37980d30b6d1bce15d82b9117516de3fd825b16e21c2438686f30e1613dc15181c90b6d2dc63ec81df1032208440e84f7054616de29f82c30ba216742db85c303460a4411c4b6f83ee08e25b6c0c301f918c624984ba8bb7127c17a45b18c6216c22cdc59b0bb516fe2cd85be8b77186c2dd4b6b8346184c5b4c6430b6d2d9e054801496cb0e4c1e24b638a1615a430a8b618c7218da5afc42306b92d7615582cc96b70ac40c84b59890211e406980d10a952d5e0e484f70a19) (ReplayFast.packedGroup 6 0x343e2c682d09a1b127409245bf834616fc1ae4d0b8b2215f2684c43f0ad1341e28b839a9a0b163c2354d03893a048a680c12b03392ed62208bb482d7074408a816b0522083267fc43507fe116a67ec1e5171d33ee21f860c865b0c641964cf987da147c2ac4cf787220fb41e84cf58b2e0e8a679c383193d33c61bb845a99df0e0c676c44308cd33ae0958a6899d3018c02f801499cf126c17a4ce58b8614fc0964ce38de6159a670c43d0ab232942b34cdf89aa33761618b710ad1335e2228cd699b70c641954cd98c46156a66bc58b08d1335624f82f299a70d945ab4cd18b1611b2667c13d14bd33362cd862e999707742874cc9855a07841694cc786320d72662c26b0a462b62661c37b0abd33061568cb08b9316ec2e44cbf8c7e32f62f8845a9977019c0ca4cb9887a177265bcc0502d532d615681e7196132ce5b085dc9963163c1694c31887a147c2b34c13982612bc6184caf83ca0b4a58bc3f7162d32b61d4843099570be41ea4ca98826329e2208468976b103423444ad895a2ed22dfc5bf0be53296501863a8bcf179c31f4ca38942048a650c52113fd327e18f8430993b126c64dc18f02b213aa64cc02d0c85325e13b8b5c824300ac0904c95892e048a252c0210249042625281089927036c6314c9188f630c2251c4a3005e0492644c4a31911145628a8202991f00a41784c8d899a057a63cc48108e214e2112c02b044a31e2645c21f024d322601782f4990f0cbc2184c85876e2f62641c4950c1d1c2e016870a8c1f00a43074c81843a049a268c31b09a131fe0b9829a98fb03dc0234c7b8042012263cc4a1024d31de23782fc98eb019c1a74c73892e0492638c021032531be251812698db05fc0924c6b804204825a4c4c1169131a6011804898cf007c0244c65803a01222e2c1af00f90d562e28238869f0d3c216835498c706cc2598bb4876706cc30d43ab87660eaa630c2790599317e0fc822682bb05742454c5d8aea13c262dc47909d531662538bc898af12440c64c55888a15da629c23f01b9314622083c28d6710241f986b2989f110c1a54c4d8046311624a82f297cf01440364be3892a06325f0c6f704ce1c12314c62914812e8e22383c3172710bc1a6470b877e176a321c49b05e518e62828a528c5328fc09f8a34835b06b430dc4b302650ef65c183bc8abf157c5f0416f855205ba02dc4c500b5183e16c8c448c070b64301460d8abe2f9a2b5cbe317bd0b962238b928237157c2b54107820e046a08bc107022d0b5e16b82e4825b09443854109821204b22eec55f1745159e2af85668ad3157c2b445cd8bba17322f8c60f0c1917a630785f08bcf183c2f445e18c1e17822f1c61b0bcd170631485c08b6718a42d942938c720a4a2e7c6390bc5170e32185c28527173c1494c0f8ada12646074c4b890213b2624c4b11759311e2068c0886030b6c1804129821604a208cc2df02312f5e16e8bd697b30b645ec4bd385b22f4a0afc10f02bd04ce0868132863f0b7418f41278216049a091c10b024504960858124825f043409742f185b20bc217bc2d905ed080e088820287370b7c1cd412182160482179c2d905e50bbe16c82ee8993043c2644bc585b22f122dbc44b0b6d311619f82f298870a04155828298830e4c1f24199819e00520c9c193052e066261fc4b105f930f626284ea868f126c1a34c2183e22dd40f94bed863a0d4214ac023052901160228bb7800a01f2125c10d04962eda2fac6390be90ef65f68431015e0e6a1d7c3bd075d13262648c209877090c1414c39895e2f2209bc10d049604da61bc4c708610eae1d58430986b0ed420c4131892a0edc0984c1d89523072619c4fd0902152a618c48109f90f2e077804a878f0f1c21583ca85eb0b6417a4c2f897a30b623884fc985710bc1f24c1d983a152a1a3c2d9068d30a628c829a984f0e5c2184bd183562f42612c23f05350d1e014834705e50d161a283370861308e1ee80dc984306a40bb805302bd29362608a4c895712ac6034c1f809e025c03e4c1d88e612f260dc4910979306626284ee9793131427e40f181e22f22098c2d90261303660684ea982f057414d4c15895a12f209ac10d0269060e16c849505e903ee07d804c82eb060c0ba829a9827152c2578bde98230f642184c0f89da30362408532981715d414d46038a22127c24545db85b2176a2d0c6030b410a5607b804a846314cc0fe84f2845b08c414a822c981311042334c07892a12ea29dc10b004e048229bc27504e21d8a063c0a9018d13ce29d84730a6d13c6279847109e105be2af843f00b22f9c26d816f180b18f42dac61b0b69300e1bd83730f2130060a981a28253128c09443af875e10c25ffc37317fb075c45d4bfb809e01aa5fcc5110a690906120829a97ef0dcc1c0837b128d2fd624d8ba097df2e2c14d851904052f762888538896f02bc2184137896e04da5b1c58f08d92c3603e8157009e065a48fc2ad05a5171e31485c691072f7408281010e491bf6027806c8df3043c0ab801480670064019463383f20a6a2d5c08f010227c22a7c0f7009915362a7854d15a5167e01680c8823302bc1ec839a8083010437e851f0df1010629085230e2d00ce083830b027a00cc08c80410b5618cc2cf4637874e10c2313c36f07021b6230bc15509f917de31d85978c5217da2cac55f16c5)) (q (ReplayFast.packedGroup 6 0x8241038a089c1b37cc0f74d819c1a0b4a621c0ad1c1d2ade41f8c431b0216142c380d101a61f3c257807f03e635e426b8b590a962adc23984ec9c1f14641014d819886344c3fa883f1b021f3a6ebcdd71886344c03f85871c1a0ecc16a80f51a5a11cc2c18123199e1ee2706cdf303d9310e44185851c1a37ec6f98c4305a938362c2807f03da0b541698c43848a310a5b8c2a304a232e45b885629b8b0a2c5b54d8182d61ee2488c51f122127d626b89f48edb0afc3b643a381660e8a149c153054a0a4a4fac521073d252e4fa894b09b222b24fac4d51b010a3615a828c8edb1e14139876c93c30ad414d4965863634da4a9c447071a0d4248ec53f07da156219bcb8b066e15f247bc00b00f90cde26f8dc4849b111c21883370791083629189528403080447b88fe8403099c12a891c81230804126408b83ee0832041c083132e27840428aa68107020c045809112c9020e4fa80831371382e1538d088f0b099c136878497b72e2c5ed48f784b623da704c1af03dd323614d81b1836232325d8c5870b0a0a3e5ac8d36834b12645d841a1834a0a3c0d04e07892e064a702c46f0a6931be0178c6e84c7381447b826312393816129825711fd380e0f082ce831714bc061818b1bf9356627c8d589c0308ac01582288317062c1164dff801e00240354dfd856614bc224857e9bf737cc1694df985d203145d74df7848a16226fac44706a610bc1e44df3835e161a6f8cddf0042089a6f7cc31080a37b628f89fe9bd710841e84de5892e124c1164d799af237944504de9890211e42a54de7893213b2317c5cd0c5d37960e788709bc7047c1164de1950e28ec0b489d29bbf089c6e981249bbb12742764ddb88f213b26ecc0d70029375e0ee81d7109537562238bc6991b014c6464951880a25425edc44b17b613746e24c058a7e08e20b6ccfb180a05b26e9c227094208aa0b6c05909b605b26e8cd750535373e00f80c89b9b12745d0442988a618442f7835d08520f426e5c4f7117537262a585889b8f111c1a54d6583be3592667ca3f199e26426e2c5850b0e12bc06647418e8221c413a87849b87097c13a87769b830ac429684e50af136fe0a5814114d125ee0e1812b12f534ee0c68d3a9b7b04ac12f8a589b7700740234583897a063425485829b730dfc2864a39873610c210ac215053525f601b897c930f29c44c38149147125f6095825d12f936de00e818e9b6b067414882369b6707ec05482268acf0a8c2b34db19b260a6a6d7c2a10f9d36b6061822c9a970ac46a582269af713ec27c8d7a816f04ac05b40cd970603326d5c4fb177206d2256cb831b0d02de52c84ad150902d617c83f7152d000605b8001016936a618c82f90bf9369e215842f06a536960888d7c9b47056414d4da1809203f26cfc1dd0a1936760fd8b749b37047405f822c9b33164c2c24d4f87ba105a670c51f080a33822f3ccfb0bce353a6cbc7e302561ee26cac04f00f9364e029807c9b2314cc115486784e2096c4334d8f845a128c1e3474184e209cc3a04d4f887e136c6a74d8d898a06426c5c31d00f930b62378c2c9b130a6c0ac84fc82bb0a6414b815c9b0f01ec00a4d85896e03726c1c6190bad360626b88a69aff10fc4144d7d83f600526bdc2b116ea2e2c0fe848a9aab151c6aa4d7983b2074c4254d77826a06d26bac31b063a057a0aecb8b02ba0a6a639c02718e535ce15d82b91185084614d8211031d35c60fe829a9adf11cc237854a9adb352c1174d6b85362e2c0ac848a9abb0ac46ae4c7f8562084463f4d69801603726b3cd370b090d061a0838a9acb07744384b7b82aa0ac45bd818e9ac7014c0af4d618b0a34dc2c34d5f823a064a6aec1911ab7084414d4d5989f6122a6abc211032d35562a1848a9aa7161c27a850c9aa309c442e4d4f80b20d9e1b3832c89a305642684c6d804e31b26a6c42f0695342626a8d089a970a640cb4d49842a065a6a2c193032e05540f84d2d81a635125bfc44f16fd046e153811a9a4f0d8c6934c53820a34b20b5c26b02d5171604f85c4821302b46294035806a04226a3c2af1a1d2dce1518b729a170abc6854129805e04a26a2c5870b0a0344257854a9a87164c2c34d418392158a69fc1e705a52dfe1f48b7e86870a8c618428d89d22f6a11ec335068610c211dc23d051a08ea2fec453072217f41e74941881610241fd8940981b12646064d3d8d7a02cc352418b804e062a686c02b1a19315e2488c571a772e642c4418b893a062c0924d39814a013269bc4af09f934360c08d0c991712846454243848604ba699c49b004634ca08dc0b302352ec65d884ec9a6b11e42774d33867a0bca2bdc449056615ea698c49b09320f022e3c5c70ba934be26584309a5b040c3524d2b81b20052694c2d905ba0d2a693c4370659349623d846f0a7117f61ac81718b3217f20b6c171051605b2691caed13660c1c582411b887a149408d85f707453486263831e87470e441f783a28c1b10dc65f860c9a3f074428748f384ce096c4794ab989e62ae249bc2a103aa0b0a451c8a309b224da2dac4450b1611aa0b5c5210552135c1cf863b0c7a17042da816a9a3b1044233493f8a42148c49f4d1b8b1e344a685c4451a15346621c85dc9a2f0abc2c682d282df054c0de816e9a2b0abc2be4d13855609ec1684cf599ea18ea688c36f1031) (q (ReplayFast.packedGroup 6 0x37b41a1422b855608aa611c4fd0b11004e0098245184539b623e848701a6152a735c449079139a628f8ce294df097c0958a6e9ccf12ec6394ce38546338a732c2a70de632e2731c449078508ae0fc82770455397e335864d0cf619fc08086471cbe1954119866f1cc30d8c3064e5f9476193433d81030cc53976303845a9cab0dec3234e27888a2e0a5d2c1e117492a5e2f4861c8cef163c234466789aa135c348465b8cce11f423a84bb0cb619dc7138e55152d389e32d84070cf519de32d82db1b1219dc182830f16092a5e16c8a97060a2bfa54bc2db163d19de16d82d915c60c24576465b88fa11d425f865b0012012416c8a97013a19da54bc2db16212a3604a81929447058c4fc467796420c0c57a4673951a0c1c54b465b85b20b6c32d8d890cbf389c186831315c50b5e18289a48037006c16b465b88fa11d432d84bb1375196e23a847d05b6197c182865a8cbf11d423e82d90976269232dc4bb135908ce228866e83b32e0c33d82330cbe034433f867707e6113c21985850b12164c27a81d9088e19ac26a837708b6394430541d98c9a19dc33d83f308ea002424380730ce614cc71b8417144602cc32d81f9055609dc0ec42338cee0fcc23e8487046614fc2a58e5d088e19cc71b8b7f0bde188c2aa4e5d8cfe120c23a866b09d613545a44e5b88fa121c0698dc89cb30dbc3374d29888634a272bc45f0861395616e82df1ca7118421849ab861e0c144d54e518c32141a727c4f71c9b07142864b0195e2118c5804e4b88be2e0a71ac2ab05a5362623e847509791a861b783770d4134d62178dc699ab11bc69a47b581661ed2640c0f501b931ce71a899097270aa426b84390ad124d624c856d17f1245e01185da878b0f0c66a83c48b4f0ddc1b789348b4b053c234405d80563202000c08101c2017400085a70b4923ee4418d7d0d9908d611a877304b61dea479c8f3122e095447d49d182ca274259cc49f16c92b4626c84d70e2528de2238b930791267e16581ea930f0a2c0d142d7891e0b5a1e5c2b116ea362201fc01f0795000e001803e92f3261c0a1813b12f105fe0bf8c72820f006c083498b80f213f24c4c44706a526164c48305131525de51b8977133e04ec4c24a3795a205240a18a3695a3290c09e8a6a8bbf111c1e042d78bbe0b5a104ca4d167208245684a5795be295c09d8a80814b029416a4e4980ce079c0c9484d89b22132723c2af0af12d96220840d16c9355e15882991aad30de6988c3709d53916157859105a5390e12f855c8acf28ac2b34e3f819e361a715c6190c1538a67148e3f0d8138a67158e2917b70abc2c68bda9c83094416145ff8bfe18b271fc2bf0842107c6be845701a2034c35f86cb04b638f629f83d10bde336271dc36f0d8d138e271852b0afd33d665c852519e935fe091846f026929de21c8d7e947b04e453b497392e628f252dc11d1ab526364c6813d14b5298e0958a629c7310dc3d84e378ce6147c33f4e35951e0c1c54c4e3395820c1c5644e319ada0bc2717ce27137510b6217842d078902ae05580c89c5b04e40a3897e9c5710e43674e29886e1b126dfcc8902fe0d3a621cdbf1885389e57a83071621389624f82309c47101c3ec4e2182ca058c4f94bd9978a0bbc5ec849f0459387e4c6814314b5387624984970451386e080871a9c3310dc21a88249adb00bc6b6495f9406156a19cc95f06720224049895a94bb35c42994a3d947a297409e898e9b7f36fc4c1813f133928ce225834a92e728cc4c0813912e528ce0a38141146501960328014894b1274252488987e6204210ec21d1111385e21c8437105532b621c84370e250ec61d88cac9c2b202408286c29c271eb408286b69c2312d42c44d6b856235aa706c439086a20e26f5c1c1199d375e24d82ee9ba7007c1174d5b817e00c2520c2a105461f423cec40907e60ffc3ce421b8436356a39cc73904b61cea51aca35148204ec0a48982948329a409e899c946b290451a814312e9366e52789bb027a29e26bec45518a6220c3604d6d856200a40168d6c9887297c4c881431509074e5d6847b0735071e0e381d291132f1410f83c68dc72e2c6be829a83a7074c3718c431085074e444884f039e1bc20e3c1c703a5364623d846f0a6535e60958a6693b7276c0b48a3c8dbf102436f4c43837206f436b46df87fe1e020eccdd31b21074e62186df039a1b4a0e3c1d3038e07644204d658812156a355c25b0d5534fe13086fe988706ec0e086d08dc7070c0dc86e2956f0dd42874a3b855a34fa4f1cdeb0bb914ee2518d030a760d3a4aec38b1505244627d854a841b244410689149223148448847858a320a6a3b6c24504fd14661248c4284c71e143b688fe8403098c28c88830b0a161c25780d101a6318c067867b0cf225743dc8d6516b2152c70884730b06080407a827d023a333a100c51904c6220c33d867912ba359406885850b0e12bc069854b0a22033c5ac8e111b360804544495f8672257c043898c92bb146444185850b0e37cc14745c98b920224047895c8b93278c04089988a33098c15682d119920b4c0db824f0b0a161c29e84f5048a1ee440287e3025606842e4823a87732e0c1dc426380fe2adc6eb8d7911061f3c2c28587036212bc06880d31c1a1ee42a584730a320a6c159827d02461fd41318115147538466c38d369413) (ReplayFast.packedGroup 6 0x262c03385890326026c06e84bb048a2a8a2b3c14f0c960aec32b807901fe19120e6c14f01fe192a0c4c14f057e03b20a7c0d301a2197412d814f08fe12242a586750a7e07340858111150e030c0c48226839b11dc24485350cb22834570418985622b444b68b48829f19f4068865d04b6034c33a853f162e19c423f84890a960444085814f0cf210e41f981050312159c32286590a3a030c327822f0562194c0e680790b0a03e44cf8aac962f10f428f83ed0acd053e20980d10cba19d429f847f0912152c33e8ca9162e191422084670cea0a8c2c484f503be330c336814f0cd12c5e242847f00f2308a543c65d0cea19c433e847f08ee1224299854b04b614fc28f8ae081db03b43254465881a1192349cccd0ab51a161d38344897f043c08884bf055e0a6a25fc96d08fe11dc25f8b8b05562bdc1638685150e1a4c23b84890a6a14845a84a878c9e04540858a548d0b0aac342848508ee13b4521c10d0216294c53e8139155d279e5218a8702c6279a57bc10d02162bac0a2864e95d711fc23b84ba95a3121423b84ec941b148433e496f821e0444156829a92cf0abc5c540ed8cf2040c33040e981d2039407580ed12cd03a6074899b01c625ba074c0e901c2283250bc64b142703fc3304a11801a01f24b6c67d09ae194a4b5c07909fa161a4b4c96912d6285c1888a1092d70c1c1858a1292d325ac4b4830312d92a8e086810b146a193a4fcc365198d1bb656886e709aa1bb24f4c38106de1ac24e6c36f06ee1e424d5c5f10b95268e32f8e2f13560b5c4d1414f829e2ef44c6c2f9162d262617c835e819b03342c2498380ea0022429c5450a82122a3dac58f0b091c262228585019a161a0c4c52104ce159a0bcc17903120a6a012c04f004a0022066c4af0afa131406646f98826335a258c4c50962122a371c34f02522932351c443070611aa350c6330a951a7e028831e801300245b3469d801238fa34dc0091ad51a5e0048da48d2b00243714691801237620ccc00903311a3e0048d588cff00246c3467b801235ea0aec00902b919be0048d548cd7002469540bb801202ea333c00919d1198e00486f88cb700245f4456b801215aa245c0090915005600480148cab0bf423c831e8c9b027402445e599ce0d4417845a78e1220221e0c0db08310ca601182f0864f0c9c26b84d511210c9e48484d9112d0c961c9840d0781019614c8297044d0186004806100c90c8e191873b04ce1cda191c26d04e6214a16ec7b50f510246288809084670df42d341d983b208cc4f7832313d108ce193832915d5076659189f9064a2bda004c2dd001101b62cb85e48027077c28740098026002433d401383b2392c32d4009801239ec331400980da0024156823303ce0b3416e85890026196a243c5f107e6116a119c4870cf60b74119462984ee2f2a241c1e1173511d62c6858684673a1c326400985ba00241b084870cf6193432a823308ea19fc21c8e79172511d62c681d8869b271c09e8a7e8693042414d41458c520d240a2813914d10d26542813b14bd0b760368e7d0b110b6e2ee82d987e632fa0ecc06d0b0d04960e88cce814310e4007ccbf172500265c1800f0d1e002405084870cf601b41a4844b0d3a3a2c34f836f09ae2ccc03c84f70d2d003e0928d89001e0b6a092c0091d16002404a80a185ba0b641a681d9069d003e243837d0cf50026243867b0d423624241847509de2ca46c4806d16561404550800905b61a3c26c869a80130b645768009001e049452686670d220ca405089f0824b11d400481248ccf0024007816902ca27c455080a1814201ba328c16902c62a8a323cb23153e1404592448780da2f7a23eca4d1c5a263216fc43d072202cc67a4147828e04e44c142cf84f22e420e7c1cf022a2732036c06d06c2120c23e82cf0b6a0b7c694898b1caa19aa16fc48308ea13ac2218b82859f19ec72c806d859e01b432d848308fa0b7c4c58b7a85bf2e0c1f3865105be111c73f8e5e859f01b432d8b8308be19ec33181051cf6396c32341d9890611d474484ee80db0b3c32d806d0cde076424382af1b01121e6a7867b090611d427684871706110c22e86670a6638dc59a41d9859e16342c781d88cdf19bc2c7858d059e01b4241847509da19ec27a8dff1312199c32a867f1726394431e46678cce1a5426c86a293130b7416c89889a9f11540ec466f88ea11f45c18441088e12ec1c28b308ca3161473f8d4e80db01b4167c48308fa262a0ecc6470cf6040432680d301a239b40ec406d890611f4004800f09fa191c3288e6b00da0b3c3318e27020a19ea328c6470cde120c23e84fd0cb6194433d8b7b055a3a325bdc6470cc603fc7258e7f0c99194633f865b07ce13d421c845108b6182c30c8d9f0ca10b3e0aa848308ea002415681e1032a063c27582cf16f6049a747c58d05193a360f08cb09cd7112c5c142df85ba0b6416f83ab076239aa167c2af0b1a0b3a745c48308ea0b7416c8dff069a0d3c744c44b09d93a1e08086469d0b0a8c68442db85b60b646914e838852181422d4e818bd6116a73fc5851cfb03447364e7b82061932659c45b1966181a73cc409197d39de2c2824505a939d613b82d09cb7120c23e80d100f213f472d4e7389ee1652719ce33133932361018c8c865b0d941964e71838a333a2bdc58d0af539be666855c9bdb)))) (q (q (ReplayFast.packedGroup 6 0x2044151860301a21bcc417880306e60ae412d82c30ba6175c2ea8b610c32280c1a1883508260ba406083c70a3a2e22379c82701a21bcc15c88028de70a8c06888031a12096c3794af788263022508ca3110220a8c36587e105760344401825b0586175c30c893b16ae20ba487c25b1a81155631d863d140618645c38554859f0b3c41d464b8a42147c48742cf95461b2c3258a3107020b3c3e68a1109ae18f430c8ccb0f6d2a8e551883a94e30aec5384aa3902204143654a1197261f32167c439059e2d240f081551b5635dc50884f515ee18f2325c83b0d960e043f08a3101a2200c15e8aa3105e365403e84f700aa2d4c41a895309a6192c6e2850a96a720bc228838119fe182c57bc61915ed2a8e3f08827154613dc41744818902080a5a4c1e1171d2cd6135855c966705cc0be829a890311ec2408c22946328c441e4b25809a28d2518ca310e5d2bde4178aeb86e6143249dc37f06e624ea568cd57079528c651880ff0d9528c65188810955b0ab40aa8c25172128c65188ad115592b860ee87b695a328c4365844317be163c3da8d0509ea0d844178bfd0f9a0ab448f82d10b8a09146b44aad8d96209c5ef858f09ea2a8c3f08cc9105e179c3e64aa389aa0dec0e5855f0a160a2c1438b6a950f13dc5ff4a7185722302536cd9d16f20372532c48b0b11295e228882e948f1a1c34a4a31946220ea521c4510f2d1226154848894631cbc08086ca9457106c2164a17881209b438446a19ae21a82509c25d1af128462ee87f2892f0abc23a858d1a5a06c46148584803729a426184bd0922124c24a849714d629b45328a3109aa148428f801a941b096c21e8e688b5b14842d649f5994a390a4ecc2b50c91267e2578d37079607e46f4498b86d62d5a4bcc5c316d20ae44bc4983895e30ca4bcc1c1025636d24b7c5b507060ea24b3c393089215dc295865b8cb634bc2c34853893e0bba3b1c449021a15da2a1c5430b111a762c982008d331144730469186de116a347c5cf1cb91a3603a8014877f13a42db83bf18e91a2e224800c847704ac11d4689863603b22f0c5e10c591a0e222859108d11a0661f8e108cff0e0c623466f8986301a2d2c4430b4a119a2edc0bb002a0ba41e143a18052176a195c2f3064901b6195806d07410ea62c585b50b0e16142578389131613142c384cb090216142228cd71a5e15dc25b83dd07520e6a335c1c905460d9427b855e8ccf0aac319466584b6098412a87628ca33884328457d888a19842be85770566127c5ee85848cc30cf46eb40cd812a36ea006c00d0199196e00686648ca700344c14025801a0092258c00d0961193e0068852801300340044649801a1922030c00d00c1180e006869c877300341dc45af801a1a420ccc00d033115ae006868e895b003433f448b801a19ba242c00d095911de006866a8177003405d4111801a199a087c00d0c050436006865a821700342b540ed801a122a00ac015001b2bac088810b021a0a142d7810f0c660444085810d050a121423b82b105660034276868d0d32135c07645af82220434085828281db193c0768a428217042c088c0ed15ed042e327810b03a20442086c0ed0ca5042e32780ed021a042c07a8aeb199d0da621c840708a20da4659447f870616d20c4c441083103b623f8477021a042c330897912de1984242847f031203b40f284fd03ce11dc34086890d0613dc4b384ed0b5e1a2a4bcc09b0311198607682c9171503b607686608913135c32540ed81da0624242847f091201e406980d109fa3722325c36f08721652076c18901da00342c5864a827b25e45388a47027a26824b7c4bd0699136e1548cfb09b632da1a6c34d14a925b626b859492d710e465f8cb88c8b0ac431941899422062432281af142e0344069847f091237220c4c18908ee12145c582ad09da0b24162810d021625b452b864e8b5f135c5a945ad84ce338a2d1c44b0afd168608e8696848f091c14d41178ada3032001c1170b5a16bc2d185a100051c2621c85211456177234dc33b065e18da073c0e70e6d1a1e00380dc8cfb118c20d46518ca2276216bc30d05ad119622084648cf3103462044e3855a380a192c4410649123e22584e2820f123c08344d189c2134233acdd71c6119c60c08dbe8cdb0a944fa466984c2301219bc2b5066d19964298584819b0abc2c680cd08e9197621c87ba8caf0e5c1e146498b161c2225fc2b509d232ea088c4bf0222197425f8b8b055a195c03c800d0c91197625f896f0336071432e4111821e04444f046498c92077434344bf836e12fc34681db0d01197634381c90d05196655a813914fd194e4b784be8c97121423f896a831319144b381890cf2041433041898b6a259c66b84630b0a0f740c48a168acf03e414141cd81be0a120c4c47f091203440a7c54b0b09004627b85be801b062433e814f0c9609cc15f80110cea036c32e82b91426191403c8657001a19c421e851f0392338a006c485001a11041c98cf3188d00462b3814f0c960fec33e8273054611fc23b84890222004434d865303aa0b0c2e88659039a191232cc48508fe01e44c586570b1219b4332853d09ee0dac2144011971619f40a7864b04e60a8c15f8659056e283400886410b363504509865700f21912008c3cd0c960a8c242847f08ee00440858d09073e19a426980ff0c8a) (q (ReplayFast.packedGroup 6 0x1cac0b78cad1afa1c4c3aa86b4995b015c38e491f8efe1ab42f387868eab179c352470f8dea05bc22a870f11f61c4e23a81af1a2d1c3e37a805702021b1c367891f0d711bd603c816e8dcf18b42ad407780ee00522ccc32304d214da226c6191a3d084613b821082df16640b7844d00ae2e7c37387550d5e1e543a48a870f211b9e02b8b9f02021bd43738cad0e260aa437681bf044639cc387496d89ee06fc244474d93fe1772226c16f0b32115465d80db030e11343ed882b10461f1c15484f706de06fc4b6416f8b321d340b7401186ee114418c801082df015c5cf816f03eb331c38f416f80ae07d438e816f0e652e7e0f68d1682df05bc35241f581b6015c08086bf0d720af4130840919ea0abc2c68d1708ea16140db84f5036214f4600829b0b7207d45cf4cf580ae33a635c86cf0d321b1a3a6c74d0b32115406d8187089a1c7c530c7e50fba247c3de474d8b32036c0c3874c923f102434c477983ce2f520c3c2af0b1a351c23a8a3b0b0a30e40d88281030e391a3a6c59901b604bc22a844d14c2273467487790f36247c3a64ce9939a1c742af84f70e5529862788ce908120ddc26a8cf3037e1a643ff8a610f6533ce3e4850d0f4933a640388330fa232de1bb891f857a114418c877b89ee1dea24cc5dd09ee32dc31a444d81b21a3415681e7123e017c5ea811d031e25d40c98299099a11bc24c822f14ce03142264ccd99fe2a067158e4c94d707142874a61825609745358a8105962982663c1010d7532fe70d86a6997710cc65d4cad88660034656450d838a143265dc00d1c2d32de30888f0996714c40628de29937135426c874c8dfb10dc37e4c5b8b1a28ea169c09f05a525e612b897892ff14144bf4b5b870238ea111c38116b50856111821495870ac45614b5781822d5a16fc3ef05bd303614f8c0c842307845ae4017972205540f082ad0421000600b80008dcf015c37345998b32316c08187288b330ddc2cc4c7f86de203262dc59915c30dbc1bb892e8af310dc3ed44cd82ae056418f41978b0a15042a28587056a017c19b8ae10af2359c22484cd18f2368c10b819680bf018c02f84768ed3148428f87688b331664081872b0e521c7c06d872304b60aec18c8451039213dc4fc85bf0be60a2c2cd8d408abf0aa40df855e8b33202c2cc84370fae203422884090bd7116c27b85ea8b331d443bf84f70b311dee0a981bf0b7d16663bf84510efa0c6421b835d0b32182c22d84070ef5316615c82bb1189312e6f284bc98830dbc2864a3d947a293217bc02305ed0d9e707836694ff310427e4141828229fa565c5851596161a568c2ad05a236545684a3d947a2a82620c1591b19052e0f08155055a052a26fc57309be327a619c3931cc530a62488e0694cf2f24533422589d216dc112819297ab034c06d828105992cbe1c980470787008c00f83c294cf2cbc27e46fd8fca17743e9444d8b1a16242268bd483230cfc0c9414b974a1bf40c8413f94ce387c0a5813e984b11bc62d404982aa01240108db69847369c1f24b2b95422ca44bfc501165525d664d8192828f00dc667814712e904fe09f897e981b0a9c40a4c0589822bb25bec2b116f910ae2158d4c97ff0f742c246ef85720aec377467585de127c33a464f8b02193a1ccc5310731193e268864e97e7101c4104be9887220525eec435101d2ece2178a32973734943184b8b82aa278237ec0270df92e2615186ce970734f43644b5b86de0ddc3874b2f82b20652533c99914ce050454146ab8d561ab2586c2731a7d2b2e2a086170406368c32748f188a227e230bc46f08e611c41018bf2896716244f084b30c2d1d86265805580aa0c7a332c7610cca23c23b0c66504e6099c3b048f18ee209b4478486184c22182561c2991a91138627384e101d92a8e10b89e094f70a0c11649a18caa10c2347cac313420c1c56545df9a5e13421ccc2e70bbd002e0058399193d185606c84ac846f04ac11b450d8872114427b845b1c5614322e7c26b13fd0d9e331829a80af036c53d80d300f611dc22a88fb1722078415681550d1e040439583711c360a0410d8b5b031e134c02b80690e5210dc1b385cf0c2a332a347c45511f62e440f082ad02aa38a435286c708121144140821b16b6134c0c7805700d21b141b1868f1a4d29ee53d80d31af929ee06d812f161a034c35d86b70d7e1a9413a812b08120714551858507ba29ea551cb8315452c3606d80d3025e0ab40808e1b0e3e1c8c0e1812b165e0a045c182d30b0e29fc63f8c5916192e0e16584c114bd2cbe06981011c36036c391825f15471304534424184822eca4a8c89f0b1a0a3a49dc4c1165d24ae3ce89510f41227e55186cb170603441478b89113e24ac3e6880312760ae412d89370bae18642c58d5292571b2c5c18aa3051e2e2444f80d11256162c2da85850b0e335c3408ca91ade12bc70480f70afa399a5c4caa313b20a3a5c1c81101fe1cba5bdc58b051917ae2f589f896d713dc6004b678a2e02bc1cd4ae189ca137c0764ab989ee27e244fc1d7113d21260ee81d710910a3e1478ae10d95227e0ef889e851f0a3c41e4a1188e6312a379c4430861192e231834e859f03e416a428f859e28c4379828f0b1e346c6f98ca90c962ae2147c2cf14621bcc5ef828f0f691bce1678a310de628425abc41316a70ba41e346f38d96) (ReplayFast.packedGroup 6 0x207a314c2bf033d12f6132885c833b01845684187833a125c0c3819c895309dc0fc8e1d097a305425486288b3b0fdc655419d833a204a0c3c0790692036c0c34289851216723aec3fb125506763e78079033a07546d787e310620aec13989751a8116ee1b58988833b01e40ea8daf0b7635cc0ce80d30eb906766b98867126e17540ce8a0311da230c29f892911ad06762e88b6903391d763ae8799133e1dda2ddc1d5057e03443ae879905762dac2dd85d70e820b0a494c3f70ab506760ea815316d60674494812b10fd137626e815e970332442a14ad1869e0d441748acb863a0052247c48f089613e427d856b021a0e542d1823d079127f61338d508f2b095c4bc8794833f067c414499f82a613dc0d185bb0bae243a4bac4f712e9067e0cf8812838325e412b81c10f2b17442b1479380f21e462c98bb08e9310fc66e419f80f20cb43f182bb03920344402883106ca13dc3dc812b1c9a184c30f8b690b36067c145890e8c372f2c30d85888e1f099c49b45f395720a7c2f9859b0d5f099c6a040b9817202fc00a4597881e0e4c387458383b6072442844c5845a15b46a544938986124c25e432d8e620cb42c18597098a1abc06c810b17be1ed42c7879509ea15143c88c0317fa1d24664899e898b165c2c780db0f262b2c6ca80d917be1ed46b38545098a267c65684d513f9267e6b384c501b6267a3c9c7930e652b2e6fd8df3156f0aac53dc28105a9267e1568ad115951e4e1c485908ed30fac6d445978e52165c22083891a09165e085858f051e1cb421d872d0e662f7c3da851f09aa13d429e82190c76165c5018b8119f2093c16a82d1036e0a741558cc317051646222859108d5160e2c1832d0e6232d43b4874902162f7c3da858f09e21e542a08bb509ae1e4c28f8b5509e614cc1558471195e359a3b4c10b09e2267c0f28c9b0b1e32c45da82ab09e61da4399499f8216326c2788bdf0f6a163c69b8471133d1da63b48b54933f06345a54583865a1cc465a832d0e6201e45ef87b50b1e12bc64881b1026e34dc2a584711cee0914333809b0246160c51a871a8aaf044463880a68a6f114c1a18ba719ed0cb639487250e620cb42ab89d90e6614dc1518d090c7a186426a86a519961c6a48fc25b19c51df63b085888aaf1cc41968079123e0a8c21f84d51a1218ec31e86411406178c30c859b133e0d943358cdb0ea60b841718ab70efa1d6416084f50b1214f42ad855707ee14741928a7a933f0a8c3ab8d4104e21cf248fc9d90e651d0e72687428efb0dd4283432d8e62267c698832d0e8a247c3be432d8e5234c41518d090c7a178c26a843f195a0cb4395499f8e6201e46988d3d0efa1d143a88d2d00f21d444cf877e9a7b1ca43988d3100f21c7c335872a9a630ea4399491f8ac2247a696c1c9037e1d12693c5870b0a32442578d370a960f5c6974cf3856619224cfc3651b9519ee3c7803b0e85065e2c385851b8219ec0cb899e96df078c5b744e583f208ba249c2b509ca124c2bf4cf195da2c8418989b299d3077c39d453786ca0dec3584323864609ac29b46a999d21d440ef86a899d307240e586ac998f07240e2873a995b1a9402c871c95c3076c3534a7b80f21d6a512c75507462892536c18114f51d56536858d074605bc37e875494db29b41d1875494db0e8c0b7882710561ec403c83f50fb629ac41144998932057a535c36f0a1929862e3812c944b040c40547098a7e1c22345c3a30206208c40583a302de209c1fa844f0d161fb470b882b1a321a4631f85f10d211a2e1d1816f08aa16343458409082e032c51287ed01662092518c45b0bf317e467b49758ba22da460046fd94760d2212ec1f704b90e8e08183a28deb01f40ab86451ad117d613b8c5e8747040421b816f08aa0e8c2fa8ae111f6204403c844f07ea1f5c2f5880c8beb17d41fa816f069233a41fa844f02de0d2421b807914c20ddc22d860b0c321bd430684d914d61eea37accf30fa117d6204816f06921bd441e44998362349a1a4c2af08ea351c0d8834887470e8c0b7843708aa23ec4088079089e0fd440687d706c617aa1d1c16f0746126437e86cb0d66113c53685f48dfb10dc0f38d1700f21bf422783f519e2113c30286070c22170c5b089750fca2ae4419497586ee0fd46848287051219a43ff87d50a1a1eaa37ec7e1105e1edc41e840906c6143224cc2ad086e126436586bd0d7e113c1fa81f706ee116c06e8605015a170c5f88cc704ba1ada24cc43703ce345c03c8499089e0fd467886050c0e18445b086fd15721fbc7058832893310dc3f987e1105e126441e43a382de0e8c64b82770422079c6a38a310d66113c2fac437198e1adc1bb8cad08b50e8e21b816f12ea1b2c35e844f07ea0ddc22d86070bea2d841d18e0b0d921a2c3674975855a11540f38d17059a01e403a80d70b5e0914088858914ce11bc4ba80211a570e14053425d857a0972694c17300c9349e6f485889897310c2618c4a9a3f07e42978cf5045d33ee6d18d430b26359a67ac0c50b5d32ee158863302ae04742d74cad84ea32b21d1c523074532b63048a030c1618647268b851ac9259e0ad863284bb097411b46f5905e1a643e6416f82de1bd4394416f8dea05bc03c875582021b12387c4491a62259a37ac6f50e1e05bc656872b0eaa179c22a88fb0e261cca3aac70f0dea))) (q (ReplayFast.packedGroup 6 0x34c0688791176201d40678199017206542498111023a1314127856f089e0fcc119857309ee167c3088429157214fc3fe459f8c0a184c22d8e4d1c7115ce3ff87b30a7e25e466c456f905e209c3db845106de13dc55c8a971c99124e0e4825d089e0fcc1bb87c90f8e0dbc21b85ea86ef0fcc150c44f09c20a841bb8822832b0d9403a81990086033c22a82bf0f220acc068812f01a6112c03085730ade13a408e8dfd032a124c04f84151b360bfc590456f86ca034c15f8573019e018403a819901a20aec0e4856f04ba113c15087c90f8213dc145c25b0a7e10a42e886051a82116c14584230b7d0a8622782a109c21ffc29f890f0ba217642f785f107a2108422d425d857620bc401825d0f9915ce1f98407103915be02183610a8307ac053436586ca12fe0b78a250e5212f4397843706ee113c22d86050c222ae4395436586ca12fc25e81030e560d541b784f709c21c742748dfd0e5a333438d44e189ee0dbc0e482bb099b054c5b585bf0b7a108c65e44bf86ca0aec15f80db02ae072408187230e56097438e448d9baa123418e80c508ed0d9615f84550b26161c2c284af06ca040c39981c919220efc2a581f9079512f620483f30e5d0d9615f84550b2612840e4836502060efa246c44b0919128603382b10b0a161c25784890a8213846b38a6708e2056404f8b7d05ea31d21ffc3f307fe20d224cc36308b5055e2db852f044a036c1418156844b13a40338225013e065c63a415780ce13a42db8d4b03f6047425f815708ed12362978dfd072608f431044899baa0c6c6b343bf8e3a087c395436582061cca1aac44f148509a608282690d750d4629f8b1684d3041415f8c531c5209a402b889f089e1b1c1f980d10d7e0b161b7829389ee14fc741426998a60aec15f81c701a21b1c35c86bf04bb0a844cf421f89ee12220e6c36f0e29067e08484990535061e11f8245058e0a6c0d88588830b07dc15e829306a905de29085590c4618942f78b6113c504f622385da80e71fd409e807303ce00cc04b809f0f7205dc0b587ce82ef22b44a7811502ee0dac4a24177949a340c3714175979211bc5d0413d90261fd409e8033107d04f64fe826903c601cc09e82bb0fc504f614f81b71cca0b0c2e885c302ea06dc16185d103c61cc4068813c82eb027c04d81e30fc61ee441b844704ba201406b8b81033a13840c281770302130c14d8247047e28d209ec7e30f7225e44024123869e2f3c1738688821f08a44dd4073839a026c019807303ce01e4278894b0246043c64a8bd112ed048e443884b10f2214443f84f706ca157a087c263043e04cc237812280e700cc0ba8d4300e6078c2618133036e067c0878d990136073428c8581166604f20bac07303c605d409b81ad0b1105d604d81cd033e01cc01981b703c6043c16280db030e28d46378b330a3216246248e3302e90b160f1809b025e28d459980ad0a3212020e6c2c503ce0732162c1cd05960b14137c5850b0e06c43c2426980f207aa131cad5028729f40a189c0843f294c56a81491381043e10f810e845333c418783151349087e44384d510f1076601682f280e7067c06f80730066252c0c38593050a2b7a0c3c187097a21c2039c073039b07340cf40738066067c61280df00e5061e134826f11fd05d64a288d7127224b4335893c821f221c438885d10f2214415d82a304ca1d22039c59304c6306c56e4033830e01cc747818700e60ad403384e916de16dc31480df0066064c0878cbb043e230c3a081d8821f061c0398033097e05642db82b500ce13a45b781930942043c08684c30c52037c13188c3050a2a12087cd250a72299c28885888067061c03984e90896019c2db862901be058403f8493021e37f404f809b18ea065c0fd8283043e30ec06d84170eba2ef40ba8b3b1642293c58889bb091a00ca0fdcd4b1a522a8a0cbc0a90b3d043e0c380730c52037c15a806709d22dbc22585b7050a065c04f809b01d231d41a883b50636349427e810f0b11065e065809f077d01ce03c818718b601ca0bac98101c22802031c0631abd01ce039819710cd01ce31480df0e82230c0ba828300e607660978a591b2e20120bac07310ce061c15a81f90c6632ec0ab8175045e15b40c980630b5d05d60c38867197601cc0ba819300c6194a0bac187056a219c65d863302ae347c06d8b8109be035c1cd40738c52037c0c3886702ea01cc2978dfd14da0326062865280e7025c0ba812f0c52037c141818710ce03242b7849300e605cc551407381be1314039801f03b103264338187019204740b989e103f61a32064c62901be061c43382b51b6608a411680c9003e018c56185730926076651a87b882eb061c433862901be0ad40fc86331976035c06d8da302ea055c0bb86631a3e105c3ae84cd045e08a46b6801f187609142c484fd013e130c0ec8d9b10f113362b784cd0779065e0cb818681db12bc07648c38b0623440e288708ebb037c3ae4867830e316c03c8813105218a406f82630fc61fd443381c905760a7c16148678bae18646698830832b064c0ca811d02ae0662314c8670c52061c146858d1025219e0c38c5b033d1dde0f38c608c53230c3148187056a13a40338b6f1ae616dc28e88670e62201441887e309ee0724069883b0a7e1ddc2ac8e6f0c4635045b4898691870344398477787ee) (q (ReplayFast.packedGroup 6 0x16e0ca845500b607ec0b78075019e066402181bd0fd22ec42c6826903ce0444695426981a2034c3f78269121223e465b889684d30dbc228843912da22442408892847706fc5b541bd82de07ec03a81990086033c06880d3177a016c0ca80610fd22f6c0de81e7055a029c166836101f208ec1348913120a217c0e280b484d313dc228843904d20fcc22d850d0c0a0d9442a426990b62404203850c847723d4485823b10ad089604f853a82df07ec02d8293044a05bc1aa82690b1a1bf21aac16f08721a2c3b383550ed61d944e6848189ee23c41f98e80844b016c1498bdb0e421fbc3fb836f0812089220ec2ad0ef1105e23d8e04837b2f6c0de4371888e28ac6c2429380b606543f4423b87e608ea0fdc29303f6016c0ca87e9055a0d9e0688349819e364c5db829b06ce1202149c1fb00b606543f484970379028622787bf0fee0fcc1c080a0837b06f43df422b8a36080a112c50d0f5107ee02d8158837b1fdc4b687ee831f05146358c4282b31c8408086bc80b7065422a805b031e0344069812f00ea066405c804302b20aac13d8b8f1a8e03f404b809f03ce0f9c0cf829b177a084c08f802f042e07ec69d8415146e385c278823304c6348c451844f08b606f4490892712da22620dec53f0379084e1168d5b076a38920fdc455023e00bc10b8d3b082a28dc1198d23108a21cc4b6887682b301d40cc80430172033c068812f01a611540fd82b1022204740ac8225098a03e410f88890d1107ee06880d311121b8a0cfcd6303622d642c4418f80b6034c0cf827b01a22e3c6898d47036e25440c78e2907e607ec11d870118821c0a0fdc3f3089e1b5436c86270525063e68980d104f6351c4a883f3031e10e432e823b100d063e1f9844f0702063c0fd845b0c161864727419f833e065402d82131c52034c44f844f0e0a0dbc27b83f308b62a0436b42138426034c44f844f08aa0fcc1128dfd09a60e0440681cb09ee15cc30e850a844b0ac42c981588427034c44f844f01a2084c37f87050e0e14fc1b785be84270fcc227880f101a0e043fc84f719fe14fc1b88604837b097c2cf419f80b6067c0f68b8e833f016c0ca80d3113e03440abc3f30dc5016e0ca81bd033e0ac402f81571476079c2c68c97059a016c25e8212843f30742fc858884271cac38d8a6b0e65016e06e80af01e2093c3438a3b0b1a11543aa80670426111c2188a2b1916392411e833117460f9c269851d031e016c2c4853d0ab218ac30c84f706de141a109c79d1c1a063c0fd8a6b100e08ec41e41fb831e114422a87b70f560bfc149418f8ffe20bc11d87b282af067c02f815706aa1dfc3c183f309ee0dbc2b9861d1c9a1cea0abc19f00be0ac422a840902b2164c51285b7089613a4033852d0a5e0ef469d84170636055c0fc8cbb0916064c259809b0d11055e0cf805f0562056451284550b2616dc297806709d2089420b812f050607ec2f480e9013a0dbc317405f80ea05bc06d84a100be055c23b8bdb025e079c03184e70c9e34ec2c48c9100c605bc27384b1023a0ac40c7829904263754062833100b608ba109c4550a6608bc0cb801f0f3e10747178d9b0f5d067e03a8213043e12241558349033e07e413b8667192e2e0425485af1c02186c0a8815f099e06dc04b809b013e13242a3830108e22eac67a812304560eec62f89a302261e243c784db0e8d12261098724843f084c0b7821f17b60b96395871d12da1cca10fc0db02de1dfc3a2877108a234b415e84f706de087c5b5848d0b7a1b7c2b9421380ea084c51282e505562f6c0cf81f904ee199c64b85af1ba2380430d815f013e13242388097179e2eaa0cfc0750d0e067c32986971bbd0b961098a2500ea122431482b305ca37f426e86328913084c51280750c520acc22582e503f22e0406b8dd114710b9622582b30d0e36146ba8694842701d40b780d908ee018424482ab05ca111c6ea8393018a0ba46e883c9042e084c018809b05990b960b78bdb01b6102437a845109ee0dbc2b985bd0c3a0b944b681bf0bd6201a37ac82d0f9220cc3ff87b30a3e27d45c9448981b605bc22a86f5091a164c24446f58dbe1b8e40687c30ff213360df84f706de114415e84cc8d4315cc2de46899b361eb20abc45502ae05ba2f4c86b038a17a20abc1570b261282244c5870b0a12244c146298c522052317c7f90506284c3d64629901a25b43e1423b8a7e097c11d86218c5e156a1dfc25f0ab508ae1d883ab045506f66be81bd00ae1bd20decb9f037a1b3c35c896d0d8d06f608087330e3a06f41df45f9898630ba1b8c371085105662c385851a6e12bc0ac86a08bd70af45b545e990d636f448c421f8f0e087c3a24579900e1ffc10f87c08ae717c42f48b5f08b50b963d2836f1c990a2e3678b930d7106560ca87d3032a0aec17280d301a21fbc3f987e703920dbc22884f707e60a2a172c19505c90d4612d835085cb040c390426992120e8c3b7419584d20654172857301a215e43ed87d504b6034c3f087dd089e0fcc29f83630bb7116c2cfc95f0c1115ce1728a250e3d0b962b980d10faa1f7412d845101a61f8403a81990a7e010c2cf836f05ca1f7c2dfc5f919fd0b9629782e505d21f6434080f9098238ca2cfc2bf08aa1e422b9c1030e3d15be20483f30eb5124e648876114710d9630885ba832b09a415f845506ca) (ReplayFast.packedGroup 6 0x6ec12e416f82a6034c0abc0790fc1054e03c81bd00b603440a9815702de125c70b8233044b113c16d880682df1f041bb87f882af054c03c80d10fa9054e03c81bd00b603441128153092e385c00883f302de20ca0a9c15302ad089603c805b044a125c00887e4844b054c3eb41bd889e01d40cc8043001a02ec03c805b019e02fc03082e9006206f421c8225014e0d8416d41bd837a01e406887d5089e201c3e087ff17b60fcc27087f8837b01e402d801101a201e402d8153089e06f40ab849710662fcc410852d04aa14fc27b89290ae618b20dec7e517b61f5a0a9c29f02a61ef43e483f30a7e243c27b836f085217420cacce50ba1054e15c853f14c21c3a0a0ccbd0b95028644f8497051d003e2918194801b003c05087cb001a2094364882d036a179c24b88388143034c068800f001a38641ff8141092e0a3c11980a08283034c0c580d10282227c29f82331461047e22d89ab047100461f9811e801f003c03c80d301a2003441287cb0fbe20044168011101e125c41c83ff0d31003e03c80d301a2003470c818b001e1f8440188270f9a20bc1b180111022125c41e83ff0c19004615e815303760042007c18b00b603441f4800f054206f440687ff092e047c41942a181a2202c3fe8497023e20aa007c3e9001e06f43e482a10fb906f61f483630632116c30286110bde0d745c28b7e801f016c15f87c7001e17642f8823308b5003e15287db10161ff40dd82510ac50036007843508b238343e5800d1c52125c0da400d886a383420f8433084620b403c800d037a2f7415d877a81870dbc37b400f8186034c1fe86c9106a06d4227849710720fcc3e58381001d0ff606980c307fe034c06883fd051e2d6c050428b8d721aec35f81bf057a3002050c44f017e116c30286070bde2d845bf828b014225ac29f880687fb02fc5ed82c5113e113c0a0853f16fe18042fd85cd0c1204b422d83810d810b1635e81050fd109a640a81050d9d065612a891c82df113c162411f84aa1c22061c16f00f2016c069819501a2125c03a80cf0332018402180c3105a1f2c4b688388187062c06187d10f921f3465c84f706de0fa413440c38316047c65c86350c7e2da42f880c308aa0d8405381b70af20af40dc82fe823f054c0c58833107a201c27b81bf06de0fa415e811e832b01e402d80d3092e06521f8c589192232320cac18b0fca1f7c0ca87e107d225aa0b7c07901a2034c1ff816f0dc61f5a0b7c18b07fe016c14f816f05760724133852d05862f9422d418b889e295a0b7c7bd0fba1f540ca84510572116c5f2870e823f1a840d1405f8392017a061c45b07fa0fa440e40bf823e10dc05f80c3144a1ca2061c0bf023e10e406183651c5204045ed87328187081405f805b00f235f205fc20500b6047c1b28e29020a10dc05f8e191c2e15ec40540bf81a60d9408f84570872108420f845502de02fc13d8d1301a2254406187bb100e097c71e40c3818614bc0c5853b071a12f451b40bf86ca02fa0b7c11f06ca38a40828e0d17b62f7208fc16f023e0d946be411f823e0d9610282d980f2016a0dac105101d05063fc81050d7d047e102805b02de02fe22a80d30c0603440f98e13091602fc2c98d990b0e35bc0c681410042131205fc0d10916384c0f98603017e034c44f81b501f203d408f897307e2385208fcbbd0946047c69d82d71c2906d624581f3036a312a0e6c511122105be102805b00f208140b7805b055637ec2c681cd03a3040436786c70d6e1ae40e8836f06c907364f4871d197e1ccc0e8836482df08140e6805b171e33f4102805b01a2034c0d7858916b61584147816f089e0b645c9416f8a7a0a3c22783f30a8a0e043d2816f0f81151637086d10dd2097c1b785da839b09ec155820500b6034c1688b8f19fa25440688d470f7606bc2c4853d07e6113c40381cd02dd14ee061852f1b1d14b61be8d108a370e9c11e450d938e2b740a48a54897b0ed425e42b387e6191a0dac2b300f6122c6f881f30d2e06d4010852d0459142e1f88b208a0f07540e886d6839b0e040e644dd89f615142c444db9ade13b2262c65914a912f625183b704590b5e717865f05ae26b2259cd35079112c61858b10894300846e94141938e050455a429985320a5c700437180f606a43198a4681e303c41b8448d95522cf42808b3a836b0a640fe856b0369122e0d98bb9026912261c98df8889b10e43994407855639d21d1c7cd107a25b44174365972a2e4a00ac043002906e60a981b91a010d5602580a68527019c0c941f587e60a3a05cc0b901f906f621a87de832b0dbc3ee405f83aa1ef202dc05f037a065402d81f51162034c45b80d1115e14fc1f988b508a22ec41b7858d117210e422d86050bde167445942698ae618fa0fac7d7171e079c067827b01a60aac0688455033e125c04b809b013e2ef410f80750d1a0a6c05c80fd07ce084c2518217082a28dc1198d2311a6222c46a869911b106f602d819500be1f4c3eb8d1301a6254413d80d11a8e113c35d87e50f4e1f541c083f30a7e10e40b7c25f0bb5017e02d8195037a1f4c02f816f0eaa1c7a02fc7d717b60aac0fa81e700be325c166824f0ade1f943ee87e10faa10e4228836f0a7e176a0fac1f50e3d07ee226863c83eb2f6c3de87e50fba10245c9843908a21a420dec05b03e905be3a883a31191))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec0dd422b8466016c10282db045608dc20e87a30f2e0da43c6422b8466015c16d82e507021134147844f0456016a172c2db00b608cc35a80570d660acc65f42db80b6081411982ad01420d9a16cc3f300221b54159cd190a42173a119c00d04650a960e581d703ba2102150c761086102ce059880e84bb05c41af423785b2097411b8439089e028416d837d0f15097611b8439089e0dbc16d423782b602841f9844f00f21d7c3cd84f706de15cc30e874282b70fcc05081bd17b601e438f844f0e4a1cac1b784f702b60822119c2e50e3d06f603c80a1037a12fc38f422b85b61cca101c27d01f9062e26f857e81430b640c5800d0142080c115823305b201e40c5800d0142080c0f381f704aa097468c80110c6a170c15082bd046d0a8606987b684bb1eec0e2812b098204bc52f423385b201e40c5800d0142080c3f287d50a42346412a863b1406388c2ae422b8ffe201c1b487fa80a70fcc29f859f00a5062e0068c5b0141050672687ac825b0a8c66f40a180f208ac11980a1101620343eb843708a2034c24088108143034c068822b046601e416c80a1031604b441785f30fc104b61338437053e04b40e48563090e1762096c7d50a7e0fcc0a0812c84570c84050c0a10ac211543c94083887a020a0cec447033908a622985ba844b0aac2544053886e014a111c48b025d06e615e81b884430f9c1144209853e1aba101c2ad0eed071e102805a816302c411541bd81be28920d9c58b0af902861b282d90142202c03c829f0fb6034c0c58827104608cc35783f309ee056e2b985d881430b640ad8c0d102a01e441987e508a20dbc27b81c901a6034441e8807014217641f9857282b70b6400684e900ce112c15a8b6f0b6e06cc06980d1025e01d45de80cf033202ec56882e90086027c0ad84c101f2310c3d587af04aa38ca0d9cc791a4a034c06884fd178616220c2c5dd0d79054e3288a4c827f04fc4ed816713a104fe5288a23155504361358115148a325456c40c185fe0b6a045c2a5022a022a050c2b91c81022e129808a8107149465c85f7074901be17480311a06328c6fa405388a21262006c06f02a6003402d8053092e385c06980a101a211541c582230106113c11283f305b614fc12a895512ae1f940c287d08107054c029806f092e034c050800d08aa0e2c11180d100b604fc70b807101ee03e42e482550449003603780cf02a6034c0508053001a01c40688497017e1154301838b04460304041813f067203dc07a810d127504fe05f81ba810737cc16481af03522fbc2c4406f81a6054c050808300de014c0a9822308aa0e2c0f781c70695043606886031ade008c5fc83c681070884069800d00a61124041810d02a6014c22a838b044601bc050858901a235bc5cc850b1c2904363b08431072e0e5425682ed0ad5020e006815300de014c22a838b044602fc03d80bb18660f1c050852b0a4e15ac2c38589126a07cc159406f82a6014c00680f9021a03dc22a8387017e088c278859305422cdc2c3807b0dda0c9c704876101060ec4037802704110436086805b08aa054c029800d070e03e405f822303de071c541813f02520ed41db8a09149904fe006840f08aa02fc0a98053070e02840388223021a07bc0e381b3060204fa0d9c0f9150603dc2c48c3f01a20ce454a88f305f22f82086c00d01f2103c07b805302a604340d98587095e13e43b184ef01a235ba0d9c00d02a6014c07b80f9021a088c03d844908aa0e1c2c081b3074e10c418f8471098e2e640f98b2a836700342078bbd00a6054c111813f881e03446b78202821b088c22a83870b1206cc704813f1c25014e02980cf01a2125c069800d02a602fc22a810d037a10bc12e860317f6254c0ba858916b2136a12ec42f01820ba41e381a5071a371a086c00d088e054c22a80f3021a362c6ca843107620e9c1c68a36821b014c07980f9001a03dc0698bbd02a602840688497088e02fc22a8603071a0ba40868b591ade2fe427684b2821b11541c68b5b017e16240d981af027e13043dd8d2310c6004442a405381a6014c1c0810c80a70974029815308aa0a860f781c7071a164c553425d817e014c0a9800d08aa0a846cc82b704b90a8605f8053021a054c050844f001a11541f3807b1b3202ec1ae82a10c090d7622d810517d10d2e1f98a9e821b054c5ad810c82b7369c5d7410d82b6043405f8053056e054c28c8db082b7043405f8053056e00341a580d10a3235bc14d8bf902b602ec5a98198869702fc0a980a100a60434714844f001a0f9c22d807b0c0a02ec150c5ef0a7a111c068819907a235bc174838f17f20f2212ec447019e14640de8c17053610bc0ad80bb03320ba41e38de7071a0d2a110c0bf056e11542c9826e821b014c110858480a7054c5ad8153021a0c0400680bf08aa034428c8de91ade09742238d8b00fa0ee425780530b0d097606784550c0603041748203037a0f1c21783950ad6161c2b6838d1465080e22a80f71c2a0e345cc8d22821b00340a980bf08aa04320dec44708620c7409e410d8b0a162406880cf021a01f4648820300a504362c28589088e180c27d84f901820ba4086848f079215d41c68bb2837738a422786bd05b61b3a061c381018505be29f892880a70c746ca80531816254a0a9c15301a603440b781bb092e0e8a0ddc7cd1022) (q (ReplayFast.packedGroup 6 0x99c0f08ca318d6048464a8d0304c635fc0d3815d15be28b41058b5482bb0b24123411383ca09f4219815d055607940f0811302fe009c636846f04de01ac4b382bd071e04d426b8c6504c5044e219815d055607842518113036e06a410a829b042e09bc15e838f09ae0aa40b682b3069e37d41b0828b087a07ec2b4415d9a1a0784252849d086628442118dcd1bba057433385890a962d641ee80e906c910ce1558d0e8853163402d442388de376a210c4d709aa22321c3c6ed1a160e1c26c8362883f135c36e421993fe086220eca0701c2264a207c08113e510264b1808913690ffe0f880330b250ff64bf8b2b0a062d1a1fac2b100c6047464e8a5a87e7083455943f185463372036c43b00d90fae1c1819c87d30e4c22285970cb50036006858280e700340394033801a00ca196c00d06590836006820c87a300344a543cf801a370a1dfc00d0e810ee60068d72874b00343a543a3801a223a1c7c00d107d0e2e0068946870f00343884381801a25221bec00d10750de6006889486ef0034483436f801a1bea1b4c00d12290d9e00687a086cb00343984363801a1baa1aec00d11350d2e00688ac869300344544327801a229a17fc00d11410b9600688aa85b7003442542d9801a21c2162c00d110d0af600687ce856f003440942b5801a207a159c00d10510a2e006883684fb0034366426f801a1ee2134c00d10f1099e00686da848300344a74239801a20c211bc00d0e3108ce00688e4845700344684221801a1e62108c00d121908260068902840b003446b4201801a22920ffc3011ade2e645828463162107f602081fc80f701ec2d741fd970628ba0c4c46d031211aa0fac283159d07461e7853d071e0a842c441c785f20dac58441bd977a2c0a0ddc53f07da33dc2ff83be836b01e46b0418b8f4a01643d84185801a20120b3c45307220fac17c83ce82b700343f1414b836e279c0b28167139d050603c800d00661e4209ec07911b5030e00680c300661e4a08fc00d0fe9030e061816101a201e40cf80cf023e25bc15b411f8536383c1f8410f81a204f2061c00d028220ec0a0811f018601e408788ef129a040c4a1410f823e050403c80d114e21f840e482670b5a399421f8835021e209a0a0c141023e030c068807918b2099c14f88070fca14fc0fb890f0b8e08e20a0c0c30f26047c061814109e601e4068814a82b31f2c1a887c082971484133821f04fa2b620a0c0790a42099c57b838302960aec0a0414b8fb21f6c1fb89ff1d0905060e4820916e6175c26a86191046262c40b411f81861fdc3f9800d023e1fd209ec0bb0405047e06880790fce1f4c3f783510cd61fc43f6810f87062bda061c0c3020b003415a86490065040e4c58d830411030e3df800d006611fc0614101801a25bc01940c3801a00cc37c800d0066335c2da858b03660d843e587c50a46030c17187c681872c045cd8afe8183030459f8ad90aa22d3a060c54d1682154c56d40bf821e0884678831115e9028605088850a422162050c51f0a46217a02dc00d0401015e006869c80a7135c26a889c802305541568ba5053601a40ff84ac801b00340608455020202fc02d8b7500f22de40fe80570142040405f800d00b601e402b8b790182227c0618011020a1b1435f86c704b6014a080c00d0182016c03c82c4818705546ce844b09d22df424240a18b26366448885868023202c3fc880d0f5a097c029400d8182003408180df1afa01e43eb880d09ee31fc22884090ae618740a0400d80220814060800d0142056c03c872f0e3e036c33280c3053e0aec6a081c90e461cac2e885d703ee0dbc2e18619170e08e2061c0c1001a0284392400d818235f406880d3113e0fcc006810504ce1afc0fb82b90a7e188411c400d818235f4069889f07e6113c0678011001a0ad406882050ff207dc29f8255018604042248337023e16dc28a8b8b0691047e3fc8d7d001a0ad408f807b17161454058818a823f1b0440587d706f210dc15e811e820306d436440c38a7e33dc2ff800e8023030c00880c108aa285c29e8d988187004408180c11029004609e8101018202840618057027a227c06080a101a2004408282d8802300443fc413d8e66030405082688187003439980c3027a01e40068d190c82166c104871e827b030c03c800d0e6603043a2875112da1dfa061c00d1afa030606080790182052c02b813d018608445a48d9d0d0e12b209ec58d02b1030e0a58057051e113c09e80c101860ab45f88b910a322ab4127858909ea1fbc3f383f30ae614fc3734159855a2fc40aa81e11b56161412084e28297003405f8159027b0304102871300f60614156805717222fc45568bbd0162146405681090b1214542568617190203e427c8d3b027a13ac0a5413d96b6015c22a813d00d207d45d2823d071a0b5c49f8b26830b030438981d1001a0304389873302031cac1b487268183016c060858d055e081423a8bdb0b0a06f42578d471a2e09bc122851900ae2f0c4f084c91c8d030602d80c1045610241368ca11a310306060822b0202071c41e87e50812036c20e8833100e13343e840c18456061421c83f5089e115415980c0830b08ac3f2883307ea0dbc27b844f0ae6187472687ba820308ac08086cf0872016c11581c7030a285c0dd86350a7a0a3c5b4858900ae036c27a828a8377) (ReplayFast.packedGroup 6 0x21d20acc2bb03920d4428f843d19c609c4431412196ee0ad403c8151025e02ec03682bb039201d408d8159065a034c0678199002a030c2098af702422db404f824f043a018c2b184c10ba237ac5b48845047621ca0accb7702a202ec15a806d02360e0c6778af7188e0f9c3b982350f1a243c29f869282a302ec06887268177206415a80df00da072408d8273017616d42c58cf3013e16143b68a8881770ad405d827300da13dc06b80db01be0aec0e48b771042158c33585d1102e2da41c18159034630040ce815100be134c3228b730fd502ee3fd82b500f202ec5bb82b500da243c2e98b610ba2170c5b482bb0392208440c8c311d0a13dc40d881703460e0c1488c470cd220720abc2b500da249c0e08876823701e42c787b502362ec41ee80db16c6027c55b82d2827b079c156806317a9046e2c7807902362ec404f818880db02d42c7806d016a11045da846b013e046e03c8e7702fd01b603c87df023602d409e816f0d4628ec278807902ae1084036832d0fc21ed420283dd1689046e0ab807902de1a8c05a8a3b084201b4196811b079a05fc20387d282ff2f7c60987b482df163c05a4157816a04f403c87e4827b391404f8590816b055c09e8079177a05fc05a88cd1196233c22088c707f60dac17c816f08a6232418c83590bda17ec0e883d482df0e0c0b7417f82ae2ef409e806d00f20cb43ad87590eae0e0c3a9836b05f205be58284c3180e18c425d8491069e10ac012824c816b01e43ec815702de09cc2208bbd00f202d42c385851ac211ac2348c91095e152c697809d048a0e9c34740b580f2055c3f08157177a02d40bf836b05f2069a05ac079013e118c04c87dd08160be405a8b1103aa130c25d8c2900bd069e2608b0482df04f403c87de82af04f4036807902ae1f7c03a807901b602ec2208c47072610341c1809f08621a0461b8bd7063e0f942388b99091a102c3ec415780f20cb433f8758827b05bc0ab813d00da01e406d80bb034e1d7c3a787530802096c6f641a781b604f403c81a70fb21f5420182591bd9069e03c80db01761f920b7c16f02ff01e43ee416f827a01e40b785b502fe13d42c4853d0a6e1f920bfc13d02de114c1e6839d02ce16d4036807902b205fa0b3c16702e208a20bfc8d911a627e45dd8e8482df01b403c836107060cb41f7816f063217f417c87d882df0e0c03c87da82bb036c0acc41919dd04f603c87d6817711142c58d2719ad01b603c87d9019e01d400a810101a6034403c806d017604f4221838300c2341457b80a702b206dc0ae88cf118223bc15c8a0c82bb0be446588bf06a2239a09ec079027a0be446f40bb80da034c03c80bb0d4632a42c3813d11be237427a836b08a609740b340bb80da01e408080d3177a03442c780bb02ba0dac46588bf11c6239c1a888e082bb034403c815d119e237c460838319de096c07c8ac482bb034403c87e50fbe1f541a887d6817701b40698bbd01a201e457b841306c20e0c09e88bd11be14fc1fb81ff131901b60678075002a040406980d100f20dd4036815d118a23bc47388eb08a60be418c80bb08260d6407e85ed049e280c0b7415d86ea0c840678075002a01e408080d3177a034426a8bb1024204543f082f90fb9056647482f911c104565838463022904866128bc90b122d646b784ea822b26bc5898313163219bc572406d80f2034c1ba8101022a135417180d11762163c09088cf1196147c2008391063201b2090c4d508763a1431e85e319b622fc1a888e2822b23bc3b488e6821b3384144862280bf0af402f858f021a093c16882ab0f7e09b412a871d01a21f02086c2bd00be042c3e887b517be12bc2c7810d0e3a03440698d1b19521efc3e585251ade13cc25d8b50821b1f1402f840b022a043435c41158f8a0af402f810b0fa21ed429e8bdf09ea163c1bf855b0c461894315861116c218646dc81b71c6a1efc2ee870d0f91017e3e181210e3a017c07f86b880bf1f243e1807900be1ef4090871d04e6056408a85630bae18644c587c482b30af43e480790f7a1f0c2c385850d4606d42578c9117921f1c3b084710cd61f442228cf319ae15dc1d8853882430af406887c101a6096c09087d10b16335c2da8ca90b0e03e407b81b318921a3c3e24121857a034c3e680d10f8214fc12d82b9054605642098121121e0b0c3de81df00f21ae2090c2bd0ba617545b08a031d0a24a42d287c6822b0af42c7858b14821f0a086c2bd02161f442c786a30f8e13c426a84c1169502b60bf815b03c2057413782bd021a0794056816b06d204541208373071a2932056c0ad024204341c782a909ae0d940d3851d0a3e36b414541a7873e18f430c8ccb06e608e20b5c16b023d02b602d80df059207840d481af05361624056853d0492146425683cf01ba0f7411c82bd071e179c15482b319c21224145417f885205720b6c25f06b905760ae815a816302c414d415d83ca09f2090c1e5024104360f2810d02430b2c089c05b04f904360f081130242016c164815d021a135c15e410d9a06328c0b68c95021a0d2c1bc857f08923314172410d9a06328c0b684d9071e168c2bf837708920e04291810c82db0b6c26c84d704d2168c162415d83c2044c6358c951a0606ac131826e824307840898ca31a0607940908363070e135c11b82af0b45048608981e506de))) (q (ReplayFast.packedGroup 6 0x18c1458067094e02c434d8c7280c7000c0ab807901760d840ad823909ee00541b28075001a0a8c21e81670b2a0df4269809708ee06140318b71023d019e03c8c91088e019c0018bc909fa048c26585df01760bf41b0809d06a60e9c05c80b0812f005402e80330b2613045f5841b12822d0a02ec05d04dd01ce1b580ba80bb025c039811502220ab4166805d0b12091404c405d812e01cc08a8111055a0b3404f815d038a01e40198c2d1922063429a813718de0174093802700422acc10683c71bea03e41968a0501c2264208ac24b07661622088c111012e01cc260818e8223044404b81870131044604b80731cee045453d409f80f200cc04f8a3b02ea161a04fc09700e601e4019809f1422108c0ba8d03026616240888c5702890446163818717aa152a04fc09700e605740e2807500f200cc15682cd0486315c04c80d70b5e091411f81110b1205e453f8e71184a105c04e8023003e28dc1f94099802a0a0204bc15d038a01e40198097025e056404f80030132315c0a14099806601e40ae8097025e056404f8003038a026410f814394be04ac0c2413780062a34738409f838a0d740b68349069604ac27b801b034209ec2dc83a50b66053401e8200812f0aac03a8079006616bc64b863304ee0894001809f012e026c0af81b109920a6430d8471099e052409b8bab179e0f440a1415d80f2056a0acc07902b6014c0abc033071d014e26b81bf04de08e40c281b909ee2da4029415181960a14507414995ae2b5427f8ace81cf052410380e6827b26ec00c8121061226b2090c3150961014e3098508803326cc590830d1609000e03a800300e600640f181e704de026c1ff8587185a0ecc0c6834c8007014c00184f5013e026c2c484b5017613040804053813e02ec02981e3185a0634001809b0d020402029c4c1000602ec04d868100a504761398860821f0a14067c2b109c9000e04f8002805f043c6cd40038006033c017801503ce01d414182850b5e0ac40fc802d1b4608bc18f849f0b6a29941e583bb1b21000e0f380150006026c08e8075019e00bc0f185b5024211041d384c108620c7c23c8133146a1ecc3d887bb0f5a19ac3d3412185de11cc2388119063e395c6b0411d9812065c07440cf802a33bc03a80cf05ce0472067c075002a079c067813d0505033e00a8cef02a216d404d8075098200bc00181e7019e0ecc51a812082a30edc0cb412182a216640908a0e82a30ac4113822d076a08c2090c3e70b320b7420682e90b5e1ecc3dd87ab0f6e1ea4229853f02ed033e04d86a3098200bc0f185890c9e12d409b8a350f661edc3d380cf0f5d00be0b9817d005e31bc03a869480070054196806708860e0c001818102e605f45f68c75005e1a5463741038c8a0a12001c015065a0e0c0018cef0242026c69d80bb05f60402001c015065a0e0c03381e703c601d426081610176000c081813d8b5e0ba40ae4103825e04f2001c32d064201fc39e87350e76040c1b5809b000505061b58b04827b0a0c04d8a348243005419683830886019c239846f09ce2fb46778c750246047617584770831043e07280eb12e100662d08b32800729344f889b30032000a080cd2302020c4418189ac820326941858ae2819f13dc0e340b99782130c603810e80df01bc17f81c9074502c6080809d1541026603a813d08ed01be0df81d50455018611c82f906f9014e4e18b1b060e2bf200ac0150176014c34080d301ee03e403a80cf01e60664058807302820b3420a82ad01320184037409980660e1404c83d109e2029c58389b500520c1c57740b180f2014c019879100ea066400a80f301f203dc06980d10d0201e405d805305562e3c10f841503ce025c04f84bd033e356c691829b042e28dc04c401580a602ec03a80cf002a0504058827b017102c634080cf00ea00540cc807901a2034c05880fd005a087c16b40b180e61a040a08115019e01d400a819901a6034403c82c7043e0b5c0178029014e0e14197833d06760a4c218819f0161045603c8bb081330dac1ba838a80a702ec08d805300da072404c410f821e26144c7410f8ce60c4c1868a8a8133026403a80cf002a034c34080791762043c090815108be13040f58100821f01d406780150d02104c57b809f098204064c88a99061a2aa204cc075019e005403c81990202034c1c18cef00c22bdc07c80f30186029c04c834f1912352c0f54099899207ac158811d04260a6a029c11b00f2026403a80cf002a014c1c180610a81014e03a80d300f2014c209812108be2ec2029c11b0132040440a805309e202ec0878075019e0054069868101a201e45d8811502b2027c0ab85891ade2e64246830d13810566591830d1369055e27a80790176046c0878075019e0054080881501a204bc340809900da130416b8bc51ce2210c2af88688133026467783830982034403c812f0886347457b8067023601b405d80f701f2029c3388a3510da21bc43584f702cd026608d80bb013205460678075002a01e40cc80d30d0203445d884c10242117c16b802d0cea080a090c0cf0242124c2c4412196b2341c64f410f86d60dd4497409982362bdc2098101013e01d40cc809d01320fd408740bb856a046c404810101761c9c15a812116ee054403680d302ae0aec0e4816f087a056428f891f124905be0e489230f2a) (q (ReplayFast.packedGroup 6 0xba406283c90a6214a403e856b14ca1a1a110c42f1bf210bc1cc831d01b2110c5de85af01ba02f432b832f008e34ec00c40d7865a05c406d80d6837b315c6dd810081af163c0be82ab01ad04ae095836482e306f41b38171044106f60de832d0242061a0dec72b02e306cc0b8417d888611a20b8c14d02e205f42c7841a82fb046c09e81bd0b1e0e320b8c13d029a046c0898bdf0f6a13d429e817d02e20502115c4430d46161c2c284af12ca10c428b83d711ee2f241cd83a71b2a0d4a114c32f075d087e10f8ae10d59089e0df8225827a1ac20e7c27d023e00dc4ad8c6b039e017a10fc1dd19d108763428182842f3644060421380a2084a10ac1dd03be0b620e6c585039a161a043c087042a01fe03f81df0395085604382a5042a06dc6604087810e08560ef82b70092052a049c1dd03ae077c421408783ca06dc66081e501a6021c5de84430c0606dc260867701f203dc16a8463067200a4080408781a6212403f8071036e021c07b83890671021e03f80710126021c10a81b313dd085603f838883cb077c0f2421386660c7a027c04f0c2a01f2108c4d700bd083613a84c1007a2672105c9c5165a06a458e420982420032102c14d1609080e2318b4a84030aa402f40ed8a2203b20ffc5870b0a063c15041fb86f61354665412d887e04b20f8c1f103f62bc40cf8b2683f7068c0ce8af883e32c545738181161507ae22083c483cf293c525819f149107960ee87ac83c706cc44f41e1951e2a640cf8aa88397072c36b81c50de1072e0ee81cb109d04e654c8a750272292a0e8ca73151e04e452441c789822c7a0e1c4c1147d003e189800e807700ec00741c18802003a0dfc37f001d06ee188800e83730c5400741b587f2003a0d9c3f7001d06c6186800e83530c2c00741a38612003a0d0c307001d067e182800e833b0c0c007419989722eb2033c0670e49065e2c583e881870afc06140b5816a00320c7c3e116cd046e08d800c80db01b4006418d99e6004a0c3c89f02160a3a0c0c30f001d05f61af842706b505de21e828a82eb07ac00181f082e7254444f8d15051d05be13b8225150900e601c800e82db2f145ec8dad075a14c417983c316d901d61fe80751655059e1608ab481d303f4074832c816302c4007415f81c203944df415d95ae2b3c2818a8482b3130408040bf817e003a0abc375001d02ee1cb83c88067003c05d8bcd12d1004e0198012829b0be4007414b83ae077416d41498d0e011a08ec11d04ea09c412f8770823b047439c4145961a1aaa01ec03d001d006600c800e82030404007414385ae003a009c27d002610a4441401381a2050c00980ad171d004e0c2827d056e08e41b980d300b62544229826f04ae09f415c81df01a6016c4a8853f03760a2c6fe84d30026184c30f85c30b362e320a1c0d3028609f40c281cb0336016c4a8853f025e05146b783ff033609f40978185039609bc69d8564828b066c13781f114c5050e214827c82830f5421283d2821b1014086413d86d6003a09bc40b001d04ce1d3842a82570484196412784ea37ba06cc40d1baa03642448aca82470f5c20c40bb92e228541888a1c801f0ad40078821088a02ec0858809024603443fd825b024e11a42c383371c121b9407c8a88824f0ad4007858b1041048e15a800f104202ec08585a6801f049c0918809056a003c3f582ab0256037c2c78bdf196206242038d690b8904ae0918809056a003c3f58d1b0e4d003e0918809056a049c40e858f0f6a14f4007872705be206c220846907ce09b440c845302ed003e0918809056a163c1538127103a034465487fb103630c4652800e821b098428f810d0ab1049e15a812310121ed41ee85a516c60e2408d82b482470afc05d812301a6169a091c1231039026615880991ad203746ce807c82470afc05d85a7056a03443fd82b90d8615845bb81df04b60d44161881b0ba6104c5b085a51d0a205a090c4430706341206bc4430b1e37ec69340b985e62ce4178408d801a23ea024c26f0092035c10480b900ba034c4a88bbd04220be4260838d0281012606880b900ba034c0c2827d04a601240cd812f024101264a882ad015a048c024808d0446120a046c9510b020e3429f8127011a023c5524127932a024c4db4123846608141fb853f00760db417c855b0bc20c5a090c1c30982061409581210596297a090c25319d5035e0688b49025e035c0c2411189ee2baa06bc05d171e02b405c80d312a209ec29f826f0256097c5378c1d14d102e602d8a3b04f902ce15585f48163130416b409f830a04ac0ad4061823e0a7c15b405980fe018402c8326813318cc06b866280330064090813c812f032c1d58ca680eb2abc27f8ab080e7052c6f0406f80de213443d406f89ae1354423405984fa0164159406380c60caa033c0b30fd1018e192802d16c9018602c805e801b055c006805d00f201bc0ae805f047213dc03988ba801b018402e8033001a1e4c196400d82ae01e4030806301be019c1dc805d077e003453b82a319ba1354159406780c6018403c815700ba00cc068832d00ce0ac40fc8cfa80cf0a8c53b815b0566047c0e482bb09aa099466e406180c2018e02e82b680c3018c001823900f2056c0068157054602ec340836b152a018406d81850f2a09ba031c0790006003402e803306c2027405d86811a86) (ReplayFast.packedGroup 6 0x8de6778002846b1644001423393b2000a118c6f3000508be5ab800284571a0c001422799da000a111c465000508863da8002843f19e4001421b864a000a10accd1000508466608002841f32a400142059a3a000a101c5b50005080668d800283f7342c00141f79a0a000a0f7cbb50005077666b800283a332c400141cf988e000a085c10b000507365ef8002837b103400141bb8826000a0dac4410005069e2c58002832b163c00141858706000a0bbc46d000505be235800282d711a4001415d88ce000a0adc4630005055e230800282ab117c001414b88ba000a0a3c4450005050622180028273000c6778af7027206040d34139802600442608ae282430704498411f81ea047c090412b83022aea090c4c11591047e0018cef01ea004c0d1819f023e028c09084c1158104866998bc500e6064c02f411f800603d40098af700222af208dccd5020a3092089c4c700a90446191828502b903c628d8ce681b3000c06c8bbd12b20cb41c1872f0e5605340d340d980060cb41c18959002604ac03680db023a0a0c6638a8281af029c08040cd837e055c36240c9984a306a062c183014f004c01180a68177126c17b40938126141c02f40b7801e2bfa03dc41100050126024807a80d309b403440ad98721ed40ba40a78052029a054ca8f03022a8204fc14d1621026e2c782d080a72bfc02989c680d70724369405d80ba01aa04cc1db0395023610180028117004c053407d82d2017a03dc07b15e501ae5778b07034226d2034c1370a421d32030c58b18a9017602e819d0352269a02ecae5037626ba02dc1d1033a04e202ccc7703b1015e5678ac103762672029c1a1163d013e4de81a916250126024819d035226a2024c9b103762ba2022cbbd016100de59481bb1381009e260802593822cec0d88b188037270457d800f1675005e0a6886a8027046c03c81748023323c19480a6801b06cc2ad4003801a000a004c14d036a0502001c27d000623ec00180090026015a004c0d1030a000c15b811f04a2018415c80d306fa08540ca82c28007002408d827d00b60b2c6a3838f000600440c2812f002e017c024836504de098404f801a802f000c004811b04fa016c1658d47071e00940ad400984de009c08f8011030a095468b838f0006056c004816b002e0a02013c00302b600440c28b8f06ca09bc04f81c5004e04bc0068a5f04fa34ec01b8c29019a25ea013c05f1a2e0e3c001815b0022014a00bc04900bd000e0088185004e047c0fb8045002e000c31d8a030b820954290820f009e0d940728b3504dd013e0228017000618ec2e08011030a009c08f804900be022c1374027808a005c001863d0c3209bc03c827d047207ec1b982b31996009c1084017808a0a9c08f826f0402005c0aa8049033602b414e82cd002201e46ae821b04fa08e411180cd06820dcc23e4045833602b468b838e8007000c02f8b910092004468482b30502009e00b8d9d00d212b2001c19b015a004426b8d09073e15a4159851d02ee19b408f8b5d171e01e400180f0804b2a1c11c401180ba09f402280d106ca09bc13a802500222fdc01382ad12ba036c0848aad1b6101160ee826e804f03441b2826f04ea017413e8025029601c402c81cf04ee274a008c0d106ca09bc13a805d04fa00945ed838f0022017c0a5816f02d5004611c8bdb071e03441b2826f04ea017413e802503ba05bc08f82a70a42036c1be83fb166a18943158b610c320e7c08884d30022056a012c26f023602b4089827d03360b2c0f680db00920df41b2803707f609d411c804506e6266c33e89988013071405b400384fa034c06d80091b2a013c012802703361374034801d00062f6c0568365071e017c111826f0296135c0a38c1b08390026069808d01a60d9406d827d00b6061400480ad0596066c097826f008a25f2004c27d01a60e3402683388007034c47d400189820d9419686810012110c03e867700022cbc035400186ca0cb4221807d0cee119c004839d0e660c84001832f05d20cfc6ea84b707760ebc256889f0d5202640f78161036626ec4fb8a21167e1484000409983662aa2001c365065a110c03e86770d020024001809904fe036c035c06b113d02661b2832d0d0201f422186770012000c035889f01b619945608ad3001e267203ec365065a1a04004840d02e201f434d84630b0e08ac0d7821f009a2a4c54e81a1132d01f61b2840d02e2002419682270d02000c221804d02020ba41d38431063a16bc332827f159d00260018365065a0e0c0908cef05f6002403e8cef00f204841c18101074e0d140ba80a680fb026404d807c8013110c62b84c3172e301c1f580a90175000e196836508860024064800318ae130c60383eb0c6202ea001c3650012035c0018099998e01b2001c00906ca0cb403683830e6601f4001872b00be04f46e5407d92b22a82004c009065a0d9406c80d7113e1a04260806b83662c440a6872a80130cb41b28443001210c41cb839501b20ec41d583a70d02361403584630b0a161c11582450ad632cc256406b946e06f46274009865a0d94221842f063a031403582e70a6200241e4407b93720684587406b865a0d9411080d9018a026418d84ed063a01f469d822700d6035c44f868100f600240e68df50d36081439541cd876a192c0e640c586360c7421780d90886)))) (q (q (ReplayFast.packedGroup 6 0x1742048029043900de01280cd1369009e012801b13822ca40d48b18804b006c0058027098200940848389006e052c005833f00b207c44fd405980f605cc58c814d13f6020436340378296037c0708a27190a0edc19780370861009e00d802702b6272a01bc02d0155006e02c82e10982006c04684c1006e016602c80a301522f0417d8141167606e4594832f177a0f7c21840a989822bea02cc05917822bea031c00b071101665de80590172001417e865508de0bbc1dd80628147269c25589c0813b01ec5de4077943a28640ce8a1480df0c8c0a840578016004c550405580aa08dc00582170409014602a8051046e3132028c00b00aa022c02881b50282323a02ac4c100aa002c02b80be80ab002c590800b00aa05dc11b801f02d9015e00b80dc80ab002c00980a880a3002c0ae402f80ae2aa200ac015001f008c025400b813a1304005800f005e050a005c00b030a0bf45de847900aa028a017c00f019e002a007c00f002600bc237849509360bf405d815b01d500be0078013001606140ec82f3000a01bc051802f177a1304028406f80aa1954690847900de056c26080ea80df10b431880ba80a30614007800b036a004c00a80d902d6007c061815e805f06d431b400f80a2004c0058185187e1d8426083b3002a03640078bc500de076407d8193178a06d41dd843100c20e9c017802480df06143b0800b036a0bb46168c2700ed003e61f84c1016e050a005c4c100260414081800b02b630fc075400b830a01bc177801300160274107400b820604140c2806f05de004c61f80eb091a055c17e8bbd08f2002c00780d301b2373c087850101ca289a087c0e51451003e00d850115fa003c4e14103830a01bc1778103013a050a081c18500de0bbc0ad81028213270457d81a1163104160c2811b05fa061403782ef003e040e04e805281f7061461e8105183103ae5a58b4d0a022ad2037c06f0b0e0614009815b003e1304246801501bb04dc06c406f80f230b2017c02f00dd033e0de8bbd016f056c02940b1877615da051c1b5178d014602884c10296055c06780a3138e02dc5a1405181ba014417d80dd00a2056c05180cf0982014a028c0a3019e02c40c280510ca9037626080eb01ba056c05180cf00a503ae17d80dd8862033c051814307be033c0518bbd0285033e0c2860f191e11c40da82130c6e028c0c28c83191e183c2388213002a036406789bb01ca0ebc4b840cf81d603841d78a20818713d405dc48d0186015e54c81b11321010e0bb80338376088c0c440318026001c2ab401f8086055400f8031022610c4057868c8063010c17d801f008631f4321815b02b1007e0ca804302b6007c0dd80f71bae00ca00fc04302b6007c018811b09822efc06b4031803e010c0ad8031193200ce17d81588063007c196804302aa056c26080310176040402b83db01c600ca05dc04302aa00146eb83a7017500c600380cf00622f140808bbf07b633540848178806300c46eb849b076a0e9c0de84310d0e131c08784ee819f0d1c038817b02020f6c08180dc803f130400f832d0086056c067801301f6033450e80e3159d033e0218155047606f4343804d003e00840ad811b00f22f2408983b1022207e40678c5d094108ee00284191a423042074cbbd0201010e2608043048e08ec074804d017d010e123823b071202940218bbc848f08ec08d84c101d20bf4052423b81d2375c10bc1b502b907ae0f58ac881d303a400a8388841f2a3c554800f132103a6107815b042e083c0ad86611932190c07480070712046c03c8113179209241c98df701b9085e26081430712046c17e420f813a0e220afc15f145104861028bbd072631dc0ec8120840b2f4c177832908de0bf400c4139836a2cba052c139014907c604086a482cf059c51041eb95a6067c56041cf839e0e4c1c4832f0461062e0ee84f28303065416a416d8a0a2cea09cc13903460604571413982722bb20b3ca15033e286209cc19f160904ae037818b13bd04860da81eb000a268208bc14113c903261c98246817734842184043808601ec0bb81cf040a050408b4043824203d403d82050282073c05d8147019204ac02180a50aa607c2095c3e30181048609081cf040a05046eb412180f608140a08147019202fa08fc0131841035600981f2818700942468501163606c44e1404381aa010c0d1812a80872af40cf8ac4802f010c3268017023e05740a3823b01ea030a08fcbc1002d02a60548aa881870bf425a8216802f027400b82370476030a06acac7159a067455f40c38026004426080a595ea2c840ce8b10802f08dc00981390346067c00b823b0022301200bc139023e03d400b80c3014a004c260816701a9030e11b8017065204e408f80c30582065406ac121029a0704436893304be035448d40c38026094200bc0430272047c11b820f049609340ca816d0186005c0d9826b11f905b60da80f5002605b4128c4c103c1093616081950366204200bc195002e21ba125c39301de07aa09cc09d0271000e1d48002815b02b4001406180c2000a04dc09b00050926729800283d707ac001424798a2000a122c677000505f60be800284832dec001423f9752000a0c3c187000502e605c800280c7018c0014097812e000a0cbc197000505fe0bf800284772bdc00141898312000a11ccb630005) (q (ReplayFast.packedGroup 6 0x93c0b3804f15ea01440f3804d0b5216c400f804b009205d40cd81ab1622009c01a8a7880a331ec0a1404f8086012c00581e2809b081c083816101a9012e00f80490086050c0088d388093010c0f0815b1569010e00f80a4807f007c02a804c8043130401f8021009900fe005804c806703d40778da0804f07ac0f3813b14f229d40cf8a72804b002c010c02500a9007e009801e802f034c0264015802a31a2009c013034e004c0a3816f00f606ec009801701a216140a3818f1ade37a45ce806101da161a00bc013028e06ec0ff40138026056c003c4c1000d004e0dd801719121304009801100f6002c44f82fb01f203dc0e3850d029a0344432888110fa0d44435401789820bec07b8052802700fc17d80f70376004c5e9804880270bec07b80268023004c0088017032a026c16a82ad03d9004e00b827901a605fa008c01300a203d41048010802f06540098df3059d004e11c8013002e010a009c0d30982004c025804f045608040e68245047208445fa81b50282002c0948071030e318c0108087199e04aa010c071004200ca027c27900260602025c19501a613040a1801305aa09e40e8817f052e0662009c4c101a62ef4009801900870e24020c141048900fe0a0816e807b203407f86c6807706f409c4037817e048400c402b898200aa019c193027e017a018c0c900aa319c0a1402d8f5a03fc38d402b837a02fc0648029072606d42188331066606f4064821b017e050c00582fd082e07ec063802b03de15c46a281f30126083a014c393037a06d405e8489159610c2010c3ed0d91007e00e8418800f0bec00380db000e009400f8295003a322420c80f901e6080c01083a110a6127c2798533012202cc62f85430a260ac40d6823d0126006c0e1805f02d22772010c203045a082c05081151469001e00f8295000e0f6c013800707b2007c00e802105e2045c23b402182aa001c1ed807b0042009400f8295003a32241f38c110076006c0148567046a0b2c19c819300ea017c6498125083d00a60168c8905c200a40188235006600da01dc3351bad00de2798041041500ce01b80330b9100de4b88039007619ec39f80830e6d00ce0df8a4d01ce26ca018c11d00de17245c14029805a32245ec822d00ca0bac19a8b7d007a04744ce85c900be01cc0f48a0f01c206ac59286a6800f0084012801f052a00746448029000e00c43858853093e0cd420c80f9006601946a58037067207cc01ec2350556297201bc03718c628d435b403784062eac2c44033840613ca018c01d0832007400f8c8901e603e41168029000e0a540188335013a00cc51a812f18c606ac03a403384060284105403185de35bc3be4029803e00740a0815505de11cc237814e800f008400f801d077a001c34385e4800f080c07c801d003e3224079822d00620a5400384730051001e05082f5000e10c40e9820a80630a5400e8c89146a04d423d8029823210c2010c01f003a0082012c01f052a0074045802180520bd42398119068a323a00fc0250062004c00e80f7009600fc0108037065a01e417d807701c6007c1218033007a0b7415581d0807b016c51e403381ee00ca01bc14101ee0bec018803f00ee0364071801f03ee00ce00e83c1050500c62a7802585f6040200ec0250376007402684c10d0202dc08040258062056c1db81bb003a01342608033065a03344d984c1004900ce01b8031003a0ba4260815b006616ac01b8031076e0074260815b0376010c09e803c80870094352403d8db200f435840378062007417484c102b606ec02689b3006604f44b080890d8d00ce1d381b508621a145f3403180661a6c00e8388804f2cc458f81a9138d007e02c8ace803b002c0218195003a002c00f81bb098200dc02e80a7004e00c40e4806c806300c43d640378016025434281008063071405a40278026009c02b401f837a2ef200ec1bd177a13040dd800b009e00dc0808043003e012c005801300620074010815300bd013e00581bb014e01740da83a700f900de00581b5006e013c1d380a700fb0bcc238869f0861013e0dd807d0096002c0de804e80fb00dc00e84c1001606f45de80d6806f002c02181bb002606f4045805d0042130403e8bbd006d01f600f8639038500de009800b014e010c00f8031006e01f40b1805e80fb004c01b807d02ca017a03ec9eb033a27b201bc08500fa00da042c9d5033a275a02ec00b00260d5202ccac1033a2b22028c013030100460dd8013001600442608101187e0732027c4c101d100de54d819d1521009e547819d153100960708a1c8037009c01b80250036013c58381b11645013e01b801b0372013a013c025004e006c02e805117a605040c18029005a00dc02c808d035227b4042813d0d8d023658389f3143e038404086c70d4a053403d817280a300dc013801b004a017404781a903622c8c028808d081d014604781b500a2009401b81a903622c8c0de8173029a006c02e80270262287c0dd80e10d61023e0288037004e006c012805d160e06e402781310376286c04780e10449014601380510036009402c805c806f009c00d802500ba26bc4da81a3009e016401b408d805231140c1813306890166062808b014e0e9c1a28c44806f006c012805d004e26bc4da803717c627241ab86c6806f00dc00d89af004a26d40d1804f004e) (ReplayFast.packedGroup 5 0x1b2011c025000a073c012803d00ee01d4365401989ae1b3a00bc141042a069c00b833d065e02c200bc025002e00340cb803a802f01140cb802a801b2ef401340058982013401e800b001a2ef40118017028200640a1832f086202bc1cd847305ea001402f858903aa171401740178282063c2608016804700345de803d0046063c013814108620cbc0ae4023804a00345de803d0982007c48b8023007d0036012803d0d02003406980471b76008c0198c2b184608fc260804d0016017c0ea803d03c2161401a8c0f018100ce012804d0016017c0ea803d057e13042a480a503c2051401a81ea801b00f43408141001a13041f0801780e60062006c025009a002c02f81d5007a0afc2c484c11c1200ba005c00b1c2230fc005c025007a1304005801f002e050a005c025007a002c113814119120cbc0298431031e16240d78c2d176e0bd2005c4c1001a00f40a0803302ba2ef400f82e7065e1624005856b072a08c2005c00d009a0afc01e803300162ef400f82e900a2009401e803f808e03d4060400b807a0034019814102ba2ef400583ad190d00ce10f8c3f0b11003600684c1007a05040b5864f05ce1a04018400d801a130401e81410602007c0ae832f0775003625a84c1004a015401e814102d61604268800d0066050c17381cf065e29946c24033804a00ec01f801e801b009401e814100aa05ac2c084d1009a090429e822f00de00cc012803d009a050c17381cf067a08a453286cb017601940db824f0c061bbc16185d514060032037c02517110156113803d804a013415f807d007a015403d80790d9d00f6012804d00fa0afc037803c80f3009402682a300f201f601280130d4901ee0d38bff00ad018601285871c12282a02dc1bd177a130400f82e900b603c40304079824e1ada03bc0250d8d01be0de806f0d9501d626081b3177a027a037c4c1177a053409e801f0d362c12026c04d00dd01ce643814280e30f74110404d844206540a0817d03ee12d41ee804d004d0166130805880df0094360406d807600aa014c02900b900c60de803080d706546fd4065802603f202ec1bd0191016e0098c3480b304341438ce080af004c20c4055804a1b2407f880e80a70cf40c8405182ea00bc03f8025013201ac0e54037804a0e2401b404f804a06f406f8039026e00ec26089ba804b1304012404d865e052c009869b024610c2025c4c1138d012644f8043802205c201fc023008d009e260801f803e002e0a1800b01a200fa005c0270286010c005814901ea07ac1608011010e1b02013c0430092007c0a1803503d6009c077803e806b03d469c40278086002c025801f0092))) (q (ReplayFast.packedGroup 4 0x77c001c0250d8e009400182210a7a0014008832d003217b42fd800b0a920024365400b804a00642f685fb0006042c0ca801b03de002c367401b804a06542c380050ec2088429e810b00221b2c6c28453036a33dc00587168033009400181950b0e00143b084f50442042c00886c513f2114c0c381ef07ba00640c5809703f9006601281950b0e0aac71a806b013636c40f68c1f015a355a005c025044214f40028011065a1afc02c86c88007009436080030032006a001c0250006002a00dc02500060014362802309aa3a1431e8619004a0014066850e800700740da816b004a0014001832d004e1b2c01481b707f60afc0d380d5005600bc00d85210576007c15883710d7500be01286ce805700940028003065a09cc36286cf09aa10fc10c4029804a13040028003065a009c36583fb155200660128018804f000c01280050076130401b400b8ac2002c3644023804a002c38b401f804a1af200dc025000a000c1968273025a1b12005c003073a002a001c02501a2001436286bf0572000c36784d5004a0014362843f04b60fc400cc1db0d6d005e018801e80170094005805f04661b3a005c02503aa058415f86cf004a069c0c680cb17060182002c025007a002c0028023002e017c006821b00ba00a401380ef034a006400d4027804a) (q (ReplayFast.packedGroup 3 0x130400f80030012001c10a8b21038206cc01280d301b600043c0877504b607d2004c003001201c4021400980060044020832c8007000c0ca801d0096037c01040038012037c09b801d0982000c005801f137626cc0ad89c6801713040078bbd002d000e00180098016203c0048815087a01a401187e8801300240a381a703fd00260d380088047007409b80df0042008c141820d004d008e01180db03f2015c08f898e8013002c146805f0012037c0c6806701960182001c04f000500960128048804f00b4001402383ca000a00fc1bf0005007601c80028037009444f40198102000a005c0ff000500260eb8002800b) (ReplayFast.packedGroup 2 0x8063000d00060008003000a016c02b4005800e000c0ad8bfe80070774000c009000e000400980d30982006c00681b3067e000c4fb80191375000e06980150019000600180010006002c39980090006001c0e083610e4a147c00285550685002e001872c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21539 : (runProg 6 (evenMask 217) (s21539,get4 s21539 0) p21539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h56 h60 h64 h78 h79 h80 h84 h100 h103 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s21539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5131 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1293 93),Z7220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u60 Z2256 60),Z3724⟩,⟨⟨(R u16 Z364 16),(R (R Z5395 u84 84) u103 103),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z7626 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2515 113),(R Z4254 u84 84)⟩,⟨⟨(R u16 Z795 16),(R Z5611 u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7767 u64 64),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u56 Z2844 56),(R Z4841 u103 103)⟩,⟨⟨Z1134,Z6811,Z1134,Z1134⟩,(R u56 Z2050 56),(R u127 Z3242 127),Z5005⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,(R Z7272 u52 52),Z1349,Z1349⟩,(R u45 Z2298 45),Z3854⟩,⟨⟨Z391,Z5459,Z391,Z391⟩,⟨(R u29 Z1502 29),(R Z7661 u52 52),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2557 113),(R Z4592 u103 103)⟩,⟨⟨(R Z930 u84 84),(R (R Z5664 u100 100) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1924,(R Z7797 u52 52),Z1924,Z1924⟩,(R u60 Z2959 60),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R Z1171 u7 7),(R Z6838 u64 64),(R Z1171 u7 7),(R Z1171 u7 7)⟩,Z2157,Z3357,Z5042⟩⟩,⟨⟨⟨Z164,(R Z5313 u84 84),Z164,Z164⟩,⟨Z1390,(R Z7516 u52 52),Z1390,Z1390⟩,(R u109 Z2356 109),Z3879⟩,⟨⟨Z500,Z5526,Z500,Z500⟩,⟨(R u16 Z1623 16),(R Z7691 u52 52),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z995,(R Z5774 u100 100),Z995,Z995⟩,⟨Z1966,(R Z7821 u52 52),Z1966,Z1966⟩,(R u127 Z3037 127),(R Z4947 u84 84)⟩,⟨⟨Z1206,(R Z6869 u52 52),Z1206,Z1206⟩,Z2183,Z3566,(R (R Z5090 u14 14) u78 78)⟩⟩,⟨⟨⟨Z277,(R Z5352 u84 84),Z277,Z277⟩,⟨(R u60 Z1423 60),Z7573,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2475,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u16 Z576 16),(R Z5559 u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1712,Z7730,Z1712,Z1712⟩,Z2770,Z4801⟩,⟨⟨Z1095,(R Z6725 u52 52),Z1095,Z1095⟩,Z2030,Z3158,Z4979⟩,⟨⟨Z1229,(R Z6981 u64 64),Z1229,Z1229⟩,(R u75 Z2231 75),Z3658,(R (R Z5109 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1322,Z7235,Z1322,Z1322⟩,(R u60 Z2261 60),Z3760⟩,⟨⟨(R u16 Z368 16),Z5420,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u29 Z1469 29),(R Z7642 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2519 113),(R (R Z4282 u84 84) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5623,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,Z7772,Z1823,Z1823⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R Z4860 u100 100) u103 103)⟩,⟨⟨Z1139,Z6819,Z1139,Z1139⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z5012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5160 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1355,(R Z7279 u52 52),Z1355,Z1355⟩,(R u45 Z2306 45),Z3861⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z5483 u103 103),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u29 Z1509 29),(R Z7667 u52 52),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2603 113),Z4737⟩,⟨⟨Z934,(R Z5682 u103 103),Z934,Z934⟩,⟨Z1943,(R Z7803 u52 52),Z1943,Z1943⟩,Z2982,(R (R Z4912 u14 14) u78 78)⟩,⟨⟨(R u71 Z1177 71),(R Z6847 u64 64),(R u71 Z1177 71),(R u71 Z1177 71)⟩,Z2165,Z3488,(R (R (R Z5075 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z5321 u84 84),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u75 Z1402 75),(R Z7525 u52 52),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u109 Z2361 109),Z4006⟩,⟨⟨(R Z507 u78 78),Z5533,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1647,(R Z7699 u52 52),Z1647,Z1647⟩,(R u113 Z2714 113),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1003,Z5797,Z1003,Z1003⟩,⟨Z1970,(R Z7835 u52 52),Z1970,Z1970⟩,(R u127 Z3044 127),Z4957⟩,⟨⟨(R u56 Z1210 56),Z6874,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2187,Z3577,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z292,(R Z5364 u84 84),Z292,Z292⟩,⟨Z1427,(R Z7582 u52 52),Z1427,Z1427⟩,(R (R Z2484 u80 80) u111 111),(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R u16 Z582 16),Z5566,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1756,(R Z7740 u64 64),Z1756,Z1756⟩,Z2780,(R Z4805 u103 103)⟩,⟨⟨Z1114,Z6754,Z1114,Z1114⟩,Z2035,(R Z3182 u64 64),Z4984⟩,⟨⟨(R Z1248 u84 84),Z6994,(R Z1248 u84 84),(R Z1248 u84 84)⟩,Z2243,Z3677,(R (R Z5116 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5142 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1335,Z7248,Z1335,Z1335⟩,Z2275,Z3823⟩,⟨⟨Z372,Z5434,Z372,Z372⟩,⟨(R u29 Z1477 29),Z7647,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2549 113),Z4336⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5633,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z7776 u52 52),Z1831,Z1831⟩,(R u113 Z2921 113),Z4871⟩,⟨⟨Z1143,(R Z6823 u52 52),Z1143,Z1143⟩,(R u45 Z2084 45),Z3306,(R Z5021 u103 103)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5167 u14 14) u78 78) u103 103),Z87,Z87⟩,⟨Z1359,Z7490,Z1359,Z1359⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3866⟩,⟨⟨(R u65 Z452 65),Z5510,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1531 93),(R Z7674 u52 52),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2613 113),(R Z4743 u103 103)⟩,⟨⟨(R Z984 u84 84),(R Z5725 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1953,(R (R Z7807 u52 52) u64 64),Z1953,Z1953⟩,Z2992,(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R u71 Z1190 71),(R Z6855 u64 64),(R u71 Z1190 71),(R u71 Z1190 71)⟩,Z2174,Z3498,(R (R (R Z5079 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5335 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1414,Z7547,Z1414,Z1414⟩,(R u45 Z2384 45),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z5537,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z7711 u64 64),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,(R Z2731 u125 125),(R Z4784 u84 84)⟩,⟨⟨Z1042,Z5838,Z1042,Z1042⟩,⟨Z1974,(R (R Z7841 u52 52) u64 64),Z1974,Z1974⟩,(R u60 Z3062 60),Z4968⟩,⟨⟨(R u56 Z1214 56),Z6952,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2212 u11 11),Z3614,(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z5368 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u60 Z1431 60),(R Z7587 u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2507 113),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R u75 Z594 75),Z5587,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R Z1760 u100 100),Z7745,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2784 u120 120),Z4815⟩,⟨⟨Z1121,(R Z6758 u52 52),Z1121,Z1121⟩,Z2039,Z3197,Z4991⟩,⟨⟨(R (R Z1252 u84 84) u120 120),(R Z7010 u52 52),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,Z2247,Z3686,(R (R Z5120 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1343,(R Z7259 u52 52),Z1343,Z1343⟩,(R (R Z2292 u100 100) u124 124),Z3829⟩,⟨⟨(R u71 Z383 71),(R Z5444 u100 100),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u93 Z1493 93),(R Z7654 u52 52),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2553 113),Z4546⟩,⟨⟨Z906,(R Z5655 u103 103),Z906,Z906⟩,⟨(R u45 Z1873 45),(R Z7782 u52 52),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2934 113),Z4896⟩,⟨⟨Z1147,Z6831,Z1147,Z1147⟩,(R u109 Z2122 109),Z3335,(R Z5031 u103 103)⟩⟩,⟨⟨⟨Z159,(R (R Z5176 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1383 u11 11),(R Z7500 u64 64),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u45 Z2332 45),Z3875⟩,⟨⟨Z488,Z5519,Z488,Z488⟩,⟨(R u29 Z1554 29),(R Z7686 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2617 113),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨Z990,(R Z5756 u100 100),Z990,Z990⟩,⟨Z1960,(R Z7816 u64 64),Z1960,Z1960⟩,(R Z2996 u124 124),(R Z4940 u84 84)⟩,⟨⟨Z1202,(R Z6862 u64 64),Z1202,Z1202⟩,Z2178,Z3539,(R (R (R Z5083 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z263,(R Z5345 u84 84),Z263,Z263⟩,⟨Z1419,Z7567,Z1419,Z1419⟩,(R u16 Z2450 16),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z5549 u100 100),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7720 u52 52),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 Z2750 56),(R (R Z4791 u84 84) u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z6631 u52 52),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z1999 u7 7),(R (R u60 Z3075 60) u64 64),Z4972⟩,⟨⟨Z1218,Z6974,Z1218,Z1218⟩,(R u75 Z2219 75),Z3618,(R (R (R Z5105 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),(R Z5385 u84 84),(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1445,(R Z7612 u52 52),Z1445,Z1445⟩,(R u113 Z2511 113),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u75 Z601 75),Z5596,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1770,Z7751,Z1770,Z1770⟩,(R u127 Z2828 127),Z4831⟩,⟨⟨Z1128,(R Z6805 u64 64),Z1128,Z1128⟩,Z2045,(R Z3206 u125 125),Z5000⟩,⟨⟨(R u93 Z1281 93),Z7017,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2251,Z3716,(R (R Z5127 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5132 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1304,(R Z7221 u52 52),Z1304,Z1304⟩,Z2257,Z3756⟩,⟨⟨Z365,(R Z5398 u84 84),Z365,Z365⟩,⟨(R (R Z1464 u84 84) u124 124),Z7635,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2516 113),(R Z4258 u84 84)⟩,⟨⟨(R u16 Z796 16),(R Z5612 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1819,Z7769,Z1819,Z1819⟩,(R u56 Z2850 56),Z4847⟩,⟨⟨Z1135,(R Z6812 u52 52),Z1135,Z1135⟩,Z2071,(R u127 (R (R Z3259 u95 95) u125 125) 127),Z5006⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1350,Z7275,Z1350,Z1350⟩,(R u45 Z2299 45),Z3858⟩,⟨⟨Z392,(R Z5467 u100 100),Z392,Z392⟩,⟨(R u29 Z1504 29),Z7662,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2558 113),Z4616⟩,⟨⟨(R Z931 u84 84),(R Z5665 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1936,Z7798,Z1936,Z1936⟩,(R u60 Z2962 60),(R (R Z4909 u14 14) u78 78)⟩,⟨⟨(R Z1172 u7 7),Z6839,(R Z1172 u7 7),(R Z1172 u7 7)⟩,Z2159,Z3375,Z5045⟩⟩,⟨⟨⟨Z178,(R Z5316 u84 84),Z178,Z178⟩,⟨(R u75 Z1394 75),Z7517,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u109 Z2357 109),Z3881⟩,⟨⟨Z501,Z5527,Z501,Z501⟩,⟨(R Z1628 u64 64),(R Z7696 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R Z4758 u14 14) u78 78) u100 100)⟩,⟨⟨Z997,(R Z5777 u100 100),Z997,Z997⟩,⟨Z1967,(R (R Z7822 u52 52) u64 64),Z1967,Z1967⟩,(R u127 Z3038 127),(R Z4950 u84 84)⟩,⟨⟨Z1207,(R Z6870 u52 52),Z1207,Z1207⟩,Z2184,Z3572,(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨Z285,(R (R Z5353 u84 84) u100 100),Z285,Z285⟩,⟨Z1424,Z7576,Z1424,Z1424⟩,Z2478,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u16 Z577 16),(R Z5560 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1723,(R Z7735 u52 52),Z1723,Z1723⟩,Z2777,Z4802⟩,⟨⟨Z1107,Z6726,Z1107,Z1107⟩,Z2032,(R Z3179 u64 64),Z4980⟩,⟨⟨Z1230,Z6984,Z1230,Z1230⟩,(R u75 Z2235 75),Z3672,(R (R Z5110 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5139 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,(R Z7237 u64 64),Z1323,Z1323⟩,(R u60 Z2262 60),Z3761⟩,⟨⟨Z369,(R Z5421 u100 100),Z369,Z369⟩,⟨(R u29 Z1470 29),Z7643,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2521 113),(R Z4306 u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5626 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z7773,Z1825,Z1825⟩,(R (R u56 Z2864 56) u64 64),(R Z4862 u100 100)⟩,⟨⟨Z1140,Z6820,Z1140,Z1140⟩,(R (R Z2080 u103 103) u120 120),(R u127 Z3293 127),(R (R Z5013 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5163 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1356,(R Z7281 u52 52),Z1356,Z1356⟩,(R u109 Z2314 109),Z3862⟩,⟨⟨(R u65 Z441 65),Z5489,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1527 93),Z7668,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2604 113),Z4739⟩,⟨⟨Z941,(R Z5711 u100 100),Z941,Z941⟩,⟨Z1945,(R Z7804 u52 52),Z1945,Z1945⟩,Z2989,(R (R (R Z4913 u14 14) u78 78) u103 103)⟩,⟨⟨(R u71 Z1180 71),Z6848,(R u71 Z1180 71),(R u71 Z1180 71)⟩,Z2166,Z3489,(R (R (R Z5076 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R Z5322 u84 84),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨(R u75 Z1406 75),(R Z7533 u52 52),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u109 Z2363 109),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨(R Z508 u78 78),(R Z5534 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1650,(R Z7704 u64 64),Z1650,Z1650⟩,(R u113 Z2719 113),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨Z1006,Z5809,Z1006,Z1006⟩,⟨Z1971,(R (R Z7836 u52 52) u64 64),Z1971,Z1971⟩,(R Z3049 u124 124),Z4961⟩,⟨⟨(R u56 Z1211 56),(R Z6877 u64 64),(R u56 Z1211 56),(R u56 Z1211 56)⟩,Z2188,Z3578,(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z5365 u84 84) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u60 Z1428 60),Z7583,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2485 u80 80) u111 111),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u16 Z583 16),Z5570,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1757,Z7741,Z1757,Z1757⟩,(R Z2781 u120 120),Z4808⟩,⟨⟨Z1117,Z6755,Z1117,Z1117⟩,(R u56 Z2036 56),Z3183,Z4985⟩,⟨⟨(R (R Z1249 u84 84) u120 120),Z6996,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,Z2244,Z3680,(R (R (R Z5117 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5143 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1337,Z7249,Z1337,Z1337⟩,Z2281,Z3826⟩,⟨⟨(R u16 Z373 16),Z5437,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u29 Z1483 29),(R Z7651 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z4362⟩,⟨⟨Z883,Z5641,Z883,Z883⟩,⟨Z1833,Z7777,Z1833,Z1833⟩,(R u113 Z2927 113),Z4874⟩,⟨⟨Z1144,Z6824,Z1144,Z1144⟩,(R u109 Z2110 109),(R (R Z3316 u120 120) u124 124),Z5022⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,Z7494,Z1360,Z1360⟩,Z2329,Z3868⟩,⟨⟨Z475,(R Z5511 u100 100),Z475,Z475⟩,⟨(R u93 Z1533 93),(R Z7675 u52 52),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2614 113),Z4745⟩,⟨⟨(R (R Z985 u67 67) u84 84),Z5732,(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,⟨Z1954,Z7808,Z1954,Z1954⟩,(R Z2993 u124 124),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R u71 Z1193 71),(R Z6857 u52 52),(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2175,Z3510,(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5341 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1415,(R Z7552 u52 52),Z1415,Z1415⟩,(R u45 Z2393 45),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R Z5542 u100 100),(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R (R Z1656 u80 80) u95 95),(R Z7712 u52 52),(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,Z2734,(R Z4785 u84 84)⟩,⟨⟨(R u29 Z1044 29),Z5845,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,(R Z7845 u64 64),Z1975,Z1975⟩,(R u60 Z3068 60),(R Z4969 u100 100)⟩,⟨⟨Z1215,Z6971,Z1215,Z1215⟩,(R Z2213 u11 11),Z3615,(R (R Z5102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z299 u78 78),(R (R (R Z5374 u84 84) u100 100) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u60 Z1432 60),(R Z7591 u52 52),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2508 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u75 Z595 75),(R Z5588 u100 100),(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R Z1761 u100 100),(R Z7747 u64 64),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2786 u120 120),(R Z4816 u100 100)⟩,⟨⟨Z1122,Z6799,Z1122,Z1122⟩,(R u56 Z2040 56),Z3198,(R Z4992 u100 100)⟩,⟨⟨(R (R Z1253 u84 84) u120 120),Z7011,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,(R u60 Z2248 60),Z3688,(R (R Z5121 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1344,Z7260,Z1344,Z1344⟩,(R (R Z2293 u100 100) u124 124),Z3830⟩,⟨⟨(R u71 Z385 71),Z5449,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z7655,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,(R u113 Z2554 113),(R Z4556 u100 100)⟩,⟨⟨Z908,Z5656,Z908,Z908⟩,⟨(R u109 Z1905 109),(R Z7783 u52 52),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2939 113),(R (R (R Z4905 u14 14) u78 78) u84 84)⟩,⟨⟨Z1148,Z6832,Z1148,Z1148⟩,Z2133,Z3339,(R Z5034 u103 103)⟩⟩,⟨⟨⟨Z160,(R (R Z5178 u14 14) u78 78),Z160,Z160⟩,⟨(R Z1384 u11 11),Z7501,(R Z1384 u11 11),(R Z1384 u11 11)⟩,(R u45 Z2334 45),Z3876⟩,⟨⟨Z489,(R Z5522 u100 100),Z489,Z489⟩,⟨(R u29 Z1555 29),Z7688,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z991,(R (R Z5762 u100 100) u103 103),Z991,Z991⟩,⟨Z1961,(R Z7818 u52 52),Z1961,Z1961⟩,(R Z2998 u124 124),(R Z4941 u84 84)⟩,⟨⟨Z1203,(R Z6863 u52 52),Z1203,Z1203⟩,Z2179,Z3540,(R (R (R Z5086 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5346 u84 84),Z270,Z270⟩,⟨(R u60 Z1420 60),Z7570,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R Z2456 u64 64),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z5551 u103 103),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7721 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2754,(R Z4794 u84 84)⟩,⟨⟨(R u93 Z1082 93),Z6719,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2000 u7 7),(R (R u60 (R Z3077 u52 52) 60) u64 64),Z4973⟩,⟨⟨(R u56 Z1219 56),Z6975,(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u75 Z2224 75),Z3619,(R (R Z5106 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u79 (R u71 Z340 71) 79),(R Z5388 u84 84),(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1451,(R Z7617 u64 64),Z1451,Z1451⟩,(R u113 Z2512 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z611,(R Z5598 u100 100),Z611,Z611⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z7754 u52 52),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u127 Z2831 127),Z4833⟩,⟨⟨Z1131,Z6806,Z1131,Z1131⟩,(R u56 Z2046 56),(R Z3207 u125 125),(R Z5002 u100 100)⟩,⟨⟨(R u93 Z1286 93),(R Z7022 u52 52),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2252 60),Z3719,(R (R (R Z5128 u14 14) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5133 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R Z7232 u52 52),Z1307,Z1307⟩,(R u60 Z2258 60),Z3758⟩,⟨⟨Z366,(R Z5401 u84 84),Z366,Z366⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7637 u52 52),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2517 113),(R Z4262 u84 84)⟩,⟨⟨(R u16 Z797 16),(R Z5615 u100 100),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1820,(R Z7770 u52 52),Z1820,Z1820⟩,(R u56 Z2856 56),(R Z4851 u103 103)⟩,⟨⟨Z1136,Z6813,Z1136,Z1136⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z5007⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5158 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1353,(R Z7277 u64 64),Z1353,Z1353⟩,(R u45 Z2302 45),Z3859⟩,⟨⟨Z398,(R Z5468 u100 100),Z398,Z398⟩,⟨(R u29 Z1505 29),Z7665,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2591 49),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R Z932 u84 84),(R Z5666 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1937,Z7799,Z1937,Z1937⟩,Z2965,(R (R Z4910 u14 14) u78 78)⟩,⟨⟨(R Z1173 u7 7),(R Z6842 u52 52),(R Z1173 u7 7),(R Z1173 u7 7)⟩,Z2162,Z3376,(R (R (R Z5073 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5317 u84 84) u100 100),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u75 Z1396 75),Z7519,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u109 Z2358 109),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z505,Z5530,Z505,Z505⟩,⟨Z1643,Z7697,Z1643,Z1643⟩,(R u113 Z2708 113),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1000,(R Z5781 u100 100),Z1000,Z1000⟩,⟨Z1968,(R Z7826 u64 64),Z1968,Z1968⟩,(R u127 Z3042 127),Z4955⟩,⟨⟨(R u56 Z1208 56),(R Z6871 u52 52),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2185,Z3574,(R (R (R Z5092 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z286,(R (R Z5355 u84 84) u103 103),Z286,Z286⟩,⟨Z1425,Z7578,Z1425,Z1425⟩,(R Z2482 u111 111),(R (R (R Z4150 u14 14) u78 78) u100 100)⟩,⟨⟨(R u16 Z578 16),(R Z5561 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1737,Z7736,Z1737,Z1737⟩,Z2778,(R Z4803 u100 100)⟩,⟨⟨Z1108,(R Z6730 u64 64),Z1108,Z1108⟩,(R u56 Z2033 56),(R Z3180 u64 64),Z4982⟩,⟨⟨Z1235,(R Z6986 u52 52),Z1235,Z1235⟩,(R Z2236 u111 111),Z3674,(R (R Z5113 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1329,Z7241,Z1329,Z1329⟩,Z2269,Z3762⟩,⟨⟨(R u16 Z370 16),Z5422,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1473 29),Z7645,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2529 49),Z4326⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1827,Z7774,Z1827,Z1827⟩,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z4866 u100 100)⟩,⟨⟨Z1141,Z6821,Z1141,Z1141⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),(R u127 Z3294 127),(R Z5015 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1357,(R Z7286 u64 64),Z1357,Z1357⟩,(R u109 Z2315 109),Z3863⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5501,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1528 93),Z7671,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2605 113),Z4740⟩,⟨⟨Z959,(R Z5712 u100 100),Z959,Z959⟩,⟨Z1948,(R Z7805 u52 52),Z1948,Z1948⟩,Z2990,(R (R Z4914 u14 14) u78 78)⟩,⟨⟨Z1181,(R Z6850 u52 52),Z1181,Z1181⟩,Z2170,Z3491,(R (R (R Z5077 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R Z5325 u84 84),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R Z1408 u95 95),(R Z7540 u52 52),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R Z2381 u78 78),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨(R Z511 u78 78),Z5535,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1653 u80 80) u95 95),Z7705,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,(R u113 Z2720 113),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨(R Z1014 u52 52),(R Z5826 u103 103),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1972,(R (R Z7839 u52 52) u64 64),Z1972,Z1972⟩,(R u60 Z3055 60),Z4964⟩,⟨⟨Z1212,Z6947,Z1212,Z1212⟩,Z2189,Z3579,(R (R Z5096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z5366 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u60 Z1429 60),Z7585,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2486 u80 80) u111 111),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨(R u16 Z584 16),Z5572,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1758,(R Z7742 u52 52),Z1758,Z1758⟩,(R Z2782 u120 120),Z4811⟩,⟨⟨Z1118,Z6756,Z1118,Z1118⟩,Z2037,Z3195,Z4986⟩,⟨⟨(R (R Z1250 u84 84) u120 120),Z7004,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,(R u60 Z2245 60),Z3683,(R (R Z5118 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5146 u14 14) u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1341,(R Z7251 u52 52),Z1341,Z1341⟩,(R (R Z2289 u100 100) u124 124),Z3827⟩,⟨⟨(R u71 Z380 71),Z5438,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u93 Z1485 93),Z7652,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2551 113),Z4364⟩,⟨⟨Z894,Z5645,Z894,Z894⟩,⟨Z1836,Z7779,Z1836,Z1836⟩,(R u113 Z2928 113),(R Z4881 u103 103)⟩,⟨⟨Z1145,Z6827,Z1145,Z1145⟩,(R u109 Z2115 109),Z3331,Z5027⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5172 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R Z7495 u52 52),Z1369,Z1369⟩,(R u45 Z2330 45),Z3873⟩,⟨⟨(R Z482 u14 14),(R Z5513 u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u93 Z1535 93),(R (R Z7677 u52 52) u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2615 113),Z4749⟩,⟨⟨(R (R Z986 u67 67) u84 84),(R (R Z5753 u100 100) u103 103),(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,⟨Z1956,Z7809,Z1956,Z1956⟩,(R Z2994 u124 124),(R Z4938 u84 84)⟩,⟨⟨(R Z1196 u95 95),Z6858,(R Z1196 u95 95),(R Z1196 u95 95)⟩,Z2176,Z3531,(R (R (R Z5081 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5342 u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u60 Z1417 60),(R (R Z7556 u52 52) u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2435,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u75 Z548 75),(R (R Z5543 u100 100) u103 103),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z7718 u52 52),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,(R u56 Z2748 56),(R Z4787 u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6601,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R Z7847 u64 64),Z1976,Z1976⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64),Z4970⟩,⟨⟨(R u56 Z1216 56),Z6972,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2214 u11 11),Z3616,(R (R Z5103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u79 (R u71 Z328 71) 79),(R (R Z5375 u84 84) u100 100),(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨(R u60 Z1433 60),(R Z7599 u52 52),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u113 Z2509 113),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u75 Z599 75),(R Z5590 u103 103),(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R Z1762 u100 100),(R Z7748 u52 52),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2787,Z4817⟩,⟨⟨Z1124,(R Z6800 u52 52),Z1124,Z1124⟩,(R u56 Z2042 56),Z3199,Z4995⟩,⟨⟨Z1254,(R Z7015 u64 64),Z1254,Z1254⟩,Z2249,Z3708,(R (R Z5122 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z5151 u14 14) u78 78) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R Z7266 u52 52),Z1347,Z1347⟩,(R (R Z2294 u100 100) u124 124),Z3831⟩,⟨⟨(R u71 Z386 71),Z5455,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1500,(R Z7659 u64 64),Z1500,Z1500⟩,(R u113 Z2555 113),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z926,Z5658,Z926,Z926⟩,⟨(R u109 Z1906 109),(R Z7784 u52 52),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946,(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R Z1169 u7 7),(R Z6833 u52 52),(R Z1169 u7 7),(R Z1169 u7 7)⟩,Z2136,Z3341,Z5036⟩⟩,⟨⟨⟨Z161,(R (R Z5181 u14 14) u78 78),Z161,Z161⟩,⟨(R Z1385 u11 11),Z7505,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u45 Z2335 45),Z3877⟩,⟨⟨Z495,Z5523,Z495,Z495⟩,⟨(R u29 Z1564 29),Z7689,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨Z992,(R (R Z5763 u100 100) u103 103),Z992,Z992⟩,⟨Z1962,(R Z7819 u52 52),Z1962,Z1962⟩,Z2999,(R (R Z4944 u84 84) u103 103)⟩,⟨⟨Z1204,Z6864,Z1204,Z1204⟩,Z2180,Z3542,(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z5347 u84 84),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1421,Z7571,Z1421,Z1421⟩,Z2472,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5552,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7722 u52 52) u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2768,(R Z4797 u84 84)⟩,⟨⟨(R u93 Z1083 93),Z6720,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2001 u7 7),(R (R u60 (R Z3078 u52 52) 60) u64 64),Z4974⟩,⟨⟨(R u56 Z1220 56),(R Z6976 u52 52),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u75 Z2225 75),Z3620,(R (R (R Z5107 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R Z5390 u84 84) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z7618 u52 52),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2513 113),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R Z617 u80 80),Z5602,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7755 u52 52),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R Z2836 u103 103) u120 120),Z4836⟩,⟨⟨Z1132,Z6807,Z1132,Z1132⟩,(R u56 Z2047 56),(R Z3208 u125 125),Z5003⟩,⟨⟨(R u93 Z1287 93),(R Z7030 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2253,Z3721,(R (R Z5129 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5136 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,Z7233,Z1321,Z1321⟩,(R u60 Z2259 60),Z3759⟩,⟨⟨(R u16 Z367 16),(R Z5410 u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1468 29),Z7638,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2518 113),(R Z4270 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z7771,Z1822,Z1822⟩,(R (R u56 (R Z2861 u52 52) 56) u64 64),Z4852⟩,⟨⟨Z1137,(R Z6817 u64 64),Z1137,Z1137⟩,(R (R Z2078 u100 100) u103 103),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z5010⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5159 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1354,(R Z7278 u52 52),Z1354,Z1354⟩,(R u45 Z2303 45),Z3860⟩,⟨⟨(R Z405 u80 80),Z5476,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1507 29),(R Z7666 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2602 113),(R Z4735 u84 84)⟩,⟨⟨(R Z933 u84 84),(R Z5670 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1940,Z7800,Z1940,Z1940⟩,Z2978,(R (R (R Z4911 u14 14) u78 78) u100 100)⟩,⟨⟨Z1175,Z6843,Z1175,Z1175⟩,Z2164,Z3417,(R (R (R Z5074 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5318 u84 84),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u75 Z1400 75),(R Z7521 u64 64),(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u109 Z2360 109),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R Z506 u78 78),(R Z5532 u100 100),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1645,Z7698,Z1645,Z1645⟩,(R u113 Z2713 113),(R (R (R Z4760 u14 14) u78 78) u103 103)⟩,⟨⟨Z1001,(R Z5791 u103 103),Z1001,Z1001⟩,⟨Z1969,(R Z7833 u52 52),Z1969,Z1969⟩,(R u127 Z3043 127),(R Z4956 u100 100)⟩,⟨⟨Z1209,(R (R Z6873 u52 52) u64 64),Z1209,Z1209⟩,Z2186,Z3575,(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨Z289,(R Z5358 u84 84),Z289,Z289⟩,⟨(R u60 Z1426 60),Z7580,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2483 u80 80) u111 111),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨Z579,(R Z5564 u103 103),Z579,Z579⟩,⟨Z1755,Z7738,Z1755,Z1755⟩,Z2779,Z4804⟩,⟨⟨Z1111,Z6753,Z1111,Z1111⟩,Z2034,(R Z3181 u64 64),(R Z4983 u103 103)⟩,⟨⟨Z1241,Z6987,Z1241,Z1241⟩,Z2242,Z3675,(R (R Z5115 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5141 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1330,(R Z7242 u52 52),Z1330,Z1330⟩,Z2272,Z3763⟩,⟨⟨(R u16 Z371 16),Z5426,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1474 29),(R Z7646 u52 52),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2532 49),(R Z4332 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5632,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R Z7775 u64 64),Z1829,Z1829⟩,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z4868 u103 103)⟩,⟨⟨Z1142,Z6822,Z1142,Z1142⟩,Z2083,(R u127 Z3300 127),(R Z5019 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,(R Z7291 u64 64),Z1358,Z1358⟩,(R u109 Z2322 109),Z3864⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5509,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u93 Z1530 93),(R Z7673 u52 52),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2612 113),Z4742⟩,⟨⟨(R (R Z983 u67 67) u84 84),(R Z5717 u103 103),(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,⟨Z1951,(R Z7806 u52 52),Z1951,Z1951⟩,Z2991,(R (R Z4915 u14 14) u78 78)⟩,⟨⟨(R u71 Z1184 71),Z6851,(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2171,Z3495,(R (R (R (R Z5078 u14 14) u78 78) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5329 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1413,(R Z7546 u52 52),Z1413,Z1413⟩,(R u45 Z2383 45),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z5536,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R Z1654 u95 95),(R Z7706 u52 52),(R Z1654 u95 95),(R Z1654 u95 95)⟩,(R u113 Z2726 113),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R Z1015 u52 52),(R Z5830 u103 103),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1973,(R Z7840 u52 52),Z1973,Z1973⟩,(R u60 Z3056 60),Z4967⟩,⟨⟨Z1213,Z6948,Z1213,Z1213⟩,(R Z2211 u11 11),Z3591,(R (R Z5097 u14 14) u78 78)⟩⟩,⟨⟨⟨Z296,(R Z5367 u84 84),Z296,Z296⟩,⟨Z1430,Z7586,Z1430,Z1430⟩,(R u113 Z2506 113),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R u75 Z593 75),Z5575,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R Z1759 u100 100),Z7743,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2783 u120 120),Z4814⟩,⟨⟨Z1119,Z6757,Z1119,Z1119⟩,(R u56 Z2038 56),Z3196,Z4989⟩,⟨⟨(R Z1251 u120 120),Z7009,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2246,Z3684,(R (R (R Z5119 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1342,Z7257,Z1342,Z1342⟩,(R Z2291 u124 124),Z3828⟩,⟨⟨(R u71 Z382 71),Z5441,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u93 Z1486 93),Z7653,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2552 113),(R Z4384 u100 100)⟩,⟨⟨Z904,(R Z5653 u100 100),Z904,Z904⟩,⟨(R Z1843 u52 52),Z7780,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u113 Z2933 113),Z4887⟩,⟨⟨Z1146,(R Z6828 u64 64),Z1146,Z1146⟩,(R u109 Z2116 109),Z3333,(R Z5030 u103 103)⟩⟩,⟨⟨⟨Z158,(R (R Z5173 u14 14) u78 78),Z158,Z158⟩,⟨(R Z1381 u11 11),Z7496,(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u45 Z2331 45),Z3874⟩,⟨⟨(R Z485 u14 14),Z5515,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1552 u78 78),(R Z7681 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2616 113),(R (R (R Z4752 u14 14) u78 78) u84 84)⟩,⟨⟨(R Z988 u67 67),(R Z5755 u100 100),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1957,(R Z7811 u64 64),Z1957,Z1957⟩,(R Z2995 u124 124),(R Z4939 u84 84)⟩,⟨⟨Z1201,Z6861,Z1201,Z1201⟩,Z2177,Z3536,(R (R (R Z5082 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5344 u84 84) u103 103),Z247,Z247⟩,⟨Z1418,(R Z7560 u64 64),Z1418,Z1418⟩,(R u16 Z2448 16),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R Z5546 u100 100),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7719 u52 52),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2749 56),(R Z4788 u84 84)⟩,⟨⟨(R u93 Z1076 93),Z6603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1983,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z4971 u103 103)⟩,⟨⟨(R u56 Z1217 56),Z6973,(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2218,Z3617,(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5380 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1440,(R Z7606 u52 52),Z1440,Z1440⟩,(R u113 Z2510 113),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u75 Z600 75),Z5593,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1763,Z7749,Z1763,Z1763⟩,(R u56 Z2797 56),(R Z4830 u103 103)⟩,⟨⟨Z1125,Z6801,Z1125,Z1125⟩,(R u56 Z2044 56),(R Z3205 u125 125),Z4997⟩,⟨⟨(R u29 Z1255 29),(R Z7016 u52 52),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u60 Z2250 60),Z3710,(R (R Z5125 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,Z7267,Z1348,Z1348⟩,(R u45 Z2297 45),Z3832⟩,⟨⟨(R u71 Z389 71),Z5458,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u29 Z1501 29),Z7660,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2556 113),(R Z4584 u100 100)⟩,⟨⟨Z929,Z5661,Z929,Z929⟩,⟨(R Z1920 u103 103),(R (R Z7786 u52 52) u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2958 60),(R (R Z4907 u14 14) u78 78)⟩,⟨⟨Z1170,Z6834,Z1170,Z1170⟩,Z2151,Z3352,Z5037⟩⟩,⟨⟨⟨Z162,(R (R Z5185 u14 14) u78 78),Z162,Z162⟩,⟨(R u75 Z1389 75),(R Z7506 u52 52),(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u45 Z2337 45),Z3878⟩,⟨⟨Z499,(R Z5524 u103 103),Z499,Z499⟩,⟨Z1606,Z7690,Z1606,Z1606⟩,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z994,(R Z5772 u100 100),Z994,Z994⟩,⟨Z1963,(R Z7820 u52 52),Z1963,Z1963⟩,(R u60 Z3009 60),(R Z4945 u84 84)⟩,⟨⟨(R u56 Z1205 56),Z6865,(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2182,Z3543,(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨Z276,(R Z5350 u84 84),Z276,Z276⟩,⟨(R u60 Z1422 60),(R Z7572 u52 52),(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2473,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨Z565,Z5553,Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7726 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2769,Z4799⟩,⟨⟨Z1091,Z6723,Z1091,Z1091⟩,(R Z2002 u7 7),(R u45 (R u29 Z3115 29) 45),Z4977⟩,⟨⟨(R u56 Z1221 56),Z6977,(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u75 Z2230 75),Z3639,(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨Z353,(R (R Z5392 u84 84) u103 103),Z353,Z353⟩,⟨(R Z1462 u124 124),(R (R Z7622 u52 52) u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2514 113),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨(R u16 Z794 16),Z5603,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z7758 u52 52) u64 64),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u56 Z2843 56),Z4838⟩,⟨⟨Z1133,Z6810,Z1133,Z1133⟩,(R u56 Z2049 56),(R Z3209 u125 125),(R Z5004 u103 103)⟩,⟨⟨(R u93 Z1292 93),(R Z7209 u52 52),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2254 60),Z3722,(R (R (R Z5130 u14 14) u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21539 ok21539)
