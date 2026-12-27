import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335320) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 7896071241543333707806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 129751902421006) (lf 1646665) (lf 1646665)) (lf 7047028777)) (node (node (lf 22541666230281) (lf 12886237248) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906349229) (lf 918829987132964910) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 17181229094) (lf 130306960629957) (lf 130306960629957)) (lf 16175194345)) (node (node (lf 9731956875) (lf 7084360451406527102992) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574692) (lf 85221278613512) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108004270019068102) (lf 1062957271447371844) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149)) (node (node (lf 118209782210711) (lf 117653516222488) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 8560027915313891016712) (lf 4094074925) (lf 4094074925)) (lf 15101296856) (lf 3342663))) (node (node (node (lf 1597587) (lf 963877533110681628) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447522) (lf 95668786282536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 17181081620) (lf 57729259970569) (lf 57729259970569)) (lf 15906726059)) (node (node (lf 900812293645844612) (lf 131948912214083) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040452239) (lf 8265060178308352278580) (lf 16040452239) (lf 16040452239)) (node (lf 15973531790) (lf 15838576720) (lf 15973531790) (lf 15973531790)) (lf 134706416615604)) (node (node (lf 44531361898509) (lf 117657408552976) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 13288824902) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 1153049061244076102) (lf 5973385289) (lf 5973385289)) (lf 3375385)) (node (node (lf 10330573011789929414664) (lf 7084324429206577840156) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 8707754990291166740488) (lf 12953575607) (lf 12953575607)) (lf 1925315) (lf 3359067))) (node (node (node (lf 13221568645) (lf 10603749406) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 7896125290236420390952) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 10066984982) (lf 128107668906121) (lf 128107668906121)) (lf 8855504637150434525356)) (node (node (lf 42334217805837) (lf 756683904919994384) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174653609) (lf 900825484228100160) (lf 16174653609) (lf 16174653609)) (node (lf 5704933395) (lf 130857722298476) (lf 5704933395) (lf 5704933395)) (lf 958569)) (node (node (lf 14161191059) (lf 900812289282998296) (lf 14161191059) (lf 14161191059)) (node (lf 450601) (lf 2097275) (lf 450601) (lf 450601)) (lf 1007711) (lf 3326245)) (node (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 82472767504396) (lf 581699) (lf 581699)) (lf 15638241477) (lf 3244397))) (node (node (node (lf 2617434119) (lf 13087637548) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 8855301941074556616748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162635) (lf 107763145932836) (lf 59928820162635) (lf 59928820162635)) (lf 16040911023)) (node (node (lf 112710479093893) (lf 6420178585559972954128) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 882796791798988838) (lf 65426915254295) (lf 65426915254295)) (lf 141303352131776)) (node (node (lf 810733704834072708) (lf 864791188308672536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 8707529810309797806088) (lf 1007679) (lf 1007679)) (lf 6241755165) (lf 3350935)) (node (node (lf 319523) (lf 8264898036627138740254) (lf 319523) (lf 319523)) (node (lf 918844288368394372) (lf 7969876222341210996748) (lf 918844288368394372) (lf 918844288368394372)) (lf 6912794663) (lf 900827137522073616)))) (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 112160789856286) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 17181032462) (lf 40136939708425) (lf 40136939708425)) (lf 132506789388489)) (node (node (lf 79791760533807327459983364) (lf 109956800512067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 127556503011396) (lf 990904631520952460) (lf 990904631520952460)) (lf 17248952557)) (node (node (lf 10671497359) (lf 7084369458605781860368) (lf 10671497359) (lf 10671497359)) (node (lf 1098981675319459988) (lf 882790748511567884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108003719927611542) (lf 8560262135479863541828) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244303)) (node (node (lf 963870385950048390) (lf 14362001432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 8560036922513145774088) (lf 12953559213) (lf 12953559213)) (lf 827427) (lf 3457357))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 972858889278717972) (lf 57730333745161) (lf 57730333745161)) (lf 62129722662957)) (node (node (lf 1006739467) (lf 1597524) (lf 1006739467) (lf 1006739467)) (node (lf 11745468585) (lf 123157382692916) (lf 11745468585) (lf 11745468585)) (node (lf 44535388905489) (lf 2097232) (lf 44535388905489) (lf 44535388905489)) (lf 2023543)) (node (node (lf 1225023080250851340) (lf 783712100156669976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107989974220161174) (lf 14496784472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 1062977062656868432) (lf 6510288921) (lf 6510288921)) (lf 3473693)) (node (node (lf 221195) (lf 6715398554930970476572) (lf 221195) (lf 221195)) (node (lf 12819292335) (lf 1044909887320621064) (lf 12819292335) (lf 12819292335)) (lf 8929278100447367282850) (lf 3318163))) (node (node (node (lf 11074183301) (lf 864783498371137576) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 8855401018067335692328) (lf 11342749833) (lf 11342749833)) (node (lf 8560262138234951729288) (lf 134150485868566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999)) (node (node (lf 95117487743115) (lf 918813493921251344) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953395345) (lf 8855355995265201438784) (lf 12953395345) (lf 12953395345)) (node (lf 1089988771729391762) (lf 135255903092846) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17249001711)) (node (node (lf 1220629) (lf 11274616856) (lf 1220629) (lf 1220629)) (node (lf 3557105689) (lf 107762542051396) (lf 3557105689) (lf 3557105689)) (lf 1810635) (lf 3260711)) (node (node (lf 990895282651873420) (lf 8855355975473992138780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630403) (lf 107761535320076) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 3375473))) (node (node (node (lf 10134560903) (lf 918829992434565166) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 112161729380396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162629) (lf 129753378816036) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257)) (node (node (lf 7526974222789667537028) (lf 86871082516496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 123158993305676) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 140748629082150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3219847)) (node (node (lf 47830836387863) (lf 105558753935384) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 90169080578056) (lf 1548459) (lf 1548459)) (lf 123160135041180) (lf 3506497)) (node (node (lf 1466531) (lf 7084324430306089467934) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 8560262104693537964044) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 9664225296)))) (node (node (node (node (lf 1138823) (lf 864780749122306076) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 131951999451166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745223) (lf 107762072190996) (lf 57730333745223) (lf 57730333745223)) (lf 1080992019110461640)) (node (node (lf 79791760605869320014209028) (lf 112155823800387) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11142328850567594852390) (lf 8264961099116549947444) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097415308) (lf 17181474884) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662547)) (node (node (lf 11745222795) (lf 8855301925681393827856) (lf 11745222795) (lf 11745222795)) (node (lf 3691307031) (lf 9933119508) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 972886377069412422) (lf 48934106603545) (lf 48934106603545)) (lf 3457297)) (node (node (lf 1677910037) (lf 6346391615862070296604) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 7969876220142187741192) (lf 12684992669) (lf 12684992669)) (lf 1990885) (lf 3391829))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 2483134469) (lf 2483134469)) (node (lf 2751782921) (lf 8855256902879259574312) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 9002983966861419020308) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873069)) (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (node (lf 12953444521) (lf 7896071254737473241142) (lf 12953444521) (lf 12953444521)) (node (lf 62128917192777) (lf 134154915053656) (lf 62128917192777) (lf 62128917192777)) (lf 16577781975)) (node (node (lf 9731956877) (lf 10469212184) (lf 9731956877) (lf 9731956877)) (node (lf 4362526773) (lf 15838576667) (lf 4362526773) (lf 4362526773)) (node (lf 15034163414) (lf 1108019656671526992) (lf 15034163414) (lf 15034163414)) (lf 3408159)) (node (node (lf 1269899) (lf 7527082315773431414812) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 140746615816200) (lf 1564847) (lf 1564847)) (lf 7047258149) (lf 3473761))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (node (lf 1044928033423917192) (lf 95669054717996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5167996939) (lf 972859988790345750) (lf 5167996939) (lf 5167996939)) (lf 16175194347)) (node (node (lf 112711552835723) (lf 1080943082922508304) (lf 112711552835723) (lf 112711552835723)) (node (lf 864786797510852752) (lf 12885590080) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 64327135043605) (lf 17181884534) (lf 64327135043605) (lf 64327135043605)) (lf 140753999085758)) (node (node (lf 46732801155093) (lf 95663149137944) (lf 46732801155093) (lf 46732801155093)) (node (lf 532521) (lf 76974940848136) (lf 532521) (lf 532521)) (lf 1663131) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 10469670940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 127552744914956) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041038983332) (lf 3252619))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 11208351879) (lf 11208351879)) (node (lf 11611234469) (lf 131952938975276) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 17181212708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1657386792662171752)) (node (node (lf 7527046286980976582788) (lf 8855193839290336739344) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7852171301) (lf 15033172052) (lf 7852171301) (lf 7852171301)) (node (lf 119311441748167) (lf 1153051258119880742) (lf 119311441748167) (lf 119311441748167)) (lf 3514795)) (node (node (lf 47832447049751) (lf 109956800512024) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 9127460872) (lf 1564827) (lf 1564827)) (lf 1843297) (lf 3195205)) (node (node (lf 88255274414894044227608610) (lf 7084333437505344225310) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 82472901722126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959) (lf 92369915805720)))) (node (node (node (node (lf 1204363) (lf 918823944650850332) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 94569274638376) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 127553281785876) (lf 57729796874309) (lf 57729796874309)) (lf 1080992019110232232)) (node (node (lf 110512261177481) (lf 1080976073842098252) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745452175) (lf 8855301945472603127860) (lf 11745452175) (lf 11745452175)) (node (lf 16040648847) (lf 135253218738246) (lf 16040648847) (lf 16040648847)) (lf 16309182643)) (node (node (lf 11745353871) (lf 8855337954478412857360) (lf 11745353871) (lf 11745353871)) (node (lf 100617327796375) (lf 11007123492) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401625) (lf 1107994367903793222) (lf 5973401625) (lf 5973401625)) (lf 3277077)) (node (node (lf 1677893641) (lf 8855148809891132719132) (lf 1677893641) (lf 1677893641)) (node (lf 4362592287) (lf 1153029265873731592) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3359063))) (node (node (node (lf 4630814725) (lf 918841536971112478) (lf 4630814725) (lf 4630814725)) (node (lf 7046766629) (lf 105564391079976) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147913) (lf 1153055654958497812) (lf 128106595147913) (lf 128106595147913)) (lf 132507057627309)) (node (node (lf 24740152582149) (lf 16107462768) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174817455) (lf 112162400469046) (lf 16174817455) (lf 16174817455)) (node (lf 12396644407632368042000) (lf 130857453863016) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986913385)) (node (node (lf 1543675923) (lf 783718697226534936) (lf 1543675923) (lf 1543675923)) (node (lf 4362526761) (lf 16509747227) (lf 4362526761) (lf 4362526761)) (node (lf 761939) (lf 1153051262549065832) (lf 761939) (lf 761939)) (lf 3178789)) (node (node (lf 10478164998020038606868) (lf 100066027552796) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559295) (lf 8707908112678497615880) (lf 17248559295) (lf 17248559295)) (lf 7852564517) (lf 3178857))) (node (node (node (lf 4764803079) (lf 864785697394393132) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 8707908120375079010326) (lf 1925323) (lf 1925323)) (lf 16175194287)) (node (node (lf 95118293082253) (lf 7084252365015470014480) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475363504272) (lf 131954281152576) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1761367) (lf 8560262117887677497380) (lf 1761367) (lf 1761367)) (lf 17248952545)) (node (node (lf 99516339626117) (lf 864790088797028376) (lf 99516339626117) (lf 99516339626117)) (node (lf 516157) (lf 81372987424776) (lf 516157) (lf 516157)) (lf 6510321741) (lf 3277113)) (node (node (lf 87421510402190) (lf 6420223629252828135454) (lf 87421510402190) (lf 87421510402190)) (node (lf 125907840344261) (lf 135249326424076) (lf 125907840344261) (lf 125907840344261)) (lf 7449927751) (lf 3219847))) (node (node (node (lf 13356032135) (lf 100061195821110) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 819750795330633774) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 127554489745446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 132507192107241)) (node (node (lf 25840603750407) (lf 7084324422609508073488) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915996881045) (lf 131956428636256) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 8707755023276515573828) (lf 135804250415255) (lf 135804250415255)) (lf 3227913)) (node (node (lf 118208171532435) (lf 112155823800344) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 135249057988616) (lf 1548349) (lf 1548349)) (lf 1585320401457315920) (lf 3162439)) (node (node (lf 99517413531813) (lf 7084369466302363254814) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 108861181181966) (lf 13490512007) (lf 13490512007)) (lf 7584161895) (lf 5637693464))))) (node (node (node (node (node (lf 90119) (lf 548888) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 105563719991326) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 130851414065166) (lf 44535120453701) (lf 44535120453701)) (lf 108807456308923179341512744)) (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218125) (lf 112161863598126) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 108864805060676) (lf 121509793800333) (lf 121509793800333)) (lf 17248952559)) (node (node (lf 87420906365063) (lf 7527082309176361648144) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574676) (lf 1044920334828765192) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 972895731106496662) (lf 1098986069003206724) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301)) (node (node (lf 819742003734659206) (lf 688152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 1153011673687425032) (lf 4094074909) (lf 4094074909)) (lf 17181712604) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992627228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 6715425583125804515368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 9002893894868871446548) (lf 57730333810761) (lf 57730333810761)) (lf 16040943787)) (node (node (lf 900812294115631238) (lf 131954482479188) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403384971407) (lf 112162266251316) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 15972810832) (lf 130855441318030) (lf 130855441318030)) (lf 16443654324)) (node (node (lf 44531361898505) (lf 123154966773776) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 13288562758) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 1044953867785797712) (lf 5973385241) (lf 5973385241)) (lf 3375389)) (node (node (lf 237595) (lf 7527046286976412385308) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 9002902895471056437256) (lf 12953575599) (lf 12953575599)) (lf 1925283) (lf 3391835))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (node (lf 11342766217) (lf 8855355982071061905448) (lf 11342766217) (lf 11342766217)) (node (lf 1044953874296258756) (lf 118757322850326) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1080994218401956012)) (node (node (lf 81000833945388945089052676) (lf 810727101253746704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953428113) (lf 109964048269376) (lf 12953428113) (lf 12953428113)) (node (lf 16309215443) (lf 134156257230956) (lf 16309215443) (lf 16309215443)) (lf 958553)) (node (node (lf 12013723795) (lf 963862685005709336) (lf 12013723795) (lf 12013723795)) (node (lf 450585) (lf 747687708499165220) (lf 450585) (lf 450585)) (lf 680011) (lf 3162407)) (node (node (lf 846763051944411276) (lf 900805693018800156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614467) (lf 8707538819708075819020) (lf 614467) (lf 614467)) (lf 15638241445) (lf 3309933))) (node (node (node (lf 4764917767) (lf 810743601377476654) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 11006509092) (lf 44535388921869) (lf 44535388921869)) (lf 1958063)) (node (node (lf 112711552835717) (lf 7084261372214724771856) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 131954818023496) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003847) (lf 891803991053746214) (lf 65426781003847) (lf 65426781003847)) (lf 3162371)) (node (node (lf 98966516703364) (lf 900819985864507416) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558540946620442) (lf 9002677715489687502856) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15101305037) (lf 3375425)) (node (node (lf 1351843) (lf 8855193846986918133790) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 972854491232206860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 918841536031588368)))) (node (node (node (node (lf 1204357) (lf 756694358065217564) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 10603888670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1098956382189256718) (lf 48933703852103) (lf 48933703852103)) (lf 132506789388457)) (node (node (lf 79791760605864921497911300) (lf 1080973874818842696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 129755526299716) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248952553)) (node (node (lf 11745239183) (lf 7527091316375616405520) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 85221547048972) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8707836088069808390212) (lf 1777753) (lf 1777753)) (lf 3375377)) (node (node (lf 963870386419851398) (lf 15033171992) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559197) (lf 1153012773199069192) (lf 12953559197) (lf 12953559197)) (lf 843843) (lf 3178833))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 7084369471799921393704) (lf 2751782949) (lf 2751782949)) (node (lf 99135164195684672269221896) (lf 1044916484390387732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129722466349)) (node (node (lf 80396297311661228071944203) (lf 1080981571400237142) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953444525) (lf 131953475846196) (lf 12953444525) (lf 12953444525)) (node (lf 62128917192781) (lf 127557845188696) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 1225023080250851336) (lf 864776894657298456) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107986125593821334) (lf 14496522328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 140753058463824) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 1062924286098538504) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3375457))) (node (node (node (lf 13221666949) (lf 918826693899681832) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 117659019165736) (lf 15637749925) (lf 15637749925)) (node (lf 1044953874296258696) (lf 135249997512726) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1648379043718709350)) (node (node (lf 112709673787531) (lf 79170474541072) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174817449) (lf 112163071557696) (lf 16174817449) (lf 16174817449)) (node (lf 64327403610181) (lf 17181818990) (lf 64327403610181) (lf 64327403610181)) (lf 17249001663)) (node (node (lf 46731190509587) (lf 963864884028997656) (lf 46731190509587) (lf 46731190509587)) (node (lf 434217) (lf 127553751547984) (lf 434217) (lf 434217)) (lf 1810587) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 112160655638556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 108861046964236) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 3408241))) (node (node (node (lf 11208302727) (lf 963865988708352046) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 11543412780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 130852890460196) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489)) (node (node (lf 7527046280383705464964) (lf 6715371526736136437776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 131955086458956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 8560262118987189125158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 47832447000599) (lf 963875879145439256) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 91268592222216) (lf 1548443) (lf 1548443)) (lf 6510338135) (lf 3522881)) (node (node (lf 1351717) (lf 7527046288075924013086) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 8707836057283482812428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16577847527) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 864776894858919964) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 6420241649148895789096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 108861583835156) (lf 48933166964745) (lf 48933166964745)) (lf 1080992019110461608)) (node (node (lf 110512261111943) (lf 112163272949836) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328842320922066958) (lf 864790090139303988) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040681671) (lf 13288210502) (lf 16040681671) (lf 16040681671)) (lf 16443662515)) (node (node (lf 96217938911367) (lf 105562780467216) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986405415) (lf 1098959681194197012) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348809) (lf 1044943972181082182) (lf 53332287348809) (lf 53332287348809)) (lf 3522833)) (node (node (lf 1677910025) (lf 6641539521041959993372) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 8560172030501967134728) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 3424597))) (node (node (node (lf 4630618117) (lf 810737553727979550) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 100066832859176) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 8707908119275567382548) (lf 110514274869385) (lf 110514274869385)) (lf 130307900154029)) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 11745435793) (lf 105565330604086) (lf 11745435793) (lf 11745435793)) (node (lf 53331750363153) (lf 135254426697816) (lf 53331750363153) (lf 53331750363153)) (lf 16577781943)) (node (node (lf 9731956873) (lf 756691601501437976) (lf 9731956873) (lf 9731956873)) (node (lf 3691421737) (lf 15838961772) (lf 3691421737) (lf 3691421737)) (node (lf 14564376776) (lf 8707908156658962727000) (lf 14564376776) (lf 14564376776)) (lf 3440927)) (node (node (lf 1286173) (lf 98966515908636) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 8560262102494514708488) (lf 1564831) (lf 1564831)) (lf 7315693637) (lf 3490145))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 1062931982679932950) (lf 1679563) (lf 1679563)) (lf 16175194343)) (node (node (lf 86321394720901) (lf 9663873040) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080969475363537064) (lf 8265105220901695832128) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 102762974726248130400632900) (lf 7969741127546529169444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17181884606)) (node (node (lf 46732801187861) (lf 963865983540641816) (lf 46732801187861) (lf 46732801187861)) (node (lf 532505) (lf 7969624018563054534664) (lf 532505) (lf 532505)) (lf 120960373571738) (lf 3506477)) (node (node (lf 10551960982613777399830) (lf 117658213859356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926090784102505085681668) (lf 129751768203276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449944167) (lf 3424633))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 11611234445) (lf 98967723868206) (lf 11611234445) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 108862791794726) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657386792662171728)) (node (node (lf 1171471) (lf 92368640737296) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 16107044948) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 891820483728162884) (lf 119311441748119) (lf 119311441748119)) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 963880277192015896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466539) (lf 118756383326216) (lf 1466539) (lf 1466539)) (lf 12986944728738600517712) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 783713202218582046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 90169483231246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577781927) (lf 98966985670680)))) (node (node (node (node (lf 1335435) (lf 918820090991370268) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 7084333443002902364200) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 129752305074196) (lf 44535120437257) (lf 44535120437257)) (lf 1080992018976014504)) (node (node (lf 756683911430455428) (lf 13691543628) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (node (lf 15973564614) (lf 17181491270) (lf 15973564614) (lf 15973564614)) (lf 2007157)) (node (node (lf 6420178585566483398790) (lf 8855355968876922372112) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968418983) (lf 11141341222) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 140750776565830) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 48929945329673) (lf 86871887822876) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 891787498379329544) (lf 4228309039) (lf 4228309039)) (lf 1892547) (lf 3408215))) (node (node (node (lf 9463472261) (lf 86867056287774) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7896107275837910876200) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 91269531746326) (lf 128107668906181) (lf 128107668906181)) (lf 130307497500845)) (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174669969) (lf 12214501430) (lf 16174669969) (lf 16174669969)) (node (lf 12396716465226405969936) (lf 134155988795496) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 974965)) (node (node (lf 82814444134824463330082835) (lf 810740295393411096) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362526745) (lf 16510050422) (lf 4362526745) (lf 4362526745)) (node (lf 761931) (lf 1153055660595642472) (lf 761931) (lf 761931)) (lf 3195173)) (node (node (lf 10478164998020038606860) (lf 7527136358968959959068) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559293) (lf 1153049057083326472) (lf 17248559293) (lf 17248559293)) (lf 6778560549) (lf 3211625))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 7084369473998944649260) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 1153049058022850582) (lf 1663115) (lf 1663115)) (lf 1958123)) (node (node (lf 112710479126669) (lf 702640712344371216) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475229286544) (lf 8855355999663247949896) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 48934106587207) (lf 1153040262869221412) (lf 48934106587207) (lf 48934106587207)) (lf 17248952513)) (node (node (lf 85771907383428) (lf 900818886352863256) (lf 85771907383428) (lf 85771907383428)) (node (lf 499755) (lf 7305577260705321746440) (lf 499755) (lf 499755)) (lf 6510321693) (lf 3359035)) (node (node (lf 104464276209814) (lf 6641584558137745408030) (lf 104464276209814) (lf 104464276209814)) (node (lf 112713432342661) (lf 17181016076) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611185293) (lf 100067235512366) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114897932) (lf 129753513033766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 141303419363565)) (node (node (lf 9961448974183116652550) (lf 8855211853688846254096) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859460773) (lf 10402988040) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164807) (lf 9002902928456405270596) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 118209782145171) (lf 963882476215304216) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 17180983304) (lf 4362575925) (lf 4362575925)) (lf 1585320401323098192) (lf 3211591)) (node (node (lf 99517145063557) (lf 7527091324072197799966) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 9530114062) (lf 15503909063) (lf 15503909063)) (lf 7584161865) (lf 117660831105048))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 109961766567966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964805) (lf 134149948997646) (lf 48933166964805) (lf 48933166964805)) (lf 132506789404873)) (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 963865983540953134) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 13153992772) (lf 130305886822541) (lf 130305886822541)) (lf 141303419347177)) (node (node (lf 9731956871) (lf 810727103401459728) (lf 9731956871) (lf 9731956871)) (node (lf 1098977826827436180) (lf 10403020812) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108004270019068054) (lf 1107993268392165444) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293453)) (node (node (lf 963857191810515078) (lf 1008923970718318616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 747672310303211528) (lf 4094009373) (lf 4094009373)) (lf 17181712600) (lf 3457353))) (node (node (node (lf 1089541) (lf 1080971123422527516) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 7084360464600666636328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 891794095449096212) (lf 48933703852041) (lf 48933703852041)) (lf 1071986469458493610)) (node (node (lf 900812294115631236) (lf 1335380) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 131403384938639) (lf 12080283700) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 16375513168) (lf 53331750395977) (lf 53331750395977)) (lf 134706416615604)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 1269840) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 1062968266563715152) (lf 6510288969) (lf 6510288969)) (lf 3391773)) (node (node (lf 253979) (lf 8855211860285916020764) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1153030365385375752) (lf 12953575583) (lf 12953575583)) (lf 1990851) (lf 3440987))) (node (node (node (lf 11074117765) (lf 774711505823563816) (lf 11074117765) (lf 11074117765)) (node (lf 15637749927) (lf 112161460944936) (lf 15637749927) (lf 15637749927)) (node (lf 972888033719779464) (lf 127553416003606) (lf 972888033719779464) (lf 972888033719779464)) (lf 1067481769849749676)) (node (node (lf 81000834017446539126980612) (lf 819734300642705424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174817453) (lf 918839882737614912) (lf 16174817453) (lf 16174817453)) (node (lf 14430134419) (lf 135255768875116) (lf 14430134419) (lf 14430134419)) (lf 860249)) (node (node (lf 14161207443) (lf 1008898681950502936) (lf 14161207443) (lf 14161207443)) (node (lf 4362510361) (lf 1044925283906158628) (lf 4362510361) (lf 4362510361)) (lf 104576584825608356753915930) (lf 3211559)) (node (node (lf 990878240020267148) (lf 109961632350236) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 90169349013516) (lf 680003) (lf 680003)) (lf 16443613413) (lf 3285391))) (node (node (node (lf 4765048839) (lf 819750800632234030) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 118758262374436) (lf 59928551710789) (lf 59928551710789)) (lf 1974385)) (node (node (lf 112711552966797) (lf 7526983229984559317008) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 13690896460) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 1062940778772955174) (lf 65426780905495) (lf 65426780905495)) (lf 3187075)) (node (node (lf 1237015) (lf 1008906378532012056) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 82472499068936) (lf 1564861) (lf 1564861)) (lf 15101304989) (lf 3408193)) (node (node (lf 1368227) (lf 92369580261406) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 1062926485121794060) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577798375) (lf 1080971122617221136)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 1107963581578215438) (lf 57729796874311) (lf 57729796874311)) (lf 128108474212521)) (node (node (lf 79791760605869319544422404) (lf 13422362691) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 131953073193006) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 134153572876356) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1153054011731837160)) (node (node (lf 96217938911371) (lf 100065222246416) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691405351) (lf 10403037198) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348821) (lf 1153040265016705092) (lf 53332287348821) (lf 53332287348821)) (lf 3408145)) (node (node (lf 7896026205551422750854) (lf 16107044888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 7305793433487435923464) (lf 12685058221) (lf 12685058221)) (lf 1892581) (lf 3211601))) (node (node (node (lf 4630585349) (lf 756694358199435294) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 7379517376979811090472) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 1098959680724140052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 110016382146554406048989228)) (node (node (lf 9597722763) (lf 14362001443) (lf 9597722763) (lf 9597722763)) (node (lf 11745468561) (lf 7379562420672666271798) (lf 11745468561) (lf 11745468561)) (node (lf 53331750395921) (lf 129756868477016) (lf 53331750395921) (lf 53331750395921)) (lf 16577880279)) (node (node (lf 1225023080250834952) (lf 900805692213133336) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220062870) (lf 15570526312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509769) (lf 1099008059235991632) (lf 123709622509769) (lf 123709622509769)) (lf 3522845)) (node (node (lf 1302683) (lf 7084360458003596869660) (lf 1302683) (lf 1302683)) (node (lf 1564855) (lf 1098953083654373384) (lf 1564855) (lf 1564855)) (lf 7315726437) (lf 3408225))) (node (node (node (lf 13221798021) (lf 1008898686447255592) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 123156577386536) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296242312) (lf 17181098006) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1648378493627318318)) (node (node (lf 95118293049483) (lf 963849490866044944) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174620817) (lf 963875879145603136) (lf 16174620817) (lf 16174620817)) (node (lf 48933972254741) (lf 135256305746036) (lf 48933972254741) (lf 48933972254741)) (lf 17248936127)) (node (node (lf 29139004497941) (lf 1080958476085461016) (lf 29139004497941) (lf 29139004497941)) (node (lf 434201) (lf 17181139024) (lf 434201) (lf 434201)) (lf 1728715) (lf 3326247)) (node (node (lf 1302559) (lf 1008892084881096732) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 9395896332) (lf 1728707) (lf 1728707)) (lf 16443547813) (lf 3457393))) (node (node (node (lf 13355786375) (lf 1008901984982138926) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 117659287601196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 134151425392676) (lf 59928820162573) (lf 59928820162573)) (lf 62129722695761)) (node (node (lf 7527046286980976582794) (lf 7084306408210998558736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 1008923970718318676) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 1153040263003439142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3449251)) (node (node (lf 30238650327059) (lf 1008911876090232856) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 107761266884616) (lf 1564851) (lf 1564851)) (lf 6510338079) (lf 3547567)) (node (node (lf 29140078370853) (lf 94568603549726) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 1153049057351761932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040911047) (lf 85766403489816)))) (node (node (node (node (lf 1335431) (lf 900805692213452828) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7527046293573482151976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 9932767252) (lf 57729259986953) (lf 57729259986953)) (lf 8855486620552901755048)) (node (node (lf 92918464454789) (lf 963882483530252364) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594852366) (lf 7896071253637961613364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13624729743) (lf 118760544075846) (lf 13624729743) (lf 13624729743)) (lf 16577880275)) (node (node (lf 10671480967) (lf 7527172381168909221904) (lf 10671480967) (lf 10671480967)) (node (lf 7986405399) (lf 10403102742) (lf 7986405399) (lf 7986405399)) (node (lf 6510288983) (lf 1062958370958999622) (lf 6510288983) (lf 6510288983)) (lf 3490067)) (node (node (lf 48929945346057) (lf 7526983236581629083676) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592311) (lf 8707745983091911983112) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3473749))) (node (node (node (lf 2483200005) (lf 819744752982736926) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 7896071247040891846696) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 1153049057888632852) (lf 128107668906183) (lf 128107668906183)) (lf 132507057823949)) (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174669993) (lf 7896125297933001785398) (lf 16174669993) (lf 16174669993)) (node (lf 62127843385361) (lf 17181638744) (lf 62127843385361) (lf 62127843385361)) (lf 16577650871)) (node (node (lf 9731940489) (lf 783713199668314136) (lf 9731940489) (lf 9731940489)) (node (lf 3691421721) (lf 15838699628) (lf 3691421721) (lf 3691421721)) (node (lf 15034163400) (lf 1153049062452035672) (lf 15034163400) (lf 15034163400)) (lf 3473695)) (node (node (lf 10478020865789331144716) (lf 7527091322972686172188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 8707836055084459556872) (lf 1581121) (lf 1581121)) (lf 7315693605) (lf 3514795))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 7084360466799689891884) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1098960780235767830) (lf 15772262603) (lf 15772262603)) (lf 1974511)) (node (node (lf 95117487743109) (lf 5829873768000938803216) (lf 95117487743109) (lf 95117487743109)) (node (lf 1080959579624636560) (lf 117660629778496) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 102762089264516544363790356) (lf 8560036937906308562980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17181819070)) (node (node (lf 83418980840614172431630340) (lf 11677319192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 335897) (lf 8707493781512778776584) (lf 335897) (lf 335897)) (lf 1810525) (lf 3359023)) (node (node (lf 10551960982613777399822) (lf 123155772080156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 130851279847436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 3449251))) (node (node (node (lf 11208417415) (lf 918833290969448500) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 7084369475098456277038) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 11140726822) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1657386792662138960)) (node (node (lf 25840603766799) (lf 6641602564839673528336) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 123159664394326) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 7969885260326791331908) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 84023517546404981246148614) (lf 1080973869248479256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 127552476479496) (lf 1466523) (lf 1466523)) (lf 1585320401457348696) (lf 3293509)) (node (node (lf 88255274414891845003001860) (lf 95668115193886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 91268994875406) (lf 14430052551) (lf 14430052551)) (lf 15503777959) (lf 112161125400600)))) (node (node (node (node (lf 1597579) (lf 918841536836894748) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 7527055300772736909352) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 134150351650836) (lf 57730333745221) (lf 57730333745221)) (lf 7449976939)) (node (node (lf 900799099506311300) (lf 13690830915) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 900818887158333492) (lf 11745419407) (lf 11745419407)) (node (lf 13557612686) (lf 14496235600) (lf 13557612686) (lf 13557612686)) (lf 7852433461)) (node (node (lf 1187857) (lf 112159850332176) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 13154607172) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 8560262136579375169606) (lf 6510288981) (lf 6510288981)) (lf 3211543)) (node (node (lf 5972893717) (lf 6420223628153316507676) (lf 5972893717) (lf 5972893717)) (node (lf 4228309023) (lf 7969885227341442498568) (lf 4228309023) (lf 4228309023)) (lf 1892515) (lf 3424599))) (node (node (node (lf 10000343173) (lf 1080971123556745246) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 8855337967672552390696) (lf 7046766601) (lf 7046766601)) (node (lf 119310502109321) (lf 107762206408726) (lf 119310502109321) (lf 119310502109321)) (lf 1080994218402152652)) (node (node (lf 42333143965709) (lf 16107724912) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953428137) (lf 123157516910646) (lf 12953428137) (lf 12953428137)) (node (lf 1728595) (lf 135255500439656) (lf 1728595) (lf 1728595)) (lf 974953)) (node (node (lf 10134659219) (lf 819747494782369816) (lf 10134659219) (lf 10134659219)) (node (lf 532535) (lf 16509788278) (lf 532535) (lf 532535)) (node (lf 778323) (lf 1153056760107286632) (lf 778323) (lf 778323)) (lf 3260709)) (node (node (lf 85837127663780156267462668) (lf 864776895999770652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922748) (lf 78074720927756) (lf 140750441922748) (lf 140750441922748)) (lf 15906709733) (lf 3309929))) (node (node (node (lf 2617368583) (lf 11544059948) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 9003074039953478221846) (lf 1679437) (lf 1679437)) (lf 16040943791)) (node (node (lf 112711552868493) (lf 85771570872336) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 112163608428616) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1153049058962374692) (lf 65426915254343) (lf 65426915254343)) (lf 17248821441)) (node (node (lf 98966516703378) (lf 1008905279020367896) (lf 98966516703378) (lf 98966516703378)) (node (lf 1007677) (lf 666607517010395144) (lf 1007677) (lf 1007677)) (lf 6241820749) (lf 3473723)) (node (node (lf 104464276209806) (lf 6715371534432717832222) (lf 104464276209806) (lf 104464276209806)) (node (lf 125907840311429) (lf 1153011673955860492) (lf 125907840311429) (lf 125907840311429)) (lf 7986798663) (lf 3383707))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 7527136368864564609070) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 130853024677926) (lf 130305886871749) (lf 130305886871749)) (lf 16175194349)) (node (node (lf 87420906365067) (lf 94567664025616) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 738675560167014408) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 972885277557784644) (lf 135804116164759) (lf 135804116164759)) (lf 3326217)) (node (node (lf 100615985488007) (lf 1080976068271767576) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 6125057697579801018376) (lf 4362575917) (lf 4362575917)) (lf 141302345474265) (lf 3227975)) (node (node (lf 125906229469349) (lf 100066161770526) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 118756785979406) (lf 14430036103) (lf 14430036103)) (lf 7584161833) (lf 131954482479128))))) (node (node (node (node (node (lf 1106053) (lf 734173611149213724) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 7896125284738862252062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 135249460641806) (lf 57729259987013) (lf 57729259987013)) (lf 128108608430249)) (node (node (lf 79790579942186610048679940) (lf 918844280247222339) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884109) (lf 11677630510) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 118760409858116) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175177961)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857884217955877012) (lf 9396248588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270018969750) (lf 140750642348100) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162383)) (node (node (lf 963870386419851410) (lf 1080981565829988376) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559221) (lf 7969741112153366380552) (lf 12953559221) (lf 12953559221)) (lf 843877) (lf 3391821))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8264952085320225423400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 8560181044298291658772) (lf 57729796874249) (lf 57729796874249)) (lf 1941613)) (node (node (lf 1138699) (lf 688195) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 117659824472116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 16509747280) (lf 62127843418185) (lf 62127843418185)) (lf 16443539636)) (node (node (lf 1224988445433233416) (lf 711654505045000216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220161190) (lf 1007696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 140751984590928) (lf 53332287234073) (lf 53332287234073)) (lf 3440925)) (node (node (lf 221203) (lf 94568469331996) (lf 221203) (lf 221203)) (node (lf 1581247) (lf 972852292208951304) (lf 1581247) (lf 1581247)) (lf 1990819) (lf 3539291))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 11274977320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 129752439291926) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080994217999302828)) (node (node (lf 86321394720907) (lf 900799095143333904) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174653585) (lf 7896125303430559924288) (lf 16174653585) (lf 16174653585)) (node (lf 16309182611) (lf 17181802604) (lf 16309182611) (lf 16309182611)) (lf 1693418338862825560)) (node (node (lf 7748434236364146507923) (lf 1080956277062172696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532533) (lf 1044926383417786406) (lf 532533) (lf 532533)) (lf 1810643) (lf 3227943)) (node (node (lf 990895282651873428) (lf 918820091528314908) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1614019) (lf 91268860657676) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3342703))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 918828887621337132) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 42336231399437) (lf 127554355527716) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946281)) (node (node (lf 6346382602072256233604) (lf 7895918111459421437968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 117661435084876) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151174) (lf 1098969576328790054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 30238650343447) (lf 12214255640) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 675614716265152520) (lf 1548467) (lf 1548467)) (lf 14832738461) (lf 3473729)) (node (node (lf 1400995) (lf 6715389548831227346974) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 140746884251660) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15638257863) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 123155906297886) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 82473304375316) (lf 44535120453641) (lf 44535120453641)) (lf 132506789159081)) (node (node (lf 79791760605869320014209030) (lf 13423370312) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11142112669538808283150) (lf 7084369478396991160372) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854107422429315212) (lf 135253084520516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 10671480971) (lf 864770298930003984) (lf 10671480971) (lf 10671480971)) (node (lf 4228309031) (lf 10403086356) (lf 4228309031) (lf 4228309031)) (node (lf 5973401685) (lf 1153049061109858372) (lf 5973401685) (lf 5973401685)) (lf 3440913)) (node (node (lf 13745439023113) (lf 6198817663272125448220) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 882780299124572168) (lf 12685058205) (lf 12685058205)) (lf 1925349) (lf 3244369))) (node (node (node (lf 1409392645) (lf 774708756708950046) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 8264961092519480180776) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125765) (lf 140747421122580) (lf 119310502125765) (lf 119310502125765)) (lf 132507057873101)) (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (node (lf 16174669997) (lf 7527136373262611120182) (lf 16174669997) (lf 16174669997)) (node (lf 62127843418129) (lf 130856380121176) (lf 62127843418129) (lf 62127843418129)) (lf 16577880247)) (node (node (lf 79724190736521) (lf 1080949679992307736) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 15570264168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 140753326932048) (lf 123159866687688) (lf 123159866687688)) (lf 3359007)) (node (node (lf 1269907) (lf 7379508363183486566428) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 1107960283043332104) (lf 12819226783) (lf 12819226783)) (lf 7047258181) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637749897) (lf 131952670539816) (lf 15637749897) (lf 15637749897)) (node (lf 1663051) (lf 882787995705966614) (lf 1663051) (lf 1663051)) (lf 16175194347)) (node (node (lf 112710479093899) (lf 1008885487810838544) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817425) (lf 1080969471202066496) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610133) (lf 17181868148) (lf 64327403610133) (lf 64327403610133)) (lf 17181884654)) (node (node (lf 46731190542357) (lf 11543085080) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362412057) (lf 140753058881640) (lf 4362412057) (lf 4362412057)) (lf 1728667) (lf 3391789)) (node (node (lf 10551816850382935736334) (lf 1080949679992766492) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 118756651761676) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 3482023))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 123156845821996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 135250937036836) (lf 59928551661581) (lf 59928551661581)) (lf 13577312605488510992464)) (node (node (lf 7527046286980775231620) (lf 7379454313390888255504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557072917) (lf 14362001492) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 1153049059096592422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3482023)) (node (node (lf 30238650327047) (lf 12885426200) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564843) (lf 108860778528776) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 6715398556030482104350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 1153051256375050252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040911015) (lf 107212852920344)))) (node (node (node (node (lf 1597575) (lf 900827138327379996) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 7895981175048344272936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 118757188632596) (lf 48933703852101) (lf 48933703852101)) (lf 1049465172316979368)) (node (node (lf 110512261111941) (lf 1080976068271767619) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142328850567594819598) (lf 8265006135112823734324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040681615) (lf 127556637229126) (lf 16040681615) (lf 16040681615)) (lf 16577880243)) (node (node (lf 11745222791) (lf 900799095949033488) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 10067337238) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 1098987168514834502) (lf 53332287348761) (lf 53332287348761)) (lf 3178773)) (node (node (lf 5972893719) (lf 711654508668895260) (lf 5972893719) (lf 5972893719)) (node (lf 4362592303) (lf 9002893888271801679880) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3539285))) (node (node (node (lf 4630683653) (lf 864780749256523806) (lf 4630683653) (lf 4630683653)) (node (lf 2751766537) (lf 8265006128515753967656) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125705) (lf 9003074038853966594068) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823917)) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 12953444497) (lf 8855355989767643299894) (lf 12953444497) (lf 12953444497)) (node (lf 62128917192721) (lf 129757942218856) (lf 62128917192721) (lf 62128917192721)) (lf 1112522164304265398)) (node (node (lf 79724123619464) (lf 10603446296) (lf 79724123619464) (lf 79724123619464)) (node (lf 450613) (lf 16375832692) (lf 450613) (lf 450613)) (node (lf 778333) (lf 1153055659521900632) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 819740899725983772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028284) (lf 1153040260990173192) (lf 175926223028284) (lf 175926223028284)) (lf 7852564549) (lf 3539297))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 140747555340310) (lf 13758980235) (lf 13758980235)) (lf 16175194287)) (node (node (lf 112709673787525) (lf 6641530507245635469328) (lf 112709673787525) (lf 112709673787525)) (node (lf 1080969475363537040) (lf 123158187999296) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 102762974726248130400632852) (lf 1153012775078117412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16510730430)) (node (node (lf 99516339626131) (lf 819754091852234776) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056562061215858712) (lf 78074452492296) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 6510321749) (lf 3457327)) (node (node (lf 855771350710796430) (lf 131951865233436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 134149814779916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274535) (lf 3187075))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 7527091332868290822190) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 118758396592166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657386792527921232)) (node (node (lf 25840603750411) (lf 6715389541134645952528) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441649815) (lf 8560181070686570725444) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 100615985488019) (lf 13422362648) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295240175770) (lf 129751499767816) (lf 855787295240175770) (lf 855787295240175770)) (lf 1585320401457348688) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 98966650126366) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 107761669537806) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 112163272884248)))) (node (node (node (node (lf 1335443) (lf 107212853379100) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 8855220874082240544808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 135249863294996) (lf 48933166948361) (lf 48933166948361)) (lf 16040960235)) (node (node (lf 7379454313395251101828) (lf 13691805772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (node (lf 15973564558) (lf 15570108496) (lf 15973564558) (lf 15973564558)) (lf 16443654372)) (node (node (lf 9346855575561) (lf 9664364560) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 13154345028) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 8707908146763358076998) (lf 53332287332377) (lf 53332287332377)) (lf 3277079)) (node (node (lf 5972893705) (lf 92369446043676) (lf 5972893705) (lf 5972893705)) (node (lf 4228243487) (lf 8560181037701221892104) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3539287))) (node (node (node (lf 11074084997) (lf 10940039198) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 109962437656616) (lf 11342766245) (lf 11342766245)) (node (lf 128106595131529) (lf 108861718052886) (lf 128106595131529) (lf 128106595131529)) (lf 1080994218402152620)) (node (node (lf 42334217707533) (lf 702640708586242064) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611218065) (lf 131953610063926) (lf 11611218065) (lf 11611218065)) (node (lf 5839167571) (lf 17181769832) (lf 5839167571) (lf 5839167571)) (lf 7852597337)) (node (node (lf 12013707411) (lf 864783491727163416) (lf 12013707411) (lf 12013707411)) (node (lf 3691323417) (lf 2097307) (lf 3691323417) (lf 3691323417)) (node (lf 778315) (lf 1153056760912593012) (lf 778315) (lf 778315)) (lf 3309861)) (node (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 81373255860236) (lf 565315) (lf 565315)) (lf 16443580645) (lf 3342697))) (node (node (node (lf 4764852231) (lf 11543273516) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 7527136367765052981292) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 91270471270436) (lf 44535388921925) (lf 44535388921925)) (lf 1958119)) (node (node (lf 95118293049477) (lf 6346391609265000529936) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 13422461000) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1153051257985663012) (lf 48934106488855) (lf 48934106488855)) (lf 141303419248833)) (node (node (lf 98966046916740) (lf 12080021528) (lf 98966046916740) (lf 98966046916740)) (node (lf 516139) (lf 8559955857719852957704) (lf 516139) (lf 516139)) (lf 6241820701) (lf 3506491)) (node (node (lf 303139) (lf 7084306415907579953182) (lf 303139) (lf 303139)) (node (lf 1026932878649893058) (lf 1153012773467504652) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7986798631) (lf 878287698908119056))) (node (node (node (lf 13745036271623) (lf 918839888039215168) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992653) (lf 105564793733166) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 135251071254566) (lf 112713566560397) (lf 112713566560397)) (lf 141303419363561)) (node (node (lf 96216999387275) (lf 95667175669776) (lf 96216999387275) (lf 96216999387275)) (node (lf 846776247694688404) (lf 747682759421771784) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116066455) (lf 1044942872669454404) (lf 135804116066455) (lf 135804116066455)) (lf 3358987)) (node (node (lf 118208171532423) (lf 13690830872) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 7969732104954111623176) (lf 4362575901) (lf 4362575901)) (lf 140752589652184) (lf 3293511)) (node (node (lf 99517413499013) (lf 7527136360068471586846) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 127552879132686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 62129453998121) (lf 286744))))))
set_option maxRecDepth 524288 in
private def p24559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d32737c3c707c91df671e83f08e1303ec384877c8ee316fc2f286128bbf1dc43ec80650bbd1c6e3eb871a9cdb16242c38e6b86220852734c54d0a01120e1e380470905399e229849e811f07840474e658b82184a0edc1db1bf938862f383c9086a3882731c29d1b4138f671e877e890712141f1447f890611fc2a94e5b8b82396a6d1c3c90bca10d46d14e618bb20fba190c2450d0e184a18dc31b06420dda72fc4310c2908960f282249cbb179c2188e498b82185a2efc77b1bcd0c4e72480888123078402b808f8bbe0c4a000c08f0002024272dc4310c2139661df802d07ad392e1e38e4a9caf38cc31e4e558e4a1cc2729c25f06ed375e6eb87709ca306fc0b04e4f805a38c2725c04b1c9539360f085e10429392e21d83e49c931bf4723c7610f02379a722c29f1b41390e1d9847a84ff09fc13983769c8336043bd4e3f8d6e17ac6d54e3d8f521d2a71dc283090a03aa71cc4f30aa538de6e387b89c6b18fc719c59f0d3d38c61df85b709960f5a6e2c3c908663712717c4cd07ad38b629a83f50a6138ae2e58dcc9aaf0f1c6ab4e29811a1bee3d486fa9c4f01a4050432d8be201b41ff432b86560db41964e25807604bc6fd4e238b7e185a01ac1df00691d1e3a387098fa21c22710c4f707fd1f16005800703051d2600381848e3f078411882131bbe02321b3c1e102720644188821502ea1d243e2871e86131104051430586120d9c1824e1f87ea14026bfc0791afd387632a86ce9b1b0ec46c64e1b875a1b4a70cc03b01360044075418b8332067c60b41878316004c0c34e179c2e08f411b8c669c2f2dd411c8b689c2b0e642b68dac9c270d541a889589c23114c24e46a78d4e305c0c88c428d4f06740cb8c0e8d471a9c2c886a28c8f00640678d588c87191c2c786428ea31f3c3a84e0f8d3a2b42706c4a1093602cc08d4e0b84aa0a52704c0ad01cd381e0878022844f0eac1d782269c0b0ea41924e03827a06123dfc7610f7d38062e38d709bff04f40af4dfd815a046a6fdc0ad01d50bae6b683770d2e0baa6b3c1ad1ace154a6fcc1e51bef17cc1134df58ac616026f9c5811be3152424d4def878e158c1f34ded878e172c1f341dd875e07720e4c1ab039137ae05680e89ba7079c12c80228ef301646e9431386260852372c6f50dca1de41f74de9802a16a26f3c5e107df0f041f743df878e0f7a6f2c3c100ca0fc26f1c2df06ed37860ad83069bbf1d0c37a4ddd828a13cc2644ddb920e1a7448f4dd981161cee39d8dd78fb21bda6eac7430f71374e1e083ef011637463bc87d70de91e4e3ea87929b9f198c08d849c9b9b0f1c21e8dc580820f92349c5a90d2a154a240c5710dc111f62e2867b0c7a1a4c240863f1b8a1b2423e85810d3e16646e58b3b0d7a2cb26e5c43b0c2137166a5867b1b8a11f26e4c5e30c2537161ba81af0dc20e242e286a704fa0bfc6e0c04b02b51a4e2e2867b0c7a18fc3668dc11b8a0a0413a83770d261a7a3e9c1df1aea07da376c6ed0fa50f561df83d487d70f041f54dc78fae1de26e2c54b0aa21222001c003018907ce0ef81f29b8701a404e4dc18b8a19ec6dfc2830c7d36f6036849c9b770efc2d7841907a911f62e2847d09021a7c6dcc6910aa500d617785b1006a07d26dbc2570162046a6dac13d02b503c61d986d481db03b400480f09b5b36b42ba4db38d6a1b4a6d8c1a5073a059c0e94daf8aee36b61db87b30f6a1da223dc1ad03b511d623a853b08f536ae36e8163874e1b520aec4eb1af61cca052c15d0016058a051c0a5000e028a6d4c04b07c11ba637b86e7800a1ba43734da587621b5a639c5c107bd014602a805700b2014c0288da517f230fc639829d1b42325c6d585f31b5136ae6d08c9703ca089c1918da98d7a32626d3c5b103e5369609280551882049402b805300a22fec63a829d1b42362c64f83230d7a329a6d1c4f507fd36860f285e9048a088a6cfc2df064d3676025815e9b3704f40c447598f8a1d623bac7a90ee936663ec873a8e831a3c35b46eb8dd61d0205ac1b10169365e2b18d9188a61222379c7370aee1bcc3db472f9b221cba6cac2270bde17cc36b4d93827a060a6a4c5651a9136463ee87aa8d43167c3504d8f8932324a0eec1ad023207726bcc1ab1af1363633186d49b1707942fa82269b130e241de4d878db62b5a381c7d10e0535de0d58d768e331f1438c4d858d1e1a7a6c1c563091136063ec87709aff17d411247c18f821f443b947998fba1e626bec7250f591d3e3ed874e9af71bb43ce4d798ace35de1c581c89aeb1dd43d4873e9a97159c6a54d738ee21f643dd4d718c3e18fa65dc5e50c21186e36086c31955186630c858d0c351f3665886c519751bbe37787cc9adf03840e44d6d83ce07a41bb4d6b8dde1c440944d698eca1c963ed87249acf05140ed4d6587960f342a94d638a1e12fc26b4d61897e13aa6afc2df1abb095c1c683769ab712f42a94d59839207141c7815e9aaf172c1f247438fae1d0a3b5c6f30ed51d5e3e787568eab1f743aa4d55827a008a6a9c1ad03b935460d28399076e07546a7c7631a9b1f743974d4b835603946a4c39103911cae1bf81a3076e02ec3b481bb0de31bc43954d47834602ec0dd8d458252350e39287db0e19071e0d581c68af7068c2ad837f037115e60d2856d0732074a29bc57b0a6e15e26a0c4590935) (q (ReplayFast.packedGroup 6 0x39ba7a4c4f10aa51c6638c81f49e8f067c000427784ee0dda71bc5d31c6d3d160268f089aaf012c6ab4f43886239ba784c2411e113d0624a85529e770bc479d4f3f8b7e184279ec5bb07a93cee2dc81f49c7b16ec71e4f398bb2009c09287789e6f11543124f3585be0ca238cc71902a93cce2ed82129e633b5437a4f2f8b8210ec30b4ddf8bb6015c091828d0116377c1094f2d8bce3cae21a86169e5301d47844f278bea088a730c0531cc237440444f2580d60282791c311127935ce1ea8d730c053c8601b82ef03e9389e220803f049a389a78fc0610622085278ec7930eb93c6e2e682089e330b7c1d483289e2f170c21c85e70c2d3c56126803f00d63c22789c5c3040d3c462e08dc49e1f00e42dd8f0b05de3c363bb86eb03e93c2e26683d69daf3b5c3014ec58bc63b12784c5e90b86089411182091abe081a783c5cf04113c162e782069e0701041f04f0180d2026a77fcd99066e07d277ec06b0486026a38cc7190e793bee020843f013d3b8e2b381c69d5b00e42d886030f7636046cc83d503e611741318e249d4700e475181f48923175c11a82128917122c2a484909c5f00dc7714dcb8bea042c11147dd827a3ab470142a5854a1f723c6c02302ee046a34bcdcb1b0d18862638697028d05ce09c819102e509e613c8621015d12ee019846b09751e2e2ba86ff0f5912ee25d878d0f1636046e38e2e9df304f46ce4ef785be0bfa77ac5f304453bce2a8849c9de3165c31e4eef8c4602be05782609ddb117c37f49878a5214544c34eeb874a354a774c5e30b7a19e43094ee78ace3b226ddc4691b753b963408dc89dc713341e94e1985063862770c28b05a93b7e2de86129dbb0eb41bb4edb8e4a15ea6fbc0611bed3abe01d8eae9db314a428a88cc9c6f0fbc3358e369daf1ee476acdc71bcd3b4e2b184869b0f00cc6c34ed18b6e0f5a767c5c107c53b3616f83009d9701ac121809e9d930e2c0e34ec785c2051a762c67f0c213b0e123806b013d3b0617281469d7f00cc2ea8d871c820fc275ec24300d6351a75dc5c71d393ae634586189d6301b43ea4e898bc6128273cc5c11cdd39d61d581d68f531ea42504e6d88ae02d271ec46b07a938be73c83d49b9735cc6d349738a2a14a44b94da78b5e180a6cace3d1c99361e2358dba9adf153424e40c7818e008a3a3c565038903ee07d87470425356633f86189a8f0a7c3eec5ef04451f6e1d98d528fb306140c483ab1aa51f5e2fa83fe8fab179c1ff47d181ee1b9a326c05d0c991c7e02b871e8f9f06ac6ac47cd870a351a3bec0650ef911f630f847c8f6b07946ca461b8c361f323d9c0711d611ea62f18e888f4f018473643218b7a0c823d2c0651ce9077e0ef8da68f4717046e547a18db2361a0dcc1a30371073e0d281ce83ab06940ea478f8ace35ba0f8c1df03e107de0ef81f683df077c0f741f583be07d20ddc1a3037506f60d181bc836b068c0da41b7834606da1e9c3bf07a5074e0d281d283a306940e8421783c2085a108c1e104210fc61e083f08427078410943f387820fca3b6c41d1c5d1cde3b687368e5b1db439647138eda1c4a09dc7b502751d863da87b28dfb1d8437e477f8f521dfa382c7a90e091e263e787888f0b1f3c3c247118f9e1c423c1c7d50f051bfe3ed86fe8f0f1f6c3c347158fba1c52055c7dd01551d7e3e8878e8e031f6438040058fae00122a2c7a70a891d763d285448e2b1e842a246ff8f4615121b1c75f06c51b8e3ae836282771c5409d40ab8dfe02aa002c6e3000938d62e28e349d6f167c31f4e6180be398275ac5650b0139360328e4c844f07941134ddd879a37726f3c0651bcd00d611c80349b530f1c6d44c73878e31ca6a4c1ab1a91051e0d7814684c3079c130422383ca088a110c1e50441070e0d581c2838b06ac0e241cb8356072a105c1e3041508260f18208840b078c102420783c6081a10fc1e5043d0f861e383e087cf0f1c1f343ff87920ffa264c3cd099107660d681d883af06b40eb43e3878e0f8a745c5f11d15398e0388e629b670eb46d94d8b80f2362a759c37306de0c9a758c2430266027a757c13501353ab607e80229d5701ac0f28243053a088a754c549093d0a1e14383769c5f00dc7174ea78032039a196c437079213d41964ea58a921272241c5c70905357e1d48d5e9d470bb40af474d8ec21d326fbc2331bed3a8608d82d11bfa0b640588e9f8d120a2274ec453091937566ea86029d37187c6a04e379c6e180a74cc54d0a113a5e229849a8c8f159c32347918fb61e42717c3bf0b5e38ba735c1410aa50f5e1df83d6842b078410a4df783c2175c73546e58baa1b92191c07503ca0c8c6fb4e958baa0fba749c02903360232748c11100451e762a2879d0faa1e923dfc6fd0f7e180a747c6631b493a362b18e869c4301dc7104e8b879201dc27f83fe86cf01841b34e89849e3a22326c1e10bb60a3430e82150f8e1932744c6810c293a1e22985528e0f1f5c3834e85807a02823e3c74d0ec21f1a725c5c11c950f961e3804707c93a0e05380fa9d031b642c1475b8fba1d6c1b14e5b8bce396a73fc7091cc139f673b80888efb137c3be4e7b8b7a187c33c86409cf3161c1f74e778dfa1d843c083ed87820fb23bec3c1046217843be8e7586223932739c03d0139391e0328e471c9935fe0f28d7e9ce300f404d4e479c8e) (ReplayFast.packedGroup 6 0x1efe21387be8977100c25d4dd5881a375207dc05d01f53dbe2eb8ff88a7714ec7da49a380ae268a794c5571f1d1c6e118871a9cff017c73f4e37881a38da120c2411e511a5e20c86969d7f103475f46478012191a75dc4531d753dae2b5902e87df01641f74e3d8ade3f8271dc3831ed5014601380509b970e347b7497380f2372a018c0311c7906a60238e3a834f14944b9413b834e04ea055c1a9015541261c28fdea08f158c74e4f3d80723cf230ac2450c293c2e0328f0a9cbf179c72f4e4f883e393a822c0691c053d3603b8f4c8f1f06ac3c750198b964062782c04d1e093d761268f5c8faf01e43eb5043898616a27efc5611fbd41062af8fc2a0431584810503f8936154c81ec5f109f60ffa75dcebb09113e4e1d981090dae3e4c0ec503b8dc2363281cc1670af140de2b5855b0ae939d60c08e7482bb05740e94f5f83aa3d7c09550358ade05a40e9503381e60752818c1091aa540be2868d60a05b0ecc369502b8caa03c2814c4af02513da6094870b0e1a35343c38f6903a937e60388df8a03f407c24f502780963e02812c5670391408e37981d4a04302f40dd4ac18a3a2b0280fcdfd00e6126a80ec03f04923e8280dc22708f53a8e6cc8ea2a033012c1f343d7807216ec1eb4e578b8a395a786c04701dd37560328e36842737541094d758b7635d2179c5bb00720bca728c167162935d601c8d7485e739441798f0ca02f00e479e845d1cad405601c85bb03e5404e12082849bd3005c6f44d7587aa35d40f94e2991860664714873ea02318f4071863e9eb71a1471a4f218b763d6a461c5bb1e4122fe45f88c3029e235a45fc15302a222fa807cb332017171c023848507cd2d1e2d783d4850b01141424b4380923e82581c04d1f412bfe8058b0304662bfa57ecb4315fa08ac57f4b45968a403c5814b43846e08c45a14b45a0222d1c1168b44a02308d411d8b42a01f2bfc1178afca01b171c1ef500b847a08c45a346158d0e17a430a42858b920a141035007a016401c58d83218bd20c82803c2290456401a805c229165a08e4803d00716314026099849ca00f00fc7d04fed835e06c47f64fa184fa3e82749cdd71d251c662dc82f30e31401640680bb10a9240e39d803491eb23d4060890287df10241f74dd98b7600e46ec81f2a00715440d881ad02360a8424d5001847a064c0004fff845a022a7fec5db0cd61064117869681f70a342ed80fa9ff717c41ff4ff98b5a08d43014ff7886e126a7fac12516093c9e03c8f269fe7109c2d8823b0f7d3fc63a887669e73103c79c446788ce1c5230ac5bd0c291df6209877c9fdf065426f83f09fdb164c2ca80229fd70f2424d46e78872185a1e9c5e90c25052e6c086e702960f4a533c5970c21082e024820a85fb0bf40b049a38462067c04643f39c9a1d2c3bf83f28fa710044d187d307a9268e0d589a302a6299a7f4c56d1f8d3f9e2f482229fcb13d41944b0b8792128a584cb0b08da11a45844b0b961611bc5a44fe38baa1de27f0c16903a13f7e06081ba8c5f18bc31a85a89fbb156c7b54fdb87b611327ecc17902fe008a105c2fd04153f5e040812c9fab0eac0c0847a9fa70eac0be81d69fa3156c7e14fcf8ab63f0c6be85749f9b156c7e18d7d0aed3f2e29b81290e271c4c3db4fc981c2072a7e3c1d504df1cbc2ba426b84de0d6c1354fc581e6128a74cce9909453f0e1c280bb03753f0667f8ba90812344a7dfc10507fa12827decf4909393eee25f851109ad3ee61be8f8c9f6f01cc284420b8b9a082a7dac54308be13527d9c6d91f63195c1d886d4838b036c0e242218be608827d7c4c5028d3eb61fe8e109f5701c410f4fa984aa18ac7d3c0c104d93e966bf84a09f47116c05a4fa18b92081a350c5c50d4219027cfc69509913e762b28f969f3714744b84f99870e0ef27cbc6dd0b053e562b285828ea7158c74046f18ea61bc40de4f939d1612827c8c0db1af13e3e28e84d69f1b09541364f8b88a6121a32cc6590216127a7c4c4bf0a1e13aa7c1c45b1f0518de10e8e048c6318dc31885a89f0f07e417082fe9f0b195436a4f83820202d27c0c5c71cdd3dfe10d83249efb1b642c24f7b8442362c32f84a09ef317bc1104f778aca071a7b1c3911ec53dd639687969ec715947b14f738a3a270a7b8c5fd0ced3dbe0fc8300820f0ebc0834f6d8a2a14da7b5c14d03713da629f84769ecf159476442dd85ba1d6a7b2c3810aba03040a981bc820f041c6a94f6381b20722102c5c3040935de2b28d769ec315940e44f5f8e221cd21f8c057082617840468dd107e13d762e1803f040d3ac621c8eb09cbf170472f4f5b83323c8439d80009c6300e479d8d751c6107060218161035607042a94d5580de3552785c5e104251b8e3118376892316c401586f70dea36643a181df03ea12441c082550dc50146046805100011b8e2eb80570922085416e839b052a1d5c3714ed1887639ba728c4d11da10a9603882a48fa3010c72881611ada031a38dc19306220d5a2c5c029083e3c2a108c045040d05ce37a871b0e861bdc0f08f1f062204e42c582110fa205ca751c5bb1d4539460218e509eb301242e682fd04113d5e02383e08b9f173c02683e69eab12fc2a24f5384c20dda311c62304c13d46016808c9e9f05042644f4d89ee10bc3eb47bf804e174c092866b0f7e022a7a5c5cf009a))) (q (q (ReplayFast.packedGroup 6 0x152422d9072a29f13fc0c44f6f978e2f445a88bc5179a2f4c01585b103ea109c6cc87bb1edd188e058862295db148c5764fb99f721e82830d06101393f262b3838f1f9140fe81f905aa1c3114c85cc655093d2b4e4b6851915a542a62628552a11f0e3c0ac90b89ed3359485447a186fa0eda03fd08f0f421b8487087a100fe0e3c0d583a71ada22dc5378af91ed2445c22b864315d218ac2578ca09ed32bc43d08af921c229bc5458a0f073e453c57480bf1ed1453e03f90e10f4222dc08e83a7071e0b540d58d6d0ace1e3c32384531fc2154c0ab8023229e0b7c10d83270d5e1ad4264514f93160d0c55e4f698c563da222bc38f0356159c3c7864708ad43662c7869e8f43423c86c87a088af115c7f051458d3605247dd4211a29a084417f508fa1c24514847914ea29b0bfc2e68302a11f45347c283ad211d453e08e82d6a29b451456b514b8caa114c80f514787560c9a7bfc3ab1efd413e16f904ea28b01fc1c790e8a23f15bc288911e88ab11541bb513f807a056a7b4c0f51ed106d6850826c80ff275486c8ad700fe43841c381b515152e260378182836b29bc5c4898b04aa06d41a19146836b0e14180830303d605240da5137874e44da89ec25504cd436e23d810f1fb106d689e81b4a183019c04d5055808e3822829c3b71ad244c203fc07f1163262c1a98ad68c5337f40038e088a8711ec32a845320b63a2c24d44c185be436a055c4691e7901fe4ea8a8b228a414c89f898b15f2415486088b51162095434d82ed15e202ec1c2855f029e410429187290e4e1c443a88793024e09b413384d70056020403f862903ea150c26087390156001282ac3a520a9452625a812ca28f0b7c55e46778bf619da8a2d05322870e9489b51199e4e1282829ca8b074e283c89f89d504aa0e7c07a90c11a9a1d5482981cf051e05941069118a1db0e7c3aa90ed0529450635584bf0a1e05c427546e98dd20232860c723218144fe8708a6ea27b4284133513b816611647a94b8994de02ec4ea4b7d96fa08e45c45139870e1b6c1de51378db63e12887c5e3221d3f163c3871108ee04a42278fc482bb15bc0ae4d439a8604b2898c55f226144d66fe80071bd5128e6bf84a2a1970fd42814a37a196438c51b51338abe0dfc898c14f037144be0a78fbaa25b003c010815aa2570e941de5129817a06da05ac0cd0169449e1fb84a0a24b18c431285a8a247114c8865121841e3202838c0f520e1447e25f815ca23b198c153511b880e2e6a88cc2df064941860349060a22f11ec0378d52a22b0e340ac80df038509de13b81c2a22700ec04d41d79c0e075a888cdc90c26443e2f286d6a21b0fd424d510b80760272867d0cf17151b463098dc90bca1b42884c067013e441e004811aa20b17ec33a51038f8a3c02880c4c90aa543f687e90ff846e08c462f50fd96d608ac5b450fba1f608cc1188b74a1f731e411e8b6aa1f332b46578667195543de70390f585c20dda879cb8b046e335a878c23918bd43be1c681ff02b20bfa876c6490da943ae0348188a1d30e9c1de50e1a1c2439e5268355131543960058188844b01ac11250e386822af2870d0d9057a2b5a86fc0831ae93dfe0be8f7e94cf16f4533863ca1bb0ebc6ae4d618a22358286dc181065143661a9898aa1af0eb435a90c2a1ab01d474c50d381ca4212868cd6f0a05433e5c1822f177543368638188a197432c1a7833b145d432e4b28339128943261d987b4a0a7262c5458a0f20a62af2863c2e1027a0bfa862c6b50dad430e32a86d69ff30e347fc82fea18341045784ff18c563282338c6490ce1097e12f86249ed312bc2ae8f689f733fc47dc50bf87ea111218bc3170a82075285ed08d204142ee2b78d50a17307ec17f50b78d523a3a6a2c0bd1a8942d607a8d50a1671aa470e50b186fe4082857c655203d42b61fa84a0a123195c84850ab83d242023adc25b06ed0c5e0d28d4d0eaa0c5c3ad50a99c0e354a83fc0e520fd35ae6b58734a14f0764703c1151c0d40fe7338453022a40fa748c39f03a9044e08b8e90821b044c08650a589f214c2310c38f05c2055c18186210d3d3f260ac8fc8a14703d41cf90569ef73eac7bd50a18ea21ca284fcdfd000e37ea84ecd410942043c130509b8d3e0c0284cc0750445425e0d885510936127c1fc811aa12b1a7c181509382ae056401150918356114c2b3907b0935423e1a9833d12c942366b483b69a9f353c0ea508b82ae13223dac7b500e2354a844c3ad0dad421e21b849ca10b159c74e508386e60da4180410d821a008a585c3cb1615189622c8624a1030b840114317851e0c5c0e7507f8ace072a82cc6b320b1115e0ab802288ab115422b8260a0fb17c435b507b9b4a154c2f8869509f61ada83ccc9f18c608bc63a507797ea2fcc1178bfea0e7071c83981c8a0eb01147895073808603aa838c20f17e941be1718376a0db16442c686b6a0d73fe4183506986ee35b412d85a89fd70f2c7f550678136111a832c6550d19418e00c8188a0c3019c0ec505f8162098282ec64920b70ecc36b46618cc216a282cc6af0b513cde12d8f36a0af15bc0ea505581e6354a829c0f520a3059c0e7504f87560dda826c1710ade074a825c54d090d40be7828207007e11327fcc3730511194632886530b513f861c781c69f6b02fc7eb4f8f87ea141a0b9c06102e5) (ReplayFast.packedGroup 6 0xc4432651af871e06ac840cd6d21020dda108c38f03960844069836d05c20b8c36b80230be23efc35b51539db20fd448bc51d0a4a245a869c6db2372145428e83f51599426e2cc858d0d3d29961fc83fd034d09de0f181e914c901860308277212318e4869427780c2418413b86db058e0abc1608fc9a17203cc848903f1f9237e2848c0f3217227c44ef90b901e629d27e4d1c106a223cc2568a449bf3147450549f193e23fa253acfa3235d27c67d1839f073a29d2030c65500c20db44f8810502023fac6fc4fc781b640926fcc38f0262070c84981e314cb169c2ca909a93e301841d88277233e27c47e4856722961f3a4f8c0610d960ec41c980f320c209dc1c786db0caa15c485c9151213e07248b68547093638b42828a65193a239e7f48df911ce27c2532d14f207d149e5328527129d1f1e29487c70f423f1a6fcc8df095a27aa473c37d1bf236b42b588e693cf3fa429b89f10f6e1dac3d089e6a0e742e483991c1039e35343b183b70f4246d42568a689bf31e843b487610a6e12b450449f1956646f44f847c78ec635343e3856d03a91f1e28a8a0c80c3418413b838f03561b6c32a8d6d0dae470c344868b0f8e01848378299237d1f1e22990910ace452c2464061871e19548a891b10caa454424d80730be20ffc27a8e8b00c2192e8a78ac080c319543328cad1956310c657861d0ba616b432587c700c20a746fb8c7680c319546578c9d05a237e48a99107045231dc5e78b7300c21efa8e1c38f021604140808feb237e424c7f081c30a8e152406991b10936008c7458ec6a38315b41cc9022a37f0e3c0d5859f20be41ba8d7c35113c927a64f48fe9073a242452d91af155d27a64f488e3235e27fa81fc529207d27e61cf8fe893bf277c1a089f8a37b0e6c7f48a0293cf0cf44f343678bb60d9a8ddc3970f4227b28dcc6db1583149456051b1a21a41f424d51af895a02fc7e550b98ab2155c57250738a4a2812830c655075a06ac1c782df06ee418473390b9093e152422c907304fe0722839c261057641ca326cbfd195e31dc3268caca173116c85c50618caa0eb436b9061071e06ac6b682df06ee02c47f591af02ae008c0378071064946be16f838f0c4141860ac9061217215247f0506182b20eb41c781ab05be0ddc13b800700120a6408d80d3038540fe28e89689f8f14544a54fa38ada0e647e3427784ee1f6a475c34f067623aa310c3030d1e425213bd03f20c246c41d9865520b60e3c0d58d6d0c4209dc7f58e0684ef0e3c0d582e102ae09dc86346218c423fac7d14621a0da18848d78e06a363418481f838f03560ecc6b6865520b60b7c35791b106ee045484a81571fd6374a8a6c51d1301418688a903f83ba0e3c0d583b31ada195482d903f05be0ddc830914d2363195458591b0a29b043c82f85a10b1e381c5b58620a0c30b7c32a905b0d5e453281fc65520b60ecc0d590611f92114c2b38e672372443481f514f86a6427619e8966a0c30ecc6a983b30f6a195482d838f035635b48d686db021e453c8dc909d20c20b4434582511fd607f47ec86211c0d46e61c781ab1ada165c82f906f06ee1adc170859b1c0d3e8e70382e11f4542761c781ab076635b432a83f5213a3fac87b51b785c2381a8dac37d11f9453e1d9914f08f546ce25984ad15b9453e0058115021e195482d91ad071e453c8394a3b8a2a149451d51b183b22dac22d849ea29b0e3c0ac9095a29a4252831c01120c546be2d2859b0d6d19de25386769ad341246b487a0a35b04243ed4f8d818218ac7c651ab869629328d4c39f20690a4612a8290a34f0e948184ccf80fe333a8d2c3a71f31333e3518ccf22f745ec5544e29805a38a26f4d17d1bd216a2883c067220e02728b6d19f17111b8e00c82e50dc5391e2008e46a2d745b48b551a38b861b42875d16521d5468601f809aa33f0064009811aa33b114c243848b0a9609fa8cdcee9091546661158c629bd337a400e811aa00f401c1445197871243a283fc39120fd465630c8cbea3270e9423d49cd829a27328c8c0f3093d463e14182d68d2717c4349518d895204b28c5c0f3094146265748a6f0c562be28c3c1ab1ada159c3c784531ace3da28c2c185028a154a8c1c153183946061ee848aa2ff195482d517d8036005408d4f378d923cdc82c5171a2e20caa16ec39b05b945ee34e8af0a2f316a482c865f0dad0b9e173832685d30ba41bb5177803203a28bac37f076d42f61bf90bc939b05444e6517181e645c28b9c03b01d145c61068292a2df1ad4747471f8826178438f516d868e0d344b650c5875a43128b5ca9706a625727c6cf8d21423f7a8b4c6db1b19188e1cc87a085470a8c311429787320eda104c5c304110a4e14b835f0525459e1c1855f02a606e2826c39d20993c1e0268f06a2cb002c009809aa2c7011402182fea2c30df413450e59d964394075515f800e056a873c30300920c02765c011000e03aa458c03b1d95181630283f7088d01fe458807f0562439a8aec207007e0bfa8adc167188d128e25182a6a2b301b404f4b8b84662e2a8abc24b0609455608c90d188a6198c24f4faf87ea43427d1c1571f5d165e2cf85970d6d198612e8fa2840f0bfc8a682068cbb19743304b6b82fa05dc0114b6996ea2dac1178b689edf2f1c5e88b51046a3dba8a7d14f1be1454e8a5901f22a3)) (q (ReplayFast.packedGroup 6 0x7ee6c58073023606c40048495034e467c314857101e642e42b483e103f63d248358ac120c2454a17cc4951fd615c488681fb0ad2122c21983d904a2362c1d682e3a0b21b5a0fdc4951e8213241718db90d2a1b5c1b2815b0605069e31482290ae208fc12481fd03f6126c6a08e0d0a9a114c03785cf088e069c29785090d621ab46f441a7a33a140c0d341fb83fa467c314857100e6046c0d880b10c4a07ec7a5848b0ad23d042cc83fb098637a20fdc073023602c4312849503f607f48cf86290452443417c848b085e46740c2815b0d4e176628a914c85f312548868073023606c48be80f31fd615c485c85690b9e268422686d70a160e4c1d688e713cd080e36d8061022a1a2c34482030d6624f417c82af053a028c07982ed0bb1192e5bf87be8bb3195424d845301da15c43328f6f0a9a14d432585d921ae1f141f089e885f31acc32a849b08a6116c2a6866505da046c89a800700de019c03883e105f23dba2ecc5030bb228ec3df42f98ae214d428185d905f124f636d80610d121a2c08a82030d66195424d84530a9a03cc3328f4b127a0abc14e89e981da15c429a80a313d21364281816514ea2b048398df894eb32546558c9d18ee321c5e780651d7d27a687d82f8927b126c229855105a20e341388fc90f6b0b7c76e46b38caa126c229845b01e61acc3da82af022e195424d8453217215c449e809b0082110c285853121ae29d44f4493d8caa126c22990b90ae2112c285853121ae27a47d18e1713c91ed68cf811b05a244d40038067071a0a24223837307ce172c6f046b38936114c2e7844700ce4682101c6db00c204542b8868b0d1201cc35991b31afe080c3da8e8f0be23a2c1ff84f504bf028c70b90db195632746218c7716e6109c188819312c5080e03991b3092a19547f581e31e9624f474782af04be17c41ff86ad0b52080c7f68e0920f6122c2b4493d9e96078c03984951fd6467c80f811b05a2122c0d880b1040215a43128f410b320fec82147b59d420e3416846b38caa125488680730db6018408a85710d161a2471686b31afe061c3da838d055e467c75081ff2342056c35390fb0fe324f43e9c33d127d1ed632a82d11d1e46c4347861a8d6701cc32a82ed05be0eb4359838d055e36dc84b83768d6719541d686d70d5e15c47168495221a01cc7f582d1053a097c2a186b31d5e10cc04d916509160034012803d099215a482c8f410b562ccc5828b1d16322c3c1328b090fa51ace0798665089a192c7ed83d91c1241647b785d90f7e14a43f8464b81da3dbc2ec87c70f7d17665b4907922a22dfa2a1cf05028f468422641158d161a2432a80610db615c41d98119022a150c24d84531e6e1acc11482c101da051c2ec87b501da08a4128809d007a01042b885351616192c6328c87193a32bc8dc8bce961730646448c9718ce32ac2028f0e8bb3195424d84531a82416c7f5866521ae3efc17cc5710a5e069c64a8caf0bb247020a3c45301da08a42a6810f02320ecc0d68feb0ae2078c11f824903f6381c170913b05f2051c7ec8535034e4672359c5711e6e195424d845302320ecc7f582d116161acc1f083df0b963fe2359c6551fd60ecc08c82d116160e342b88f371a8204543598f7b218d2df65c0823d04662df25c0cb81045608dc5be4b8199aa08c45c04b7f99b22dfc117823b170d2dfe5bf823519a5336666c8bb3045a33aa863c1ad076635b482d85710a6a028c23d8e17218e062435886ad0b5216ac86d8c95195632746578dd518ed436e294852512812c2e0d6838d1ada09c40ff90f68d6706b41d982d1071a35b432a905b1fd615c486b82df0d662c2c82c827f044608040d3906b98ca2f3c6438cab237a327279bc6550936114c6a08115021e046482d83b31fd63cdc8db8fbf20d60f9c2ca90db20d941ae04b906b08953efe2e783b30d5e1acc8e183050b963efa8e1c115021e046402583e70b2a1e3423d51b7888641ae29884f908f53cde32a849b08a6416c1688f3720d61a3c83ec5cb0d3d41ae2e7838d1ff203a484182889ff30e34023804b20d53cde32a849b08a6111c8b9809b03fe00f47fc4b0ba1ae14c22a1c65520b60ecc345868900c22c2c79b8543058219541d9905b16161254886907d07b210bc6c2861aa33b2f3c3dfccab193a32bc63b8cad16e616b402b87bea0fb15c42458e09012e14c47ed4f3782320ecc36d82d10a8606b41d9838d1ada125432a905b0d123fac886919d07b20f6c79b8e07236241f4170868f04e20c028cec1ad071a35b4245919d01c646da585c495035a15c42b48f4116161a546b384c8a38332ac6438bcf0d2e32728dfcc9f0d8232928deccaf23733ff463b51b38caa435c1d683ff0d661b5a566c5150a3a2b322ccc3ff0b3213228a8c1251db141ce1cc9072a0c337e48d991c09f7f16a434f81e306092c2e27d8f409343125434947c7a07e37e41cc87c690cf02f44d046cb81ea219a13bc559141108462ac8aca80c341841c781ab0caa15c40308b0b0d16127c250854908b2116c8a882bb058e0b341308e2d04ee08448498fbf14ca41f43658cab0d7a32ca8a8c65500c2127c733838f23720b048a851b98caa018424f84a10d161a245858e6720c246e283ec6d720de41f28dccd7f08b615241c785711c5a3f848a881c904ee09ec849806d00ee299470b8c771886) (ReplayFast.packedGroup 6 0x16401481990119024611880908c3b1874333862c842f1d3410b4fe59afe3f943eb4f5180aa064c7a8501b805a36ea72cce77011937ee2d784211cb136566ca8de4808b011413d8693826237ea17ec3c90d25013602682fca02f009c092808a9fff11bc1ea4f5188423d427fcc9250c5624727f6c38b03853f7e334861d04ca18b2109c5d704253f761cb83b706b60a526d7c3990ada36ba171c3a905c53f6e0348e848e771cec79d4b83a1e608c41158b829f7f092c7df4fc980563ffa782c27b1e093efe13d90749bcb17846f2424d849a0a1256dc03903ed246e846857a92332b6c48c84a512352b6e25984ad15b5245625884b712293e4e009915e91e328f44a3808311e13dce3158a189edf14a429b4f3782ce0e740d34f0d8aca072a72ace3b1caa40d276ec6730dde1ec275fc56b0a2a15d2750c0711fcd3a7e2b791409d23158489446478356191a6dbc37f1b6d22c609a88b08cc30e0c7ee411182221982738c02b18c5124611a849082970efc0a54e338b8a405a3eec06f0fb91e36037878c85d306bc1744e1589ee2e02704cb9108322eca6f0c01902b536e61c281ba9b6f0e1453149978a3a265a675c0f513f133661cc903499ab01d47014cd381ea3a425c3d01921052e0603b83fe91db004400380e68a5f14bc2bb48c191da0d4c46049a193420f8250ac5a904b644924f8c9f1172228545d94b698b1a0ffa5abc36d06ca0c02587c019001603aa585c46f17992c260a0815a960b111c1e383d90b51270625684b313812a062108cfc94eb06b48274a659e9609ec2454a3ba126071a50dc37f037527c64f88d090812347250ac407173927c620a842119e927a62ac85571501279e2e28e330c89277e2df85c3060127762ab8ad0934301347fc49918ab6155c46d4973871e42ac181830103c6424a49ec39f034d239e0f181e504a10c8e2f983232035239605e89908fa7035c01146a785be1a561d683248c9b0e7c50d45438ab615644e5452780e2150a281c559123909be60a8c631e1e32120fdc009000e046a08ad05b07663a2c23d40fb871a41a2030c115059a045432a80fb1cce0414229849b03f646cc32c8695021203cc03086db0d121a2c16381310266122c7828b7d21b6051c4f889e483f704541668655022a03ec229849b07ea399c4b986890d1604c4099848b085e176428141478ab6155c4e840fb822a0b3432a811501f63e4c13784a100c21b6c344868b058e07ec09a806d236619345608e85028e142c0508df90f8a0e6435383b70eca1c94293897f1fbe24c2326c57100da14d4050803f11cd07ee08a826f058e1a2c34480fb00c21b6c32a84a103f63e4c24f845b0ae214d409b80ef000e011402191b30f8a2df435390db0fa6193246fc5251ee503ee08a82cd01f52356559904d15a91f1e28e8aee8f7f0dfc2e6c51513a503ee32a811504de12841fa857100c21a2c15d82c70bb2127c22d84a107f2150c71687bf026a03ec81785cd0c351efe2268f0d026d1a568d98d8a84df0454166826e8c970e7c53e43799a22348c20a8ba684df195408a810b020a150c1bc813302621a2c34485710a6a09ba2a1cf7b1dea4222137c26f0a0732ac5b9919d046a31da1bcc11502661a2c085810901e642e436d83790896142c2b8853121ae27c41734379822a042c79385711c5a0fd408a813302620b1c3458689021203cc36d86550cca0bb422685cf1ede1f1c325430786da0d9418342e793be0d4419e89dc84bf0eb435782e683f707ec6bf414786fe0df44d3411580c2195408a8e6709421f6c0a382c1056a03b412f8183049201b41bc8437065a39cc36b836d06ca0bfa1bcc1150caa1b6c0308e6709421a2c3ed8147058203b415a825f03060924121849f08b61164130855101f6434c2818379217237e48a7856d0732435c6d787c702421b145e845038f6a453a12fc6db2172454c48991b51c2a238447288d511be080e1cb8d688307140c2a182031799051e08a85710caa12847168655022a128436d80610d121a2c0a387bf055e3c9c1c68e670fb6127c22d85510d2a03a48b982730016001c02387b5089a060c12f46958caa045425086db00c21a2434581470f7e0abc793838d0cca0bb474f80fb06e60dbc8a986d70d2a01b473886208f7f15c432a8e6709420b440768e2d0caa128473387bf1afe435c47385d98a521762473ccad193a2f3c6328cab08da099411c8a148f7f195425083b10cca0bb4153837306d203ec8a9869500da1ace738915c8d2b3dbc28181210407047c5b840fb97fa32746578bcf18ca32ac63b8121015208bc07d414780c204542b886551cce12843458689028e0abc0768e2d0405150e090812316a1080e32a8e670b9e12842a182030c4a09bc53291b31afd1896036803f013d150e1fc8542828f15c432a8115094238b40a3452f8e5e074a281cbfb177a04945ab41478db60b440ff827b0caa04542508f271cce173c3458689028e080c8ac826fa1f6436a101ccad17fa32745e78c87195611b409084191229051e32a81150942399c2e7868b07f2051a0fdd0d70fad069e2b6826f03a5045603086db0caa1a24345811504060b0415a81a703f63834033807104a10be605f80bb132907ee32a82c1056a069c8cf917d0c5201cc08d8009036202c431282f92366362c0fd848b1cde172c1288e730609)))) (q (q (ReplayFast.packedGroup 6 0x1f863f087e317c611a45f047e388da11bc67e47e19a4a2fac2358d0a8fbf156c1bf8dac8e2b03045e44617896e14da2d2cedb0f59168611b8e288b370eb436a45938d5214ea2b4c3a11e6914ee1d386d68a2b31fc664828d180d0f368c58fe887971c943d68f6e87930e1489843c7a19e08b411d8cee81d302ec5ed40998a5215d2001c0031fd5008620684271719000e32a8002803b12fc0a7853b0e29005e2568ca8801f35f43304003801e22dc1e68003113e12ac45e400381320f340078017116e000c1e383cb09120f240988e10800722f42588003111d005e45b87e10fc624640018616801f0f3404c83c90042005c1e583c719ea003c28a801d104a207440484a7034a205c24e852d01e61fbc40f9089030a208471e855d162e30f42b784bf1dda1cc200ec00f079a026400e852d19ea44b41e3856901d220146088469183503a60108017030a20e444987f70b4a225200ec099079a003c00e8cf507920f1c44784a7112644b46088403182500762cd8593003a222c3089068803b20f467a8021002e14b489687fd11460614455814f0b49003e67a83cd001e007430b83b32062158c07485a1225a1f7c3f584af113d1f7e44c88a30ffa1f9405e814f177d16863ef881c8ad316842c9863d0a2b158c6df448f8d563daa1e6c5690a2a003c1e583c7003a0f3467a848f1da603ba1e6c82b079a145404c850b116e14dc3db876b110a210c311886090a7214c36086bb1a79214e69f86bd1a7520ae4298569079a145404c850b10e222dc41590f71616331a415c5370f5a1c94415913b110921c61d986170a2a003c00e8cf5206241ec24748538ad20f3428a809910a615f437048539aca2ccc4388b0a8ad314542d085930c7d0f361e68ca8891f16842c9863f091e158c5858ca0891f16842c9863f07960f1c6b2848f16162cca1e6c51510a61b742b488b70132142c1e688a90a6e1eb439287eb10c2410441545698b42164c31f8569161632321e6d1a70dba22dc42981470a2a16842c9863f0d92026428583c9078e0f342988537108614243d6816509161c940d380b706b206ec4154b0b917a2184315889e90e30f2c1e3848690a743dc67a80990a6a214c2cd859307920f1c1648613088e0f241e5900890a71454007801d01d616842c98641078e2c2c44f45158132214c67a8515058614d415e8c0e8a2b214c67a86e110e20f1c68385150b42164c48c80d90c7a2f9c697846f113d21c64298cf50dc202641d9847b214a40b2429c09920c2198c04c882b10a622dc28585370f6e1dac442837f076e0e5c43848538c92026445e88b70a16214a607c59b0b260f2400b800f078e303a429c5370f621bbc33a85fd057a214a585cc85161632827c6c0dd1b2d3b7676e8536842f085c3c04c0f8c26419a5c8c3851f1914561e583c70ace039424444e19ad6075204cc515172222dc2cd859307920f1c27084450886184c04c90968fc724643f18ffe8a2b32745c888b719521b246078514a2830e648ba47e389561f8a89dc8050af5373e2ad8dce9fff22642568fff0fc9373e1bf8dae92330f2400b83cb003a373c24d47e18fc21f94259888a8fc312dc25887e0922b24642558914a26b10545c7512980c23e12892c397076d446e2988cb48f9b156c3e6472f8e5e15ca87bc1ab0ace35923fdc72f1edd145629485150ff5135e8b38f7509ad43ce1e88c84a1a70e1c86941c58ace0712869c2df0605431e16f83a1064935f66be85368fc712dc3f148939126053c3fb48059152053c40250898fde20840b48808a0eb32c41788c649b7f16842c983cb078e121c6df8488972341d45c890890b091386270888ea0eb2e442cd859320ea18423efc825095e1f7a83ac59307920f1c2228b910b36093c309461787960f3430b50738c562f4a67ac1ab20e932365998d649723138444783c9078e110a30bc1ad0aa513862708c8d08162e448398616991b0f1c5c883c919052e462708405083a105c1e49073192d185e1e483c70c2e33dc2118cf28c2f10442058cfe89c313841e38617191a093c5c84c8d8792325230bc3c9192a10042cd85930c2e0f1c5c8cb9119fa101c6914b91881a100c68444e189c22e42607c3c9079a14025c8c3c9078e303c5c88b9d08062e9a607c3c9078e303c207841b19e9303e1e483c719fa1024688452f8ada0e7429745a582d2303a001c8a90ac622dc64685a50b261a7c45e90d3218e1eb43928002a1a7158c29840038ace20ac22e84010aaa0f24010800f078e13640ad8805029e44c46098c11183a06dc1c285b7006630541ea84b70ede1dcc6e3870300060fb2863c50b0aaa15d429b856d108632348d69097917a12dc3f550898cfe3faa83dc56301d141d62b28d64a0e732a4200859b0b261a2c308506987920f1c8348c83081a3222834c4030832325a270c4e107920f1c834506b8842446a834d069171a102c5c75069882e10145cd44e1883e1382830cb2520c232a2646c3c907963232830c57d1ac93ffe1e483cb02121272646c655093513861e483c7084a104c67944df80a6048c213808a89bb01540158193046e0232267c5b31ffd13362668c3f09c23262266c4df09ba312a265c4cd1822132c60e44cd899e133464645df8806177c055504f88763d2a25dc05f024212ea821c05f1d293ffe0198ffea05f12fc78e8fba8c5b) (q (ReplayFast.packedGroup 6 0x12dc51e4bbd8aae291a5a8c47b1a5e1f6a326c3990c992cde0f381e9074e0dda435c1e51902078c638828d18120b1c166813302622dec5ed8ca9045a015c7f98845197e09943438cc6831b21944188015003e0634435817118992c6625390f292370dfc1cc856d1b9e0edc0908d4e91cf15b460984b70de522960f281e3178a2f1c5de8bd117aa0a34117884690af0dfc48d480f901e02ec42b48778706408243ac52d1f1d21ce296858090c73514858484b982620de07a8d6a90670ee4405c80111011a960f281e318fa31ac1178cb882c321dc00f800d02c2209c74985950b4e1a948c188a490030d4c40047f38db240aa365c1e503c62df234fc52d0b091a562b68d648b7306b41d98d6c89fb13d42504327864e2172265c22908ff16742ca8612864f22e4315889a856b10646b9425183ca005400f81e9030a451c0c441bf897a135205cc11d001a005400d80b910961a7c34d8251037e22dc073824f0d822f420dfc8770d3e1a6c05c811d001a007c0f1801b05da0ad407380eb0b721a5483a81bf06ca057c3f941bf835607940f48327064a35b427e81ab0d3606fc23f84cb11491a560f2800d003e07a40af87f306ca0c9c27c83248b7304740f180b90d3e0ad400d800d01d6114c07385670356007c2d39100856b0bc45e2425183ca07a434a81e310960794128869f045202e400a830b056a2f145e38b510b720bc401581f50e721cfc3a186fb1c9a02445e58bd91b463a2c5e7840113450ad608e884b0d3e1a6c00680150036039c07588b7056a21dc006801b01ce20cc40586ca90670ac41a38880856b078c0f28251023a16742ca81e90c220ad43408833064e0eac8be8e6690673a2c74b47f3801a006c0738ee301d51b2e0f281e304a2183c16b469f8d9616542d3869e8d97006c0068015023a02e45eb80e7116e202c3f98873075245f46028833068e1b2c41b4833906603d443148738036003400a88b703c631b459b81e703d20ddc0df8c1d05de21da3f9c01b001a005445b880b03c631b459b81e703d20eac1bb81bf183a0bbc43983530fe5212e425884e909b1b64426484b817220ac0f2801503c63abc87e482b83ca078c5e2822b178d202e0d58e288feb2fcc1328c008173217441580b903ce07a40f1880b0fea0dda405cb1904ca2cca3fac0bb017e02dc3fa9085104d1fd640c87f5071e0e2c43a834510fd02e673f85a30b2a212c405863f023a003400a809b013a168c2ca81e503c61994307867d0d12191465f80b918be175c74b86970866318205cc401017216c45fb87bb1b3207d479d803505da239a5fbc6030ba6332a473c595001a007c2d3815f0d4a3072405ce7f016e168c2ca800d003e18fc322868711ce202c2b387ce9097168c2ca863f0d1232a2415c0bf1cfe04741b283a107522fdc090811f10960b5c0f18c6304ca20aa425c0b710164094425482b83ca003400a81e31056027474c825090570794200860f1942199433e8c75193e20ac6514bf787560ea48be83a103ca003400a81e317e62fd41328c0105ae0b4476d867d11ce2ffc5fd8c03013a16c47fe8dd517ee10cc5fc4edb87420ea48be82d70d0e300274ccafb16ee35b434383a107520b5a749c8770d3a229273fc11d03ca003400a81e30452026c87e4e2987420e2c6b6480b908a02ec40546578cae1b5a703c06f00ee3a926ebcff911f9374e1fa8e109b7f05a428b81a69b5f12b42ac8dae9afb16fc6c24d658a3a24fa6aac713025534fe28b85749a7b19246d54d2f81fa000a61ec38b0aca3d8461e81c69a1715ac49f4cf58d621ab42d44c8d8a2e40da61ed19315a63baa609c56d19a530461d29186977f3eec5df9034981f1b741d386d297d735342bc4be7816e35225f0cd53000611ea26bc55f02a6135a5e4c169223d2efe3c98732971b197c32d85a896d7106c40f4b0ba0063bca569c0ad0086000a566c41f1e8d28ee6a983650391285630f85ed0b5125ce6538c0702462de249fc5570ae924ee1ed80e1091124662b1858288b3116432d849e8ccf16bc2e9866708de35ca35bc7b50d6d000e0018d5485c7000c17148bd800628ea45bc00312e503ee00180fa9157000c50a48a9800642aa451c0032101227e00191ae9133000c849489580062daa449c00322f1223e00190a68cbb000c32e44578006115a328c0030ca1075e00181d68227000c089488b8006381a086c0030219221600190588c63000c318487180063f62317c0030c5d1f4600187d08fbb000c3ee478d80061e32430c0031ba516a600185a88047000c0114693883602aa10ac5d700ae08dc0158693042a21841a1808c90c316c477f86f68d27015c2d8823700561d143a58d990df607d41a6808c89230a0c349421380ae1244109477982461de2421c0491e11162e749858a907b01ac1218e8490733bd4194821e905716c402e4825954629643158aaa8e3f067c38f482180d6091c742481f8062375c80b481d84863c92109c0571f910176146805d04250fce2f0806507e5205e0a08d6706ca071a404c11707fd20160d685651d6a38e423d47fd83b213fc25047f787320dfc2ad908d037506de0a781b68fdf12348138d908fd70fec74c47d386e60da417f40d3815239fa065c00301961f4a063c00301a6031a3f2c7e5127e0d1c49d47e5869a0d4c51247e3959a2b4a3a4c00b0e91) (ReplayFast.packedGroup 6 0x1bdc1318d810d263314053cf5b19a1017e2008029191e01345bc802d0bd2016402f8ea12132312c0c989731cf9017e731804d16f201ec200805e80f72cec11b8c6f00923c4c104829b05ea357202fcb7900b200a4647802d12e639dc045404d83ca01ac01e8fe7051601347ed813d17f6100421c8023023a03fc64c80a7180e017c38483ec809b01ac7f385e9044a0ea459d8f1518de312c78c8329009a100421c8ca71932018c03d40ab9cc6301a03dc029191e0fb43bd8d8101560c84662404d807a079403585e9044a0b9401183731fce0ea459d8ec30fa23e0a014c04d197a00a45bc8213062501461278b78809b00a46a78b788053013465e807b18de00a47148c98805300a40268cbd00f631bc59d804b023e312c1208c7f0462015c0f08e4b1966067c0f1814916722cf41e08413032a301c569800317b2029c01380510dd21c7c1f886f70dea136c38087431c9a0c3c186813b0b9e11746538125018603141c2825506c5065603d8c6f009a32f459d80290096047c625824118fe17841188fbf17b2329c013843e823f00a40268cbd1c9632cc03d8c6f033e2cec0b2819519321df463f884300e2047a0cac029009a32f47258cb30862355c043c6c3199901ee014804d197a1704025807b1e86326203dc2370052013465e8e4b1966104c02c83e9005601ec62584cd032a396203dc07b18fe00a40268cbd1c9632cc209802b00fa01d40cf8e63180e25cc116407b994e00ac014804d197a392c6598fef0bc2312c21f8c0700de06a2026c04d18fe120c64c8087080201f4653807b00e201d4603897318962fdc6e89000809b08d4043840100520854637804d044e2f6413d820b1971013601486f50e8637dc3608c4b199a04f480c820b1a960132113c05708021b9203dc23d090632642ea81e5010e10040148b3b00f633242f7829f1a8e08fc637802b194e10fc6038507023a04945ec8ad303b6089c6fe450780563f8a03dc483193201646538e371e7216b403d4483810e10bc65140878052355c65c4029805232f4241808704721de2043c029197a32e424180871932141c0148cbd183e38ac5bc8f4b082a18b44818c6e8907021c64c8507005232f460f8401087a2de411e80590905021e283842f010e1de67a58c6e810f141c0148cbd010e34bc5bc45ed9c2a17b42c3cca70cd63322043c029197a021c63f85870429021e60f8029197a00d439f86fb0a0e3d34625808709b91b9680b8ca68b6b19b465345878052021c65e45078052328c65e44838dca18b21b3cde718fd021e2138ca680f7368c5ec402986ce170403d843b00522de478887a88053307c1b3807b194e301c01480871d123cba043c5c11e5900a6091802900a608a4125824518de31fc6a282ef010e1bdc0b98d99189607d47108587193210fe207877880f70d9c03d8b7906273c442e0843f0f5101ee6598367180e307c03e80530052066c03d83130452092c63782ef194e25cc2128089045a1bdc64c8d99086207d446385b5090604da189cc0700fa329c4b98425045a326472f868b19a108b602980890dea371c6f38e6118fe3914664407b983e32cc0cd802906ce301c029807d00f6312c03b8075193231fc2098973062501ee60f8cb3033600a41b38c0700a601f40b2807b0452091463f817312e6021a03dc07d1966047c637850718fe01ec1168431128210946534507980e014c03e8079193213344b984131cf9047e03e8cb3180e3efc5ec811f1c52141c266813711990d9e60f8d7300de019c039807118962de464c8c7f031e00a41b38c6f1d2632cc63584131cfe37446f24e93849610ec6eaceb919a135ce6b98c6f1baa413c6594dd5967635cc6378e2919323d1463f8c1f1baa2de4014819b08263cc473fcfbf17b2015c0448125194d38a62188f4a9bab10fc7a54d739ae6398c63f4da3a01633126b9c1a9194d0d9e1098b79045a00ac2e0800700de01cc6258c991fde3b4465941a9835232f41098b79045a35cc200840f084a326465987d50932392c27b84d91992307c1b38c4a9ae706a465e821316f23514116802b00ae023437b86f51b323cec6668d73183e355c2188d6a9ae706a465e821316f200ac02b822d1a8a023437a86f71b320bbc0fa85b5198a1a1c72d8d6b9daa32626a2c19f033232cc7258c1e8427019c099824f1df506a61098bd9015a04c40d48cc50cda35ac5bc8d73084635126b9c0670262011c11785d70b62180c3dc8ed5193210cc04e4d6b884e0852109c0f316722cf46a78b7900ae109c0928ff30425353e3628d45996634be7158cb98d8233323e0c499180d120e2418cc48c3b174c33582290832369c3dd8d810b5e0ad479e802d18de09245bc42fb847a2de217bcebd1992090c11c8c6f007e40746628ca3087a323c65384690d8233347ac8f1b05f60bdc60f915d006e098c6dd87c10c39328e3628cb298fb207c2d08bd918db2b4c60f4c6b80de01cc26641898016001c0c4493b8ace24ea0dbc55f036d31860d690dc981308f47a8461d8b5a1872601c41920d52fee01e8f008caf0ec432b4bf98742367a410c44110412fde206904295b716ec56d4bd7835a3da20a5c03702951b8e0d786e297ab418c8724bd1872e3ee24d0d00d134122f61c788bc915719444554a6584fa2992449c3ad11252f3e11b8f20979733d43694bc58966))) (q (q (ReplayFast.packedGroup 6 0x33342e4869d03ea31ba02fc23b050a31ba02dc03316f200c465e823d0f761bdc0148c8f006232f42d7805b0c0617542e98c9900be332202dc6f7006232f42fc805b1932017c2c3406b8cd6329a02fc029191e00cc5bc802d006232f424c8c0709be329a02dc77b0052323c01983ef16f101366c08d991e7a405422e826313cd00ce0148c8f006232f40268c7f1d7a332404388b117b200cc3338cc500b6326403d8c6f048601ac7428c1f05e6333402f868919a1021e0188cbd010e08e4637408780b632640268c7f00f700fc0188cbd0052323c75e88b10f6633245ec8c07194e19ac25d405b809a31fc3eb806b03ca00a46478031197a090c4588f270222016c6598087183e1db43bb86eb103a00fc03d4087807a3f6c01181410a09016e45882431e4e044414d8d7f061617d47558c070fae136403581e5006232f441e84f7183e312c09c805b1fca0644172817500461c7401f8d9900f700d4637404d806232f4119804d18de01ec80e8cc480f701346378031197a175c0148c8f0b5e01ec30187bb1b02133c5ec80871932092409a8624810f00a46478031197a175c2d78ed700f700c42da8cbc80bf00c465e8029191e00d439f87751c6501360188cbd0bae08bc0268c9900be1eec0148c8f1b4e1d143628cb31bee17b4625405f8052323c01c8031197a08bc6c08d99168e077c22e826300be01ec3218cc480f700c465e8029191e00e46c0807a80bf00c465e8029191e00e46c0805f198a01ee6dd8ca680bf19940188cbd045e175c0148c8f0b5e19f46648ca71ffa01745ec8ead180d01460148c8f007200c465e822f0bae16bc3bd877f1b0236643de8b4707ae077c0fa8da708ba098c31582ed0d3a199466286a1199901360148c8f007200c465e822f0b5e01343bd87811b321d340fa83371c9901360188cbd00ca3a52018c029191e013463f805f16f20144044808718de01ec60f808b1d0a028c0368135194e32645ec8de71c8200c2045c04d18fe021c637805f16f202240288029191e10e46538c991bce1dec2ef8d81198a3cf4018845d17b204d470c407b809a31fc0438c6f0112014402f8b790052323c11588c31e1e1ce46598dc7088201ec055408780be2de40438cb31c4e312c2208f5d011201440268c7f0656028c1888963145a0d3c1618aac810f022c0438c1e8117329c02f8b7900a23c5c64c8089009a31fc0148c8f1bce1dec6c08e2f08d211ac662824d17b1021e0288f59010d0226044805180be0142044c4011ba901ee0148c8f0072013463f822b00be2de403685e71c423a147118c4b183e33340c8813909a21c6202fc04d18fe015c0148c8f005a08c403d805f0e961bec3bf89a3011a32cc0c98c4b1c4202aa02fc04d18fe08c402b8029191e00b402f876f0eee1bf44d1808d1966064c6258e211ad5017e0448c6f009a31fc11880570052323c016807d014e301c65389730116017c62587a702e60f5460f846904962d0c662405f809a31fc02b82310052323c053805f193202a40448c6f1c4232cc7278ccd0186307c2c58e2f0b661174662827d1cf5030e1258f58814f017c64c808918de013463f82310052323c24c8ca71992176c78f8c4b04963efc7108bd9196611ac2678e2f198a2d0c60f405f811231bc0f1804d18fe08c402b8029191e00b43d28f0b1c9a312c145830b014e1e0437e805f0116307c08e8049027a030c445916c818701f44b940a7809a0d9a044c04d18fe08c402b8029191e01ec2d08c1f01121bdc6c08d99202a098c0538ca68157379c64c40a998fe332428a8f32814f00a46478f3d08ba013463f8057005a207c3498bd9198a010c73d84911992377c6034089809a31fc02b8029191e01ec2d08c1f046200b403e89a309ba022c6598c4b027a388464c8ca712e631f400682511d4613643bd8de480f700a4647841b194d0136122804c80bf1024316404d809a307c0148c8f00be2de4653841b014e2f3c637807b006e398c7df8c0717b2014c054846b01121bdc6c0870107aa030c2c4814a814f398c4b9407b80be2de40268199183d017e0148c8f009a307c01b8b3b1e2a01ac6378fe70516017c5ec8e63180e02a4653846b02423af4664807b018a09946628615080210e40698c9880f711ac2dd87050e061f0c3b98fdf00623314200861480bf01ac75740559d7a3322026c5e903ca013426c805516f220840358225007a3ac46598fe7075213345fd90450fba354a02acca70052323c59d807d005a106c03d8c4b00aa017c63788431eb201c4666819312e616dc04486f71b020f54234846b198a404c5ec405f80f6312c6538029191e16ec20d802d046e017c26e8ccd0dee36046cc869303e6331413180a680f7329c2f481e5167604f403a909910860a2c03d8c6f01fe32647108cb3033e02ac0148c8f083600b4029812316d602345ec86f500861c1c741802281ff2cec03a884318de17a484c807b027a00a46478ca7083600b403e81e500b22dac63e8bd912e6010c0458ea30ded017e26e82370e7501362f48029191e01345bc805f1cc6301c6538973083603fc03d88ef0576185414f8a3d198a19a466440ff8052323c20d8053005a3c9c84c8c991896064c73e405f809a2de459d840100be326421a80791e4e32cc421807b18de398c0148c8f1c6233345bc8ca7180e25cc0298acd1bb2) (ReplayFast.packedGroup 6 0x5860979112801b00345e5414b801a2d4209dc00d142904960068b8c823f003467a4113801a2f82088c00d1879031e00680c6819700340654003801a000a086c00d05c503fe00688bc81f7003445540ef801a2c12074c00d1131034e00682fc818b003444a40c3801a224a05cc00d111d02ae006865c8153003422b40a7801a1942046c00d03ad022e0068bd6811300340894087801a222a03dc00d021901ae006888480bf0034318405d801a21c202dc00d0c5d015e00687dc80a700343c64035801a16a2011c00d004500ce030902a806314a46d6402d871e3f1a00fc3710da9005e28e8fe8801b20040068880802b036c842400d802a0034164884e801b003400a85a30b2a007c016813500620b0c1dd83b90c7e005c74e8327006900c600a802d026a00c401980568063003400f802d002a04cc114803100a5015e00a802d026608a4006805380a60b4a018c015106607a409982290b3a16542d3803101f60582019c1e703c60dac803403180a620cc01982d2805b00340f281e309962df200fc229001a07940f1847f003731c465f822f1901003600a81e503c6017400f800d026a2e0a006c02d002a04dc00f805d001a006c0168015058e0b340f180310d02015c02d889a80af015c1178d2b17da01ac69c405783ca01ea02ac34b1c2500c62ce859509421b9c346401b802a0b1c2d185950c890036006805d005a00542ca845301b6159c74e84890cfa015c6e284a0801b00b4870801b002a0b1c00680ef00be0aec02a80311019017e00f8bda80ab005416382bb0062215406088688063007c02e801503ca078c6408c7110d608bc6658681197d007e02a805d005a005416782c7059a0aec0f281e30d061a243458ea900be04d474e88a50d4a41e483b801f010e0224045808d00620a342368c5f04ca216a046c8551ad221a2045c397073220c2044c01505762064406846d0061021e42c8811018221fa00fc00d003e1f3a02fc68b0d96017600a82cd109d00b600a82c7059a0aec0f1813100ba00b4422805f18e22f6c33e8265198d01ee6788ce917be01ae132846d10b5017e423886b1995017602e8015021203cc16782c7059a0aec0168845105a19343d087631a9a07542b6884c80bb005416782cd005a212202dcc6317ba11b466f405783ca078c3448687078e433c66b823519b900b600a813303ca078c016405383ca079c1d8911c806706ac1c88d6c802f152c6b64015901600541dd83b9002e06ac6b64017901600541dc83bb002e06b46b640178fce00cc40582c50172003400d80e7002a1a0c34582cb0572168c2ce85950b4e37a402d88a50682203a00ac03310160b1415c87e70b4616742ca81e5001a169c00d80571bd2016c05c801501ce005c415880f20e2401200bc0b903ca20bc418880700a620d200ac7e70066202c16280b900ae169c2ca85a3057216746f4805b0596079402e8f95002a03d48908834802b169c2ca85a30b3a37a40f2800d002a078c432886d031a2e0c00b8dd3013d01760f281e317ea08ac5f9405b8596213a02bc03300ab450c40540538176083c5e3401783ca3204107801710d101461c687b4809b1b647ca40339172202c3f385a30b3a16542d383a700660e2415585b910de37a4026883e80670e9c029884f0fce00cc45984b703ca078c42e82d500a220fc2b680b910f60e7402a80f321fe3d7a02ac1e503ce4472029c7e7006622cc25b85a30b3a16542d381e305620af4437863f10ba01446f4883f109603d43fa4051835a2cdc3ed838b01e61f34413403380661f9c36e8b3f00a20e2459b4051904e003400d885d01ce03a2026c0f5161a35b201bc6e1198d00d65998d6c80670e2c0d58b36806307940f18c6918f63004117828d196e1a04660402d96fa1a2c5c14029863e0c641bb40258052323c0188cbd004a106465340258052323c0188cbd004a2de40168ca700661bdc6c08b472036361c22e8cc517b2334414186890c8500ce0188029004a00cc2238ca7191e2de4016804d197a16bc26f8c09180e312c028805718fe07942fa829d213200dc11f8cc918de174c30e866b08d6180c5ec87bb15a6366401a8c1e80a300c40198029004a111c2268b79191e32f46048c4b09ee00b40268ca709be301c046901703322f641288c6c806f014c3e04025809a00a46478031197a16bc0288cc5194e19b423480550c060ad434b87b9004a00dc01c8bd90e86307c637813504922fec6258df700bd01560188cbd0bae174c02a8c7e80a34074637805b19923af463f8051006232f4019805d199a1afc65984370155017633e861f0052323c02685c51ae218f4131845d1ae9016e0148c8f203a31bc0268031197a16bc2e9805b194e1a5c5ec803b026a3ab4603805d00bf3bf463f405b806201ac65e404d806232f4026823318fd01360198031197a0bdc17d403399a200cc5bc8029191e00c465e802d00b636045a38ca708d62f646dd8cc500be01ec22e8dfb0b5e021c66485d30c061ef437d84df180e01340228c6e809b36640148c8f006232f42d781f50d3a0134666405f806232f4114805e810f00a4647803316f200b402d8d81006232f46538dbb198a01ec33d8ae280f700c465e8029191e00cc5bc802d00b636045a3845d1bf636642d786650bfa329c235866b1b762f646648cc519a20a0c30f847d0c82)) (q (ReplayFast.packedGroup 6 0xf5c573847d08fd120e076864320e511fe50682f512420e9c36e8f9d13a611fc6c68a8888ff02f407a847f20523e1457b447f81ea1c2c38690ed0e4a0d6c810447d95ce0bd44908111074a274c05e86dd17b6362407644738766114c2b181df087224ec04540e181c21ba2002c0e1000911c61c8832888db3a9c0c24469a08e3e046cb4431a08e10c46cb41bf88a63e2c2a983cf037d115e041918c887f020c8a444398a6637d2218c1fb1f0110ae1d683f18db23e121f7c51b13010bd64c482f506a62b5205ac45b01690f5e56a83d586a626221e3c3970f410bd617a8af487871a8c658431fa0de1ada17ac921063e262489b8af7096e0e942948f6f0f5a1ec439287110fb6445c07981290256020452582f5057a29b47e880bf13a602a457343ab8aae2bba17acaa70d462bbc29882f4863f2bd41d589210786283456a903b063e0abc536431f873215b41be87a11b5e1d8c18f8ae6878b03cc87043c39242283456a8a890ada0e646098d4d0ec61eac3d08a6d216a0dfc4e98d4b15ce176485c84ad0ae50f0648d87f6877f147c54243ab95ea0eac5069137055624841df898915ee29b425b82b114960f0438887b11edd0efe155856d077d0f067eb8fb5016e35e457343bf93a62bdc0c68a6c8757248489b8989141a2a2457b8367982612dc3fd43638a523cda1b0c56919aa2fe2194c5651ec2071c02181e1875607840568d52864f12c4882432187121ed4035820121050c7e6a6903321c10c6636e8d8c86270eb435a82b486231ad42b4400d8cb60032187c0b70c4e3a72186c3ad0d5e1b5a17bc6b50cad07a61cb90bc81c307a407088b484cb1b84667422d8ace06ac2298dd31276154c0808105098a008a070c2650459033e06780e100450996294826482970ecc0a542658a3a1fe2116c1e9045a22d2128c6b505ee4312116c22d0aae229a116c22d061a094413288411faa200c1a1887c84a30efc1e08b4116562c7c59186db085e22ec12885fb11190bde2498508845b08b445742f380c21b82166c3b30d6a130215ac6d30dae19543704265878a0f0c0d2856d0f15040e262817902ae3b1a07ec10301fa008a116c22d100508d60818fd2845b229c11681e9078a0f0445a88410ad624fc3d5879909d20594721422d83d20f141e181a50ade05a4116879f1af61cdc0e983610eba155c45a41e9846a07a429982cc848314cc2c24235861a08d48d38264846b08d412083110569090612082b590760b343fc830d0782303c36e8db309f213d443c8167187d090611a82410ac20b3428583bf078a13543cb872d10060c34132823507920b0c42f4265856a1fa2120c24112322272120c6dd061908d6120826505e6206c11a891885e73e7418642d38ac63e5a132c2d3061a0b3428581e905e61594764858302921b7c1328889094e2282132c3bf078a157426a87950f12099445d42f3861a0b4c0f48815094e0c3a169c2d310520c340f4845d07160bdc1df8c8485a720a418682b5113a3e443f442b585a62274453830d059a142c1df83c50aba0ad43ca84d502923d9c1898828856b0ad418c830d059a142c1df83c30f0a1e241798473016e02f46bb87ec86330b4c15a84a911390b4e45382d306261e5c39687950f0a0b3428581e9111a200c17984b507920d5445d885f05822142189c55f059a142c1df83c509aa0c460a7880285a70b4c414430fa26e208a169c563061a07a416985830dbe223425a88ba85a70c346bb80b7059a142c0f4888d05a6200a166c2cd061b090444142cd877e07a4166845d056a1b7465a8c9118e60f8465f804108522dea17dc6dd0b090b362c286df05f637d436f81e9110e17ec16681e9061a221a166c3bf07820b32128c3bf07820942186c52111210bf68878610822b1f6c24c811485f737d444b42f79b523d5c78642f58d3a32c2179c3bf0782020c21542e587c20f7c0038b6885c73c7426a42d381060efc1e0812d08561e0c38742cd990e32ac72d8c94813b0104036809c856b07a4446429f8aca0e446a480cd038e037c14dc3b3022509960f4888d094e0efc1e1847108e618ac05b8d4910bd094658f8b231cb62cba126c4a70a423272125c69d09ad07a60f4824186a6200a0f4c88303d23e5c2b2882884633dd489841e9981e1aa436e81e9077e0f141e0884123263e5c2c281650aaa229c285852d115e200c276814f0f361e4426a41e98462229c0f4850f115d07a60f485850b0215242a3823ba21a1b2470f423789860492118c231115e07a41e08236847303cc6a8423787ea325211ac6dd102508c62b7823103d2069445383bf078a0f041e18b2b192a321c37f875d08621e6c3c98cab09ce1ae426942318aaa16040f4c1e9100508be0a784d483d314b411788af0a1615bc116879f0e6e33640f485551f2e220a0f4c56f045a1e7c39b81a503d20d8481a422f8a5a08bc2b788ae845f1e6c28588af045b0f141e0816909d1089e1c38de2844b01fc49142178a6e1c4c7eb4215977608c46774213817a20dc669420b9482285c3158a4883e739ac6ce41e987860f1437f41e7867a0d0c19b895883cb01cc3ea41e3808645dc0ad41e1818a11ea0efc1ab102e154a0ebc38b182106a61c881c8832b019410b8de6831b12dc7e641758456336a0b9c17302ea24b40a9897082eb05340a889c282e726bc4ad814f1539) (ReplayFast.packedGroup 6 0xce465a80630ef636640f882d88673009c81f42f38c924642157c547209503c6046857105e5017e70e865509ea3a5a013c05f004e435c16082ae80bf017c013802b13220ce42b880f10a1615c429a88e91ba603cc7d14339811a009c02f857109020a342008e2d1936018c3bd8d9903e236cc15741f185da098c11481f918e207c480a85b1192210ec65f40a7814e0fec74b405f80be023401380610b41017e013805e856b1f146da42af91d60ce4460419b87be172c4d04027804e0abc01385712075009e0cd802707820dfc046838d056a44944f9833d06a227bc4ec82df03f2372c17f869b029215ec39387250f261eb479483958a7a359215ac2b50336009c2ad83c1011a1d9439290b1143602dc504863905820d6e32a80611d2e122c72e868c856b009c1e0819b06fe0ad4892835312690ad60cd80270ed21d841e08a111bf2185a0cdc19b052b00cc046419b83ba066c147c57101e31f6c08780f101c6017472140f18fb6390c087805d07661b8415a80f10d621ab409285952301066e013837f1faa066c3d687b70e4a1dac858833d224a29da0cdcfd5004e0dfc0cd828f0a6e185c256833d156d0a3e1db8395072e147453c419b8fb603cc01387650e4a15ec85887670e22066c25b835312f9066e29b812b033614744bc41ef8a3a2742013c02b004e12cc3d5828f055e161c4d54027811a00cc01385710fb60ecc268810f1c86017407181ef07b6448c32f848b0b2a1ab415a41ef8a6a13fa013c02b004e12cc0f7802b004e12cc3d5828f9a9a15c481d83531252304c49341ef855e0b042c383511339009e0468033096600ac0ee85010b6a0fd4200808d0fb6134416680f3021e43247e5859300fa009c721805d03fe43f40f7833d135107be07987b70ed61eac3aa8397076e0d6c147829520ba0bb41318e4309f2017464a81ff1daa319439c81ee8b6b00ac46f89c10b5f15c42c4c5351939161e3d58d4d1826266a280c4b7095a2722259c02b028e12cc01585870a02162425b85af07261a544cc45af8b1212dc2d74501811a00ac28084b7076644a44eb45af8726273a2c3c02b0b0e162425689950d2a271a2c4c5770a6e15b44cb4587811a00ac28084b7095a00cc4e445018a6e134628e802b13a112ce01584d109662712268c8df0a6d0fae35a832a879b156c2ab89bc8727195489142e78a6e134453f408d811a435c0f3428d922a32a2068c08701a107de0d790a881f7114c24d8ebb0249018e26c83eb07da177403185ae81a316240688022811b15c407d4049917e236c465814d120900ae1e6859d005611fc86b808d05ce079a015c0490ae202342808535080238b41e6859d1a96140c26c86e111d231342da8c9b00c60fb43bd8d99051a1ab4015811f024a3502015c2ed04c616ac1008c7103ee2b6c0158c91087a2dea146c57103560ad428483930a8e15347f480f31f7902367218049809213e41e6859d02ca02346a585030ae2174c15a40fb8dc216d2046c04909f215c41d982b480930a3409e804907ea140432a90d7011a12840378d92811b0ecc046815903cd017e2ce857109fd012614683cd0b3a161c86b90911b52172435686b101f6017c0248d930b7232d2024c13d07660234815912900921a8c34585d08b93195482d8e1d1b2616e603085148b0f352c2e4428d879a16740b2857120fe16e4281828d07ea161c370850109f20ad481685d38726069c47445018ae20f342ce84ff8dc232d2146c5710b720f3483f859d0a6a0a3427f85010b0f19546f845018ae21b8448a8d26851b15c429a85b90a8e0f3483f85030b3a059474782b50a02161c1c983b3075a19540d3916d1b1632bc4708bfd051a31da2e4c9151939161e2dc907f0722245c48a8e07193a13dc0e18ea50b0e37f22dcc391038d02d62b69022811b02d404645b59b66079e0f385b4879b0f3428e85ad8a52260a268c7ab1a9a304c50143cd89a2352c85c85ad055e172486b82e703cf079c2dc42e7a1ae19542b88061225232d416083931c5a0f3417345c99a9642e486b85b521ae01848948ca905820e4c25682e71fd203d453e45ad8ae21b846d985bb229e16b22ddc6e1195116be01284f9189913462b883b30b5e13440f382b50d6a16e61a9834712ad13462d7914f07660e4486286b51cea13440c085b7854a0cba2dac1e712c20d3454745b39c1e2a6a2d7c3b30ae20ad435a8ab3068625ba2d6c4b7095a2b222d4c3431455169e29488c886730ce446245a38d46376c69b45a1996a167628e852911950cbe16f832e8b2b18ec31980348b131624011447f8aae247a10ac47f0429164e6aa85368b173f04601913519e5161e06685868b132184736458781be017226bc0cd09ad06a61c88547098a06a40e380df02bd14ee7bc82210a7505fe32485928207040c88a80b9016b021c0bf805d10c202d200bc39f01ea005a2b9c4b710951456009800702bd04fe00c813f1ea5141e2ec8aed1309141682a8f8a89db004c1ff44dfa2963a7226ec5d92235136e1a9894a89af037c01143cb87963f42269c0bf0c5609b2268c1ad03f20b7c3da87d31efe43bc12c81570045133e3e38dac899b164475b44cb8aa61a6426444c1819e35e225dc4531d1e3e7c2a94491876244a223fc23d17150f5e87e83d721f511f62b686f318250f5e2e1911087ab0f5456a82f505a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d60078ab902ca15c402c8588801f003c25584ad016a065449240b5801e12ac05a8195151902d60ca800f095612942ac8017234e2b8c4c68a110a520e7c1288f371b662afa007c195016a085400780bf12aa2a343158a8d0ab214a47b78fcb0f5a3b7407987870c9211dc227849e801f02d400788fe842b02d4007800d14a102d62ac8017001e06542c9847d001a168405f80b51bf23bac07981290e1a1c443c387b10aee14fc23b862b02eb263428f8af2816b02fc2ac847d0a6e3f2c0798eeb0f621bbc38880bf142202d429e821507ea05d22d0c5590b2611f4006894f13da3f542cec34314b9164e0068dd7124a234c2948edd0c92431422bc34312190b9e00688fc83a737fc0e14195a26e005a05ac0bf126e115c5024049817e2392007c00f0b42005c1618643234e0b0c508853d1941003e05a800f0a520122007c0b50ab2167400b82c9016a164c200830b07ea431432f800f2132324c0ca8c74801f36cc35a90c50ad20b9c0078547098a0e2c0e48ec90a2a031a05ac5930b4615642b685770f5635341cf80b501e6074c0b2850b1f5d168e2ac839f0b26094465445a1802e1b6c654459d92aa3cdc53d45938a4a16ba2c3c62b129d14f631589ec801f25544d5800f14e514ee32f909882eb19240ba45258a5214947cd4501895612b446840498a3a254200bc049002e14042b88313217214a4138cab9004f3cdc504401784e246b4013801705ad1406024897e89a306442d2404988ba012210fc355043d12ce1c68f868903143468541958bc20652113c3a1044d0b1600683d4813b10cc04e416180ce0582024c04906a609c208fc39713e9012602484a512ee012413884ad09561564162898d11a60fd432a90ad221a350407989371f46142c734811f0c1204cc22542c5802e012425584ad235a2342018c37d006109c6565896f042209c42b88313207e09ee5018f37156509c6024827b002f15c41898271002e40aa13dc4ab15b109460d38fe902ca03cc13d405987ea0942024c2c500b215b402489e90aee1eac6a68955207215c41898a7a809342e41628353058a01642b685770f6e1dac23e8481078e234c1638048890315c43708db321390166162805907af0d4c49b42c58ae20c4c16283c1842215b42bb87ab1a9a25bc175cdb115650b1602c8a0284e30ecc08486550ffa430a02cd1ad0ae20c4c02c422b818223e2110c14f15250856315867283530d0c1aa82bf1455017602e847a82b30e3c0ac81c282eb1eb47e287b080b3005c654404986a6253a00bc00d05ae01840f3400d802e0aac006403f8d46376c658400d802e0b1401f84b3002e0e24006822100370e841de400d89660164479803f167e005c1d38059007e12cc00b83891b661b4c36a8215001a45940ba801b009105d6138820105d501262ce85a319da08040ba403f896600fc7938059002e14ec86286b50bde426417385690d4606a4024403f802e12cc02c859d11e60e9c1eb80a307ea00fc22082332342019c0348480807f028c1fa8c77078208ac860803f18c90fb60b28310809301240528ddb18390a565d88c57031e30ba10acdb30a7608548d18b8284df0f6c2234059802e01648cb400d874e003200dcb830612006a02cc017055601620f8c9f70d3a282a078c6b517f102460c98c5080c7112c22285c11b91016600b86db00c6016425981f1012203c204dc4c301f50246033809102c2026c8d081fb008208cc7ea826f052a466c8914295895a12dc4be833f156d09be8cc8c7481e3018c02c84b303e2019c03e80f30802026c8d081fb008200f47ea80f1096e251c1a18a3081e309bc2c940598966018c048801707720f5c02c40919f563f542684059802e0ee403181f10966016425b8a4e80b3100426c8b7107ea324c02c83ed0f021d3414a853d18ea02442f08f1f004a13e46204063802e1b6c00b8eeb03e20fd42508dd309660e241e080f1088209ec03484f92206444c8d08ebd1d6608cc14480630a0109ee1fa848081e30fd47758d6f0942374c20084d9030609ec364865f2172142484c90fd00c603c46498c750686365229ec3f5089642fc8878e648a4f173c5c344d19e4e0a940388e0c852b0a94293421f86860d3451141f18966005c16283b909a2087c88481f1002e0b1430c829483e30b1430c8c9f16e208f45de86c503e1140672b91be852b0a5448a421f8c32445c23d8fd50146087c87d8bc521b6327c64e84f90d7a0092268c4b3002e028c26844ff9d7a4462268c2c50c32060c13d8e17178a15c486d858889670af400b4251893a35bc1284481894235bc17343c1894212743648e6886b7054460e43398b3e4042173c6c90a1105e623d8179010d0b6625b8aea84670b6411990f085b3319c1158c78852b2f145328e168317062c5ac819d16e50a3e2c68ef0851b15644bf42219b163eac7bc821f044243520f8ca2113ca15b43978c1282f73e046c840f1927211f4499408da33e07ec0af402982f621840144063896e12b4521402b885210745c74017804e244c03180f11f62018c046801703e2114c31c82c1215e0d6a00bc0270056150c0f8828d095a2b1453e801713fd0a360788ca883e30a54031c06301e23632031c063004e244a031c0f1004e07c403182e7096e2b62031c28f00c507c665484b70a3a2b3a031c0f1011a0a3420083f51936) (q (ReplayFast.packedGroup 6 0x28240ca8a8305560adc1af43738a8600c401f8ae703f21eb439283731c762a8a1b9c03f13950da61ce86ab02b90d8e8d38a0685ff0bfc391435f94d23f0c48e42e388d6118c17142ff8f32358200ec723003a1c9a179cd8d14fd00763c981a300390aee22f902e83f315ac69f403f86a600fa02bc39101b2015a0d4cd8d05761b8201fc03f095a00c42b881f90a2e06a20fcc11d03f109ee1c480c51ded09ae1c480c51d9907e601883d4835314c464e403f807e09ac01f81a900622b5428b81f908ee0bfa0fcc55904f500fe01f81f905e6145c0188571226e190c2988cad234e375a19ac2a303a50bce01891a7124107e601f81f90a2e00c42b891370c860bcc508853d0a6232b2179d1370c86156428b856b0aea1ec437780310ae2065419a8dd7124a11d425582f2866b0b242988cad056e0d5450f862b142507e601f803103f22482105c57109b907e60188571059e190c16485d90a6232b41aa820a835300fc0d481f904d746b448941f984d607e401f81a905ff15c481d836884d715640fc803f0352244c32a856b0a2e15d43d5879906c6280c0858e8f02d2094625086a907d213ba0fcc03f08a206a60188571035244dc32185d90a6232b48d68dd6835306a41a6890683530b3c32181a9056e0b3c2ac81f909563284315853d032a29420fcc5591422065454641a980620d541648a4a807f156401881f9007e09440d4826b07aa24242b585170aea1eac3cc816b0d563584487426b871a00c406c826b00af390c3ed818900ae070a0ffc57502d61eac3cc848e835307e41288559006206a41ea88d90ad6145c64687ab0f5a1c943c881fe84d700c4156855906c609aa128c2c3121a0af419f88f283a7165c82d403f83f200c401f825105fe074c48483351201074e0e982ad06d10bfe128892104d6074e06c83911c8606240e9426b956215642b88a010fc63cda128c2ff15a900fe018835f0586145c2b88531007d07e62ac803106e60b7c0fc82ab1abe31840d582ad07aa23644718c8d1b7e1eb41ac87252262243a0fcc3730062119c0fc825112261564135836284a3248415f8355146907e6233803103f22b520ffc251121d07e62ac85170ad615d43d687ab137e1e44392825115a103160fc838d14ea09641d682df035a1d6c10081ff00d6031482d85b703b111f60ca8a0288ef0eb4894446786e60b7c1c683ad08ce11dc0d582c321de0ddc12c83c108ea23a2190c3ad071a0b7c0d5837704b21d6c8778321116e15a403a8d9e88ef119c16188dd0ab2145c2b585750f5a1e4439287ab04a2247a23ac559032a23fa233c03106bd11460188ad485ff156428b856b0aea1eb439282fe86e700c4228837305860af41aa88f288a30d7c1a68a948783031472143738a2e15c42d9853107850da62ac83639406065453f435f8586248217fc2ff153509460d184bf226206dc0a7825085ff19844df42f78bd60c7a148c2df03f20bfc8a28dca84d703641c89115038608d40ab886114e909a61b983690605086610c82a684a313541ae8466840f15a45fc874900ea380c103420f9b3611ea0cac39f1b7d00c6018819512fd06762588536832b0d4c018800f159505b62ad856d073206742ba84d1034d003e018897f001e07740188a09032a05b40188aeb04a212dc2b680311ede1eac6a68db1041d0946018800f0a06169c79b916f1215083e007916f157105be0f6826882db45a4007412d8c562b62018c00f03ba00c2070c37d1ad20d7c02c403181c200c449b40e180620a4410785590a0215b42bb87b10dde1c443d687870e9e0034007898d0b0e45bc1288f7111a61ffc4b380bf0a5e05bc0b6826b08ee11d4096867708a200e40704251801a253a107c03105220654128820f0ab215b42bb87b70ed60bae4b78623129d094600784a5095609444ba42e78d3a330a148c00f006245a417b8217a13a25ba04cc94d209224ba018c031013208561a98a02813308542568031001e026405f8df9042e0ac44f240998132003401889ec842b00c404c88e8806302640068559001e15b401884ad0aee1eac3db8d4d0ed636c414882e7042a0d8c2ac856d095a15dc3d886ef0e221eb43c382ea86c745bc1a98a5a85cf15b46d8800f07620bdc1e083450c4644a452942918ada156401884ad0aee1ec437787110f5a1e1c007829105d6003c04c800d006245bc2b68559095a15dc3d58d4d1b622972148d169042b15642b684ad0aee45bc10a4031813200342ac800f05ce12ac23e8031001a156417b8363052111f6255916912490b9e2b685590aee1eac6a68db10132003400782e722de0a42018c56d11f600c448842918ada24241cc829085cf15b42ac85770f621bbc0079169124a0b9c31582f39ee20ac447942eb817e18ac23b81290ce6113c1794031873200c2148c8f70062242204cc353032a280c2ac856d01320d4c0ca82910ada1eac6a682ea833b0674391819717d506760ce857a84a3198c12843498fca0d247094291a2de003a128c10b215908563d58d4d1b622afa107c2ad001d065615b800e82cf0e6c1078290816b18ac4eb4059a09203040da401782ce2432007c00f150642e4007897f002e003c294891d19d628247ea83431571005e0078a832172005c8d3800f1412003c4bf8529001e06545758f3713f224f40798165016a12c455c805915b9) (ReplayFast.packedGroup 6 0x26aa019d1ad006502a605e80bb14ad00ce01989070066257c054803304c60d5415e8a2884c702a4019845f0ae20d5451282c1153212dc2dd40a98066241c019895f015200cc1318a59155601144d942638152117c019913714aa26b42948fcf0ad62a547ea81e6815300cc4af803308c6075c019845f1535011625b83ca806746b42288045006602a400682c504c609ec13581490d3611aa131c03308ad02a63ed810f0766445c88a80e9113e09cc7f6403380660e1c23c83b3230e009a019c2c50a2e1f6c08783b3057a445c721800d04c600cc1c38571004e117405484a5018a09ec0bb8277063614c45fd8dc1064643ec5b98c6521be321a252ce430fb615c40c490eb0006123e298818a88f3264416281f90f5a1e4423c827b04d6052434d8fbb123d11e6162899103f21eac3cc85170ad6243448f84bf00a511ae2b585d9028e15d43d687911ac6260a22bc96706820a8e15e894880a705ac35584ea808b114402288d3035a1f6c721810f00a6115a022c45100661f6c02280f30546253c498830d13190a8e0d6845100661f6c721810f00a6011415187db01e611ac25b87cd0b3911ae1a18abe861b12dc3e642a3868626e2029c38705be089c02990e70546417c18690d8808b0ecc1c3800f230e011204cc09912f911462358450808b0e941c38eeb08f6445c08780e91fda011477b90cc801f3044007445fa35a117a1dfc4790a2e0efa23cc9510a1a254a0cec51b033911ae2b8846a88ef155c54344758ab626ca22fc45f08e30d4c4af445f876a15c422f846b801a00cc370820a88bf0ed4228c03305ad110e2ab898288230df44a743c1955245ac16491aa85b33e0c16c8136845b159c116436380560d8a1bdc1330fb500ae1bd802b02950dee20b8423084a2e4a1b9c2bf06910da65d4837908222e6a1b1ce09174d0d7e09e8dc0866b12fc3ce8e9e865312fc28784e680b309541c2805886370b7c4ef861307a617945fc4317870a3ea2187c5190a0d07ce22981f30911099e8b0830f04cd0b9e08590d0845b036c229822d0fdd0b66082802284ff04c47544277875a367c79a853b0dad09c66a6831684c309647c14253897e143c12542398a5a110a10cc8730a5a151c2a4823b0b09085e25385fb0cdd084605b8478805300a489b821082af01ac70d40c7871e3f840ab80c7039108464c5802912de0cf4215896683d339d40c0917083a714b485f414b99fe348c20f8ba8821b24ac4b4815312b1015602a87e4805300a44c540e18d46330a014c029131a25fc07088d31f3a24c405e810d01da190c2c38bd2821b1b748cb40e18dba3e7449882c3129e2e446c68954805325fc4c6896f1316085c08688d3005224dc0a5894f0b0e03844988329071e050a0a5c14b12aa07a42388930829706b46af8143868e257a014c98d021a234c4bf84af075a00a44a7858706fa02fc3118bd10eca1d9c4aa874f0e221bbc33184d302523dc412980f304322522014c10d11a625fc4c68399217a24c40d584af0722050c4aa80f500520f542b78be709c100a607a839103560e641d690c50d6a19240a5912506a20dec4a4895f05be367c79a908f043600a20a5c7630ece353437781cf0cea05942fd887512ed050e1d682571abe198c747916f12be0c6c1ea837b054e15bc11c410d931a25fc0838643129e161c0708931021a24dc0ac895f0d460b9c4c1410d81c224c459a8b310aca0e6431187630ece1dac6a686ef0cee25dc43985811942260c4c4855d097e15bc0ea854501e6113c22f849d085e322a083c2bf06a2252207ed1ad126d015e8b38982807f198c7478581021613f2013c10d007e009c55c833b1595009e23183a70062015c0868027035a03f43ed8e43222e418c0c4800311523fb413f8bd481fb15c4018805705ea043401f854303f21eb43928ab913960cfc1af82bd1489009e2b8803100ae0bd4086803f1572084428b81430a2e009a02bc463021a00fc018827101fa2b9c55c814b0766015c72187db020e445c8318189113e0cd4130414b82d6145c22881438a720da413b40fd84e2043401f80310ae20b0c85c85290a620b6455c816b1886061c83181890fb6041c0a580fd0286074a138c03f04e20d8c19e8aca86c700fc086827106a62aba138d1a70a8600c401f810d05b2145c13842d9956a14a479b8362846b0da429c8f3683a70ecc0d6838b1fda0ddc1308eef03a508460b5816913f504361a9810d007e2b2a0acce43046a1f6c0bb80c702b203f2086c10d06e606ac3ed838b08c60b7c11380b10782458c0ac410d821a00fc018821106a627fa108c52905b211ac10881690ada15d46df87ab07321e6456290b71ac111ae2358d4d0f5607e4108c35304210b661a98ac6821b00fc5048475007e0dcc2318477091e0b6425286430f56353481a839f0a2e00c42b88a830a622bac0d583ad071e0b7c7298663021a277c87c44a58556129216cc51703f214dc16c8502894b1eac6a69035073e2a0a247c03f05920adc85c819506aa287223bc03f00622b9a23ac47708c511ae66c864b2069119e5878ecb0309118e01f834d15450dce01f837306a62b2a228c1f90f5635345048cd915950dce2a1803f00622b9c0fc87ad08a20dcc4e587910e4a118c8d3835e88c709ac13d869b0292358c57244518a8600c401f8ae7139607e43d68725007e))) (q (q (ReplayFast.packedGroup 6 0x6ac16f879900620bb400285710f6a0ac412e831b01e214c431086a90a4e03a431b8165208a01dc7b58449005e25c200fc0ef004e0a3407c8ebf0f5a1c943218571013225fc2c3803701de009c14680f91d7e1eb41768005056e007a07cc0270062262207bc385036a36e2077c2ed000a0b9c07740f185be0e1c10340ef85da00146c682ed000a03bc07885d881df15c4176800501de0ac437040ef85da001474786630ae20ec416d838701ee114c0778531093e126c59482990be20c7a07bc5710a6a028c30c8b73195608f447890f91c6a186a078c52501df374c1509122815f064c791409b881e3472017c9f10a260fba00fc8d312621c947e8894e802f181c3068034801b0bb40ee8005802e007c0178045000a005c006801f0066026c49b839f05be0e1c26c85d9028e069c7f4816501e6431c2b4862102923e4c2358ef50d360c040fe845900d5026e04d838709b215c47c882c905860a3449b85310bb2082c18d8643073e069c0b285690d9243e44c6409b81de1364057809b1ed902be057853681df1eac6a689372146234a057c98d096e234a04dc987096e3b6200fc01f001a00140228033015e24dc1cf828d09b2176404d40af801a005c002804500663e4449b839f09b217640a3809b834e05c44b3401f801a00140228033126e007c6a687ab0902260a00fd04d1826231200dc387003500360028017008a00cc0138517070e136400f839f02d2065429c815d0d52026c1d0800d0ad22fe43a48075030a00640d788a305be0e1c2aa814720fe02ba04dc01f032a155c11a8aba805f0e8489c401f870e007c0178a0b03f21eb43c8809b05220d544f2409b805e07e43d6872514160b7c1d38027070e13644f683c9133606ac2b387b508aa02bc04d8360815f072c84a859f015d026e0d582df0d5e18848458552803f145c2b5802f141607fc4fe4017800a01140198017003e25bc49b84d90bb2260c2ab8ceb020e234a00fc09b003e03bc0a3819481df145c2b583970fbe266a04dc01f079a11f200fcd4b004d005e00280450066005c00f8017073e25bc4c1856b0aae14342088dac803f0e7c81a8d4d0f561d8c0ca848113ba0f1c5354017926e00bc0fc87b70ed646ec501400d873e13640ca81690a7205743548f3519aa367a002c005226e001400682c305890036006801708ba190c57b8a6d09563fc200bc033000a003450680f9002e29b43e3855b0ada15d43d6872513120f24577401787aa3e444e9400d803e003400282cf008a00c41cf856d002e14946e980f303aa35343d58d650b59005e0188f91028e0e7c7f481a701e605947338dd306221924161856d028e15d43d886ef002e26341938976802f15b40a385750f5a1c9479b8abb14ba0f244dc400d800a01140199137074e3e640778031073e051c0068525002e0fb40d3400d88a600346e9809b01e608ec2858fe881df003416a803108a606ac2b38d790c8e0c8c2a980b701fe130c0778525002e03dc2b9847e81df0ff489180930cbe196c092860d01dd005e1cf8ceb034e005c469409b8a8e153c04d401f800a01140199137003e03c416189ec81e328440188f91133624dc0188a0b07921c8c39287550f5a06745028dd3224603cc3248e0b05260e6c10680f113f9017e2588c28803f003400f89ed142223a425b89370796266a00fc00d00620c8c49b834313f9001602f83d5000a0114019801f02722834163856d14da0e5c2ac837d099d04e602f8ad4803f017c00f8ae681f3009c4bd405f8062007e00f805f000a01141cf85710a0e0eac1e28fe880c3159c00a80db02f5007e02f8005008a04e41cf856d00c2438432a8e1d01e6007c74b84fb01f207547a085551f4635343b183c70a3a29aa09cc04500be00141cf813882ab02b40114139a1c20e4c07989dd15823fa207cc2c70589017e0028033141a37e4030805e81ef155c579402f8aae282a002c04504c600cc13582f502ea2b541cf856d03de1efc1db87630eca353439281d50af203dc07c85cd0ab605b442b8a1b027200bc28e81550e2e22b400241ef8ada1f7c4e94175808a0bd4019826304d60d740f78175073e15b43ef89d683df0e7c2b683bf0a1607bc1bf8dcf076e12c43b18d4d03aa15e407981651f5e147456f43d78e6a35343ab87631fb90efe1cf856d0fbe0d4c498435d95b240fc1ae4101820212721aec5710dc201141cf89bf0ab63fa407980311ba62b0c2588ca885eb00cc1eb8a0284d70bd4135802d004e25ac1a882bf12850bd617a826b15aa17641cf856d15de155c6d6837d09b50bd6506826b805a00c204dc4531ba60fd42a986290135098e1ea800d05ad06ee392846f08ca06ec1ae86fe808b29cc019826312aa011401389f51f2214a42b684770aea1eb43928f3713562a1c53d913106b236fc0d383ed1511011689b826b12aa0bd402282bd06430d545104045808a255217ac2f5001a0b1483f83bf0ad611dc0a485750f561eb46a6879113ea413453d847708a21a6c19044519ac62a1a17ac2f512a908d60b4852904690bd629483a713ea15b42b381ab070e11dc79b857514f61eac16f879908aa0c8c2b882f502d20d541d38a8714423dac354855317f23cd40a2821b03090c8e0d58227218a3bbc6bc427b9072431a135c02712a9098e53f835312a9017e02f8cb4808b23fc5468a51008a) (ReplayFast.packedGroup 6 0x245618ec50f4616f42438acb094e158410b8c93190a138c0dd40c7800a1ccc6bd87310e4a0024561808b15ae17ec4b784d9017226fc00c857d02d219942b781cd0a16031c53f839f01b604140778e971596129c2b090491882327c72a8a631c06061430c84b3153503be26c83e903ca13a459684bd1e81036e00c8009158612847338acb094e31047108c9e818f042c1288da4817300240098ac2811700144b7800915862b5c48c8f9515a22b2c4df80b9094e0f446d48c8480eb142c27786a90d56386c5594061959600241f0805315862b441e882c70e2a298a029cad100122b0c58c8ad8803b43145594019800a2b5c2c2800500122b0c56b8df515962b442c080190a4207f4344868304fe1f8200cc00515ae00245618df515962b441268ad8802314b46fa400980c225bc56a8ad1235a280c0b4808b1596002400889bf1f26380c58b801d188100460028009029225bc56a807515ae2b448d68a0301162b2c2ae8169097e142c00c811d0aca3d8c008817b0c860f3c80c84d50f2a1e2406d838f018e0724029821081b716cc77c8c5c801300144b78ad515ae2b448d68a0301162b2c00c811d017226fc0048f63002207640bd86431bda2a6c2d98151186d02e60a78c1516220072045cad5235a280c4b78ad10172052456a91ad140625bc56880db137e157c04540db800a2b5c2b181ab01b600b40f940b9838a26fc2af814f011501d603a80448117007c1cf8a7f06aa0acc51c401d829e157c28884bf0ade069400e82e3036d01d60028ad512de05a40e68ad703fe159456889bf0a22053c60b8c431f26380a026c4e30a8901168d68a028033001456b80190fe6280a00cc01900c22b542a4865914fe2b4402289bf073e25bc0a7804c80c3001410c8ad6809b2b442aa801f97921aec5df4019800a3a0456b4013800a2b4456b8f6314c600242b2840100322b2c1f083d100263a0456c40198802002403040138cca129c31586431a0100460028ad7122615944398ad512de004c0028ad10022280c2b78ad7034a07640e28a9b0b661a8c5658151185a2c4c00c8c228027244c0458515005a004c0028ad71ec601340bd86431669004e0028ad70aca00b4565805315a215741c7800900261f3c4398ad5097e0044501896f02d215bc7b181a503561bfc19a879b15663e2400f86a900ea0eb46cf4053889e03ba00fc4bf1f12014c3548ab3003e0eb43da8eef0dad022e002896f15ae244c2b280c7069a2a6a00cc55d057500260028ad70aca002400380ff15360d344b74011800a2b5c2b2820708e604241058011038e0d941c89031161e022a008c00515ae082c0f082070536004400c8d9b0171082e2b28a3b0e8e3d840878365022504260028ad115ae07742b28009000e03fc2d986a3041628ec6a481091d020b5a105c00515ae1594004800701fe2a6c021835b12dd077e0ef8fbd06ca1e3c0434207800a2b5c2b285810fb60ecc721880509f2125c36b41ff800a160456b41fd800a2b5c2b185cf079e15944df8acb08020f7c1f08f5718e61634003804103fe298c0608be916a6109c0fe41ff855a0afc1118b7f147107f667e8f5717c507e624a8f4883b315947f041a3800a27520cec0dd208d065600283c0831b190c5658ad102f62b0c1e88c8a83030014537414b800a2b82015c363005606040a5841b1a1106062138a8082f72b64531862b159505d60028aa882870014578407f800a01fa08fc005155203c6002822480bf001456b4057800a0992024c00512450116002804d15ad003e02b8930801b06c408d4005801a00140078470800b003c0028a9a8067095c1c682a7055217cc2518551063d009e1cc811e801f0d340bf8005800a06740078175001a00141aa82b11451003e00781dd0009003e1a69137131a001449b88d30ada12dc15889490bfa110c4c185770a3a1a740784005801e009c00281431f22012401980451366009c7c8913708ea15c455589f7032a0e7c2948aa71fd203cc0528aa51ba6053c54f853500bd050e0078143069a00ca0a1c049008a003c00291371556241c1b389f680930d34007c0490066003c1a582a2801f0124019800d0ae2050c00785310d4617640bd8cb0828701240199137131a253c4aa89310286469c4694143834609541c0830d031a3f4407985410ad61c8c0ec898905ba06044b34049a26e012449b895502862634469844311cd0126006804912bd050e7c8814283df219c52f41d591da442a0e5c069030906d60868221034f05340a889bc833b0b9c0a1417f868e25ba0a1c00d004e050c4af4049926201244c14143804e050c164834b129105ee34e89828287009c0a1896e82eb00344af4143801a009c0a141718d9a0fe4451416d820a04da029c51900a505762578212828f157c897400f8716003a015c50b005504fe0828fac800b0bb400240c98192098209cc1af027d041e03a8da081f3184c22640f18f621ebc37786ed0cea05fc36340ef820a02661fc849c80ef3d9485083168093459c39287ad0a3a0e54125403795aa05c4559403180920be44f5402f804a31042728c92801b0bb4002849105da00142b8903b001a0bb41558004801b003417684910009007e1d4821d065d003600680ef004e0a3407c8ebf0f6e1dac49b82eb01de009c146800d01f23afc3d58d4d126e41344b3801f071e)) (q (ReplayFast.packedGroup 6 0x2c01482bf0586009c03140af86a60022031ca3306760022013c00b06aa00a2005c02701aa0afc8d6845301ba006415689191b2e411c2b182750502018c00583db085e0b6407d849b0d9a0ba2005c137020a411c6cb85c70ac63dec229846900161f14057855301b2126c11b853281b33d242cc406388a604cc21e80411b7a0282013c2bf055a3dec06e80190586063448c8d97208e09f487e8233087a3ae200cc2c3003203247b182bf055a018c6fa802901b20dfc1a7802720a6291a06cc34f133d018e1bd80628193032406ac2bf00a50326161805f069e0252031c063005237d404a406380c60b1c15f82ad01aa062c06480d91bea16040cd8f9301d2186401590fb147d03a67938d471be1036616181c8819303640c580c901aa05b407440d5832a3d8c06a406380c606547b18df500520356052818a80c70b0c06d82c7057e16046fa8029043246b403183f901aa380c0c540d59bea00a40c585810b0a0b1c06a82bf1bea018c1fb80f907f20e3406481c303320a240258edf0899035606a817083870afc1638df50b02018c1fb80f9055a3c9c10c8273038604da031c0631be1070e1b783f709321b5c3538741210506662a5838d11461b346f883f7033105c62a5838d019209cc098827f02e23a920ccc0f90512395c5ab40f98b9e080407c417d8b1605f420d8403173d05f65c9840f19ed05ee2a4858282f32aac0a889ce82ef13140af41118dba36ca081c103022201fc1a58174822303340294103820604fa087c3850de209b2083c1c7009101ee0d6829921ea01ea081c2b70091037e104810721f90336158813f05620b2408180df057a0b2c36e8f9d123203342418a8282070af41588a5081cb158c2829046801b06b400640e18ac63e2a06fc2cb05622a32066c8ff135602ec52840b5832606445b040758a7a2822030c9a5016a2722003c117056e0a7415882ab057201d41d182a1019a1b5c00381af06d60dd40d881ad004606148738e0500c21a3c71f400786d60dd406f800721ce1acc3b88afe81bf430406f40cd80ea0ae415882a1053a0adc2a881af06d60dd42a781b1035a0e8c0668d9f171214240398023221a439c1fd80a31e7e2bfc05180ae819b0ae415882a1053a0adc1ba80cd1c0a038427a82a10aa2126a070c5510a964434051861915fe160403040cd835e06b48628b8880eb0a8414e81af06ea06b41d18075064a01bc862818480eb0aac15882a1053a0adc0d781ad019a2e240708061835a022c03a8e5100c102be57d8b1b015e2c52066c0cd014615442a5817b1fee1602070c2a11b55037e57e8f1315fd033657e820515fd017602e80cd03ae00a47ea8103057a087a066c1d7022244dc0db864300ba075c01483a5222e3bac088810f02f203340cc80e903760382066c03d00763fb202ed1a701ca464c831805d02ee0e2c0eb8bd5019a070a02ec38b074a039406f91a702220174024417781ca0e940c4847a81bf445c06f40e5874a11ec0bb817d0fb205dc0be84c1005204440728fed09ae3894247419996ee066460d40e582fa05dc26080290222043c07481e081bf083c0e140cd874a3bac001847a80bb039406683a501be0174014807f03c314c418781bb0785036e0e48094809b072402680da83a30e5c84681b8809b01341a3807f019507261a9805e800b00144e64029800a00a20e3c005199d06ee002917a836f00148c4418d800a28da0bdc00521c504fe0028a8a825f001425c410b800a2be2084c00515d103fe0028a9081ef001455e40ef800a2bd206dc00512d9035e0028aa0819700144ae40c7800a2a5a05cc00512c90256002898a811700144a24085800a289a03ac00513c101860028a2e80a70014526404d800a233a022c005141d00fe4df80bd159500de5bd818f18410076056812f22e500260028ad7006e2b544b780090db236cc009c343156500260028ad7003200dc56a800914fe004c2be803e80270bcc004c009009a1d4456c80610e4e1e4c00e80450026298c06e8acb07c2014a009c005016e2b5c00c803715aa2b440048ac3002626fc2af896f029e142c18b825501ee2b2c3138563027e032c0d781be803b00244b7806106aa28e4391804d0eae007406a80d7008e063200ec095006e2b540048ac3002626fc8d68a03073e0afc09b8a631b6e03cc12a8e0b04e2192400e406192de00245618013137e2b440a78ad90bf606dc1e480b714c6011415f8a390c32021460c803d16e901363948ad100122b0c00989bf12de0f241aa8a63057e28e2022c00515ae00245618013137e11a40304037808a001404580b915660e7426c8037009a2b642b7801915ae1b644b790350e6635ec03a83e90caa3a5a045c0b915660e74565896f206a1cc43c8808a817300140268ad908562b5a045c0190a1600245618ad1002612fc1e8855d045e26fa026c009158617ec4b781690ade01348d481d114fe03cc33180da809b00144b784d9011602e44df800915ae00642be81690ade142c56187330e6e35ec06386c90cbe0094077804d07d2124c5c084e9162a356a026c56f034a1274708844f1596129c2b08b27009a324a077c005018e197c39a86ef0e620024561808b15ae17ec4b784d9003215f40b481cd020a126424b80ef188a2cb48c240ef800a022c05c89bf0d9200943248ad7003215f4332856f034a) (ReplayFast.packedGroup 6 0x324c64281c9193d04be01480950ac604bc4af8f9702fd04be04a812f059a259c01482d3067a25ba097c09507660fc404a802908721f6c01480950ac60ecc0d684531ace154c09780868287157c4c1413382960252097c56307b613246cb8f8b0b220ce2088c15f1fd904365b781c716d904166828d1903a22eba080cc9f040a321206dcba303862eb2050c1570c9e166a03bc20d0da501665b284e516dd000600086f90ebe04ba027c15900160b3c02783a7020201641de838706962092027c0db020201dc02c8167028617f408287c90f961e643a78341009e0954050810d1572006c551404f805a303c354804f02ca002c52e811114d629b42b78f88820b059c01686711b5501de06d8167234e050c00589ed141204041d38a0b077a01dc1c389f681b700b408080591f2a0e9c1de8387069626ca02cc143059e0b24016800b1432291406d80591f3a267a027c02d0dba013a080c6dd0059013e0168d3d059200b4027814302ce002c50c8f95133e2e4448c8a44809f059c0168ccb030216140bd85fd009e04cc843404f805a161434f8cbf086a10ec607802d197e0b2477285c30b0615942a3817b093a040483681050262006c0528ec1009e008a0c0c167040e0b3c164919482cf0b3c0058a71005a050c16482cf02b21b745758dab1f3a3e5c527864913ae15540608385030206f439187290eaa1d440b3913d157e07b400d8aaa83032bcc7ce89d7029e00a20acc2d30059050e16482b706422552072c56301ca3e2c2178e10827f1d24476846c821318a421840ef87ea08e2050c3851f4d00b60c083b5035200b40848181076a050c0ca800b0142056410140a1830204fc050802d076a050c02283c70ec635340148cd9062603ba0c0c02d00120b2410980288287050c004833d01ed050e16480f70682014a016c195012a085c0168009012a002c0c08143034644cc1a7872500a61d9415983c7027d085e164821386aa014a108c59f20bd080e004813f0302080c0d1420f8cfa3802106c2f70da9080610681ef04023272106cc87033e3212105ccab191205f464f419d833a06644f1412f880204ba000c401000103fe21680fe8413107c07f42078bfe03fa102c42101fd080620e80fe83ff12a407f41fd8a5603fa0fcc4b501fd07ce20d80fe83df106407f41e9884a03fa0f2c41501fd077e20980fe83b7103c07f41d7881a03fa0e8c40901fd072620380fe838f101407f41c3880603fa0dac42901fd069e21380fe833f108c07f419d8c0203fa0ccc5fb01fd05be02e8044821b0e040b7403f807e065a06bc0d70219065e0048912831b0df4133400d801a076a0c5c6d90d9d05f620b80fe82472dd464f812317fd05d60378fb68107020c07f407580ea284207cc1f907fd02a605480f8812305d40cf8090805700ac22680fe82f3129c07f4175974e065c5b341738b8e3732002c1bb000905c603f8174804f009c1aa835106822582013c0270fe1026e225809b01fd0086223802101fd054e1e880fe826f0bfc89840ff826e03fc561414b85a600a207fc14b0dba03fc1d38f99153d03fe0a586dd05da054c052814b01fe30820a9c1531f3a052a0b6c4530cc63a3c74b849f022e40f20a9cac3026f0d4c4bb4135923200a208cceb50aca06ac08c845303be11ca08cc453100a11ca07fc1491ece05ca07cc8d7017e26c2054c0a911e903a61a9802880f701ec14c8a750311037e6a680dd8ec64502064c2df074209ea061c3871ded022e0458aaa80bf0254085913700bd0286005818080bf03dc19d805e81370284061809b01922e72065c9db02a6263a045c69d15e50216042834d0696022a042c08506aa032a002c0a50d46001460e40db949e3dcc52240a78766029a06cc0bf03de02ec4dd40d7836a069c4d640c7955605340bc40a788f6029c82d84f91be502e66f88582814f02e402e80da80b718d4053805a8173068c06380d701ba0af47ea80b9019603fc19f80848173087c05c83330115031e7ea80dd01b2032c07f833b018d03661c181dd012a050c02f813f029a036206bc0df01ae02ec0c040d7830203a406e80f900520d3406b40f981be03e404a814320821c8c39487550e2210fc0a58dd3224603cc08c8649027e382c1cd80f70d6a07a207cc10b01ba05d489b8fd501ee0cc402f40bf817a02fc4d340e981be03a407c8fd508ba00a407b81a3021621dc05e87290e220cec02f8eeb01e640a207cc0dd02e903a606e817501d244dc02f40e988ba0d1401440dfa35a012206ed1ad01e103662af81d081ab316c5dd818f18690326061840d1765030e050809b0846102c5cf409b884e109404d40a186d20de421484131a25009e1a985a8803310ec30c400b8192002c00c802901ba158c75d4019804e0b0c1b9400b804e0b0c15f80c9001646b400c82c7055a028430c84410c260f4c29685e506561f943a480de81430b0c15f8027019202847c680d481430b0c15682bf003246b400580c9004e028406a819d01b218cc793825f0185036674b8e11054a3c1c5be87e4814304d409984ff0142384406c8041087a0f8a050c437065a01b419580a109ee1d2206ccd9701ab0d24014402182fa162c6018020815f02d4623406b87fa0fe4299406389ea10bc7fd40278586009c0578028804f032400582bf055a037482385631d7618cc03582768017)))) (q (q (ReplayFast.packedGroup 6 0x2bc1fd81f51c2a36a40148c731866063c62c41f598e6025604a8d2883d702bc5ca8bb903cf17041ef85c107ca0202057c1e7172a02bc5da819f175502be0f584f703ea36a4057802883eb07ac2788b33039107ae1728b330379079e0d38ca083c313c40e441bd810207240238e6f0b22163427684c8801f003c5ae415783ca075c5ae414b9a42069c5d240d58bce00b2056c5e3005901ce03e8295034e035202fc103201a017c147802d0295017e147800900be00b405680b7164a01cc22c863d0b8e17140de8ca5065a03e635d802480e701cc07c40ada01a02b40ab41df8e92370a056c68514cd0106020806d0866027a006c4450019001605680048233046400241d9853e0012070c0e100090116022800481df03bc002410982120012072c0e5000904d609a80048023004400241d39da600120c5c18b00090746169800483933a3400240b9817200120e3c69f000905ee0bd8004838b076400241c1885600120ddc241000906e617d8004836f21cc002419583a600120c6c219000905e618c800482ef11a400241718fe600120b7cfb30009050e60780048273246400241319ece0012093cf97000904963a98004823f3df4002411d8e8e0012088ce3f000904366f78004821736ac00241079b2e0012082c52d0009040e36c800482031b7400240f78b0a0012078c5810009036e2bf8004816f15f400240b58aca0012059c563000902560f48d32811b37d40024085898e0492040d047000901fe2c1800480e300141c88f7680bf00e4082891c80af352400240499f3a0012016c619005a1842006c10d16e632540e88c86800b00140048048800b017c002813300ad001602b800d00fe00140b8400d9f3a017403882bd010a040c1458053023a01fc00687350e22049c05b8d791fda0234059400d80e205bc081839f00ba021408e8107039e05940064053823a3e7407886a31f3a06ec029810302de03d46024053816a3e740298081012902d67ce811d05620af4078805d03f6467c088909f011a3b9a059d137036e190c600808581b6040a038c00901e20212006c3bb057a05bc00680950012012403f81ab226e01c477385670f1e3a1c0bb81e080e3190c0db915b01ed00360048049020605bc07a82bd1c860a2c1dd83b9226e0c2c099807f001a05a41ea810107d6431410d86e30982190c0db80b5011a3002006c009009201fc081816f01ea0e7c114828b226e042c5f881cf233e07ec39a81110e2202dc006812900e201cc0fc8c3b1c8e30fa056c0b3015a360a08ac3df004104160bc80391249008e0d881af00450406080824307d504060048103226e3b82066c619005a32ea060c2fd005a1862048c39d20a1023e48e88dd018223f2032c0730041017e004805f01e2078404a405f8cca435c02f404d9ab200b476240458dba43a200ac015020100e60fc81ff15d500b601c802d195100e600485c3005a18342e085bf045200e41f4824f031a1ce43a18065048a023a01cc5bd0b8200e402280e10b8600b436e860d0b7e324c7108c410052064c5b882471c423ac403683eb1ce60c140f34045807216f401685c10c1a038401481fd193900e6306802d0b8216fc01c8009009201341d3824f019a050c08a804501ea04140488094820b3a2c36b84990209036e07a80448073182c370824f0b8600b42e0820100720e9c1da8c630c1618342de85bf0b1e16ac114811f175a036c7108c5502620bb41778c2d057a0ac41dd81b702720abc2458453038104c60c981f50e7a1d6438d835719ce0c543eb84f51a61047e2e1802d18c60bc4004811e80730ed42e1802d18c617042de85bf0c1a16341148d011a5a00e41788f3b0e7a1d641278245175633940e882090e360652027c04f1909041660586bb1819023e0988b8480cb050c03287a51c9a023c185810520da13e45b381d1189d063663182011e76036a086c10d0412077c6414143828633f45c781df19e5050e0a1820903a234420a1cb9b038e2e9a080c1011a0104c667081d119c5040668a81d11755013e5b881d1192500b6305860d005a013c57581ff0012249207ecb6d03b6320a031c1f316ed013e2e0860b005a042c2de80e0805b18340bc81f90b8216f4004804901c2247200ac0150386076c5ca401599f207cc5d0400b837a002c5b681ef16e9002e0d3800a801f2d7c0eb8b5a801732240f98100801300241a981c88013013c004800b005200b448c8025040e00a401686c91d2e399c039813100c6365a005c00b129e1aa4014820b005a00541be80fd0ac6002c49882970eca1c943a782e712aa09540c681eb028624c44c1800f0abe257c50d80b7208e365c1078e35060e1b5a0a1c149028606e200ac029001600b40d581c5041608b400a8e8d099a3d3a105c453005a24643448683208e04c424f4207805a37d401440db81b6345c5d681d11a05080e01582e5013508066318e7100722e3a06dc0db19f6076c5cb40db83e6036a0f6c1e516e1018603089a70c56272a0e4c04f001106f60808b708353053c0a88992829b27440a681a3954a053c4d941959a4a345470a8c52830334d40d38d2682fb05f46868d2703e62eda0bec17d1a0e07a45cc417d82fa08245d8417f83fa32d20b3cca903e62dea0accc911952070c64d41578402082a0a5c14b02ae32240e18c9682af07bc0eb8c828297) (q (ReplayFast.packedGroup 6 0x2baa039c02715b101be01389d680cf18ac531405b828a0472022c0010012020c0518b708083017c650403583560464002c0050119000601a8041006a01240808009004e000407686431bae023c5f740418712011201ac197000203a2017c0350b2a0f641574017835a005c04280d320b5005e22980d1010e0262000c08d08a602cc0008533002e06b471c8e42802f009c00480010a66249400281b106e203040208b2d164a13d41fe81a703de19b4747811b00e6403c58e4005801214cc22980b303923d247de816d220e0452000c0270012114c02d83b501563a3c000849d085e041c8c780e080030024013808901563a3c059807f020a2484229919f022e3a5c36680011616046c6fe84cb000a02c40a3837705023802000c0091d2e1924079801900b611740378067005e005c00080d707ae33644744117801207ec1fc8dfd02ed02ae00480b3011201fc082892100b61b240b88e67085e03cc08380e1050646d485d88e8811304bc1a9805b83a2065a003c009022e114c05981f70112001c0e48f4909863a5c0558ebb07ba038c0ea805a822f114c05981f70356130408b8fbc828b0024233402b804200ac0a28b4b1e9105167a48b01040a2d2205fc027017d002e00586d0810b06bc0424055828a01520a8c00b0339051e059848c82770414865413782024692088c6911e9d040e005861880f70ebc03d40d7801223fa036c00900da442a05cc0a501ae1a8c2d98c1c804f040c8598103004e03dc0dd802509ea02e206cc00901b2079448e409ba06a00a202cc16b1899005e00b81710049005e0048137002e2bec1ea809b08a602cc02c85530276036c6ee410f870e0c0a00bc1391d2e178c22981370276023421d81d30b7a2bec0e486791dbe3a6c00b86990222041c05984bb0d9a043c6b8413b8a66023209bc08d022b0414045405b820a3a5c01085e300b5036e2cf8591028a114c24e8e9700de04e402a808704de0f6c33f81d32022041a02dc45303a6008402d802c80e700247338e1108a602cc24684891d7604ec04e8afb09863a1a027c00922ca072a006c0090611002e0b7800b0012009c081917f0146036c05784f90a65002e004800b028e18e405984de8017009c00681db001500360058137001a38843458072801b00340058e49026e013a005c147026e002c89b802903360d22006c1370b1a194c0a8800d022a0fec299820282a30024329858d026e449c30281fb07cd003600485e50bce126c2508e0d0a9a07ec0ba8ecf0019051e89b800905a104de0048027014504d605a87ce80f3011c0aa401f8ade05a40a7855f003e0d6403c86bb026d044626381c8810b02cc0428e86821f09e414340e782ae0542057c135001201cc0578c4d02b201b47398191184102be03981391e0500de01b8c4c80e7036c07385f7015e2dec2fb8205034e341c5a6807303c214ca073c0e7177604e463981671731039e65480e7021e07cc648410f827231ca073c1f302a2039c039c0291b5201ca073c0db0a662d3c0f080ae81b705f406d80e7021e34ac0f48bba821f06d40cf8bb081cf05f406d8181176d036e06d80b318e5010e0218de101cd01960338064813f095405d810e80f308c40a3404196422cb40eb8b2480771a3c088400d8a66003200cc229003200ec72e80b3008210bc0784041803200ec03c8453016603c411480410a663d2c5a28f488077006405982291b220584036803b013e10dc078409f8012027a0b0c16100f208a40bd8b7c82c308a405980e10032179c2de8f2b01e100661148e9700320384774818480333a5c708813900f208a404681610032062c5818b7c831708a409c8e97011a062c00cc67f0031062e0598e9d04523844046816100f23c145be4161816605840b98e9c830b38440598d9102c200820bbc107085e05da03cc22900f10106004804080f3061479380791a8e0a7473341859c220a9474b414b809202944af814b020230820bdc0e1050a041a0b8c1390d923a5a092c4af017a350c748411f819a02b436740bf809e035400540a180120f52047c08f014202fc05d89ca8143023c05f8a6880ab13cc0c240278206071c013867d0316040c2cd80550582165c08f4055814244dc02a40a182e2028208fd06d0249034e05980d2814300240e0811f020a063c2cb81c3004e0284160812481a7114c0698e96824b049432240a1823e04140c781c302063e141b2836d0caa009c0b7817b093e36140fd8fa10601009e08181e70c1202843079137004d05ae0b5816913f9079e081906483cb08ac46c41db8d1603da0e1c1c120d9063e0818e1c81fb03f40c7408b8346384474b80fd193e07b46c7404f8116013a05cc6550171068e09c804d1d2d03f607e81db034e325a0c7cc9303da327a0abc1f303de2eea0a8cb99034e343a0a6c1a91415052e0d182ed02a20532007c00f0296309c0ed8c2a8297003c0ab81a7184903f65ba81d716dd02be07e814b015e076c5dd40fd9a56346c0f28bb0815f075c0a5408b81fa070c045409580421264085408b83e62dba031c6a301162d8a00ac09500c6079c00a409580c602545d08bab03ae2ee204ac095034e076c68f40959a52079468a4063812a02bc0318baa815f02540f98ca0812b2ccc05781eb031e02040708047037a39e404a41bd81c2114c0598f490379063e64582e503d6) (ReplayFast.packedGroup 6 0x4dc009c10100ba0744058815901522fba008c1b90003000c10a801106a600040ec89be8023077404340058492051a000c353000a06340018a03076600140d68001004206cc008825b15a2053c00980e91596072404e80170b2216340174013800609645018c15022609cc04e803f179900460508ad10006280c0d6800104a62a6c0288012800b000c50180210766030400f400186a6001400080b10366035c05d8acb00ce2f4a000c00506a636dc5688523029e44c439387930006157c50181ad016645540df8a7f0c4e0002002c35314c5000e0e68033002202d40d58027000a00640b48353005603c40018035039201546ee83f900d2036a001c64708a624ec0b484d90356073400181c9028204447cf80f91891000e701800307f23842015c01909b20734015803900e2016a01cc35302d200d609881c50d4616cc624402b803205a428c84d9016a07340a48035007200ac03e803d03421c846a68e3d01e603c4620843701d612745e0845b015500ae0e6801909b200d401c816916ca014c01540398e92051409e8134806b0064024839109b206ac0e6802b030e1d246ff87b504e6015a015c35302d231040748aca803302d400c4029816a06da002c027002202d40028019836e0282002c56f0022009c0028029003200ac07980ed1cce198c4aa402b8822354200cc011009225ba002c1ab00520724229893b003202d40e6907f000a050408884cb02be372c4a440278022009c01a8028804f00cc0b881cd0106009c26c816916e2060462040278066007c081822902e200ac013834307e500ae06a8c92804f00b42f48c74802300cc0088039004e0734050816906a600ac4df8101069a32a462680e9030e006c4d8402b8166049c4df4027831a00e4019801102e20114015808303fa0664013804100c20aa400f80ad218a26ac07680f50e161c3c6a68783012203fc4da8153136d00ae015801e80730044498403382f60044037804900430d4c039401f833205c464f4011806606cc008801f004214cc046801e8043023422980b303ee008405f808b01aa0ff47a4808915f62c9403c8116804302cc0ba8e9d02e6041a003c0b3000e399c023806b041e0082003c0070211007e00f81b301ae04040138199010a02f45ed4027804e32fa00fc06d0366036401c80d717b6017c565806717c9004601981b30086019406b80110142007c4c1835315a1007e2af801f12de253c1cc816080cb06340508065008602042b78db70366069404c806d01b22b2c0748bcc813302142b080bd02362f345838bd30e5a11847aa809880db0e640b58a6915ca157c0b0406582de02c4059810701f610bc0464043808602cc0d981cd0202058c0c680f70cb6028409980e501a205a475d813f1899010e014809f02f201b2019c065008600cc04d809f82f200a4541839f0286063435480a117922b9204dc029055601b606e856f003e02640ae8a868067010c032806d00662b2c0398a7f02ba15bc06e403380860194036809b159601b40d980bd01d202e45928d5f031a0ec43318e8f00da23545598735066e1c4454d809f0065026e032806d00e5010e0328029013601b40418042813700a404d808300722dc204dc2bd014501b606f839900da026c050406d81a601b412b916f0cc60ec406780f305523e9415340cf807245043b3871101ea020c014406d81a600e406f80e100da059406780ed02fa02140cc80af17fe013406687eb005901b61cc81cf01da01b2070c1cd02ae0f8409580be81a7034c06ec18d0141034e06f80dd0f320e642b7905701e6034c74786630d5212841f4816b06522b92069c0df023a033e1cc806d82d62a0a032c13903a201940e6808d019e034c02680e11c2201b4044ce11011a02fc0948123090a066404481bc81c304ac24c80fc81a702342298e971cce04640ab8176819f198c7478e971cce17c427a8808813b038c1ed810680cb00640c680a100ca25bc00f8ad080cb15bc1bf816706a625241548954805703540d1402188a602cc082810700ca05d4010802b1e9205c4044cafb010605ea032c10708a602cc0fb81ab019e01947de406b81aa02b4250404788a6038474e8e111f7a011c035802280cf019c042812d011101b604e806c813f03cc069404380e62b44565814f008500160d58011000901b603681068003027c0004043824a0002004c0090085009e013811e830300240ef40d5804e0352031c02700c502b601380ac80a7014c000417d90c60002016c027005900e60138039000105ee013898c8183009c060410980120422072c00901c904fe004813e82eb00240ea417183f20002091c1230001020e04180008153002405440c7804e031a030c02700c101d60138074825b009c0964031806200020b7c027099905760ae800082db00240f1409d80120272066c027019905ae85e800082cf42d400041618e5600020acc0271049055e00481fa82ab00248b2414780124682095c009220d04a60c1800082430024875411da146000208dd02100010466004901e822f3fd40004115801237aa051c009014503d60958000817702ec00040ed81ea000205ec0bd000103ae090800081d312bc00040d7801203b2069c12900010346013863e8163009c32140ab801203aa04cc02715e5023e0138a108113009c5304087804e002416b4085804e))) (q (q (ReplayFast.packedGroup 4 0x380c00d400980020e1c895800d057a3e4c0048e030272006e0018005006201d40588bc303262d52009c10302a22dd2006c013001a355c0418005213600b40738bb0802700340bf8001070e44ac00980cd005a17a45fc82b5015d004e42984f9015d0036002800d06be0652006c0050036012c0ca4005803a004c014800d000a007400980971b6a006e584813a800b00740098105001a024c00f802b000a0c12009c003002600740068093012e008c000801f003600840f88c1d00060004009801f001a007404980970046006c0108049029900861c3810f04d20db40808076803700040068049003a024c00f80a5227e0e1c17080050601003600180010026007c50580210262006c013804f0066003401781f10202000c61c8d3b0bfa032a017c021004e004c027801f014200bc0004033803e02840008013005600be869810100b100ae00180010262004c5058523003e07c40d48c30804f0074082801080430554000803d0092056a00fc01f003a00846be868f20fa03ba010c001003e00ec3518021218e3af408540218002007c351838700761a3c009831d208a425200fc14300010076051824f003e006e0018013011d00660a58000802700041d291931dd601740808143002213e403f80b3003a0d3400b8121003636240094017857a) (ReplayFast.packedGroup 3 0x1af400a40198012040c016909b22ad0056041800516e9004e00080072326004427b8083000a06640b880a7175201345d84007800204040038009000a00da003c003002200340c38105010600140008007057a004a003c011000200340c38105001204c40028007000602c403a8014801b003400080191faa464c77581ad00120e1c06182df044e01ec0628211212900661aa800d00060b7c000838700123bdc3108bf9047e2792006c34d00310026000810100120294002800d000100260028001001200360298b7a801304e40008387225600340048f931c06006c15580c900b2028200dc00d02da00041c3912b1f26)) (q (ReplayFast.packedGroup 2 0x14008800f020a000400383a5001a004c05b834d0286005c836800a800b00040038eeb000a0254000800723260034008800f020a0624009810d20da050a009c1270001003e00885330106000400391930022002400284f7002600540318019001d00560098001000e464c00884f9001204c40638019004a) (ReplayFast.packedGroup 1 0x3000204ba001c003126e00060068001001204c400880071dd6464c0078105031200140e88114800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24559 : (runProg 6 (evenMask 217) (s24559,get4 s24559 0) p24559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h28 h60 h62 h64 h76 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s24559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4114 u62 62) u76 76) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5262,Z927,Z927⟩,⟨Z1818,(R (R Z7077 u16 16) u80 80),Z1818,Z1818⟩,(R u60 Z2648 60)⟩,⟨⟨Z158,(R (R Z4546 u62 62) u126 126),Z158,Z158⟩,⟨(R u88 Z1136 88),(R Z5552 u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1967,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1967,Z1967⟩,(R u88 Z2873 88)⟩,⟨⟨(R u103 Z330 103),Z4827,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1355 u92 92),(R Z5998 u104 104),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2236 u111 111),(R Z7743 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373⟩,⟨⟨Z557,(R (R Z5036 u76 76) u106 106),Z557,Z557⟩,⟨(R u29 Z1505 29),Z6800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R (R Z5338 u62 62) u126 126),Z984,Z984⟩,⟨Z1834,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1834,Z1834⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z191 u76 76),(R Z4659 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1184 88),Z5620,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z357,(R (R Z4892 u62 62) u126 126),Z357,Z357⟩,⟨Z1404,(R (R Z6314 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u60 Z2256 60),(R Z7786 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3432⟩,⟨⟨(R Z587 u16 16),Z5091,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1580 93),Z6851,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2516 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4247 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z5384,Z1019,Z1019⟩,⟨Z1864,(R (R (R Z7299 u16 16) u80 80) u104 104),Z1864,Z1864⟩,Z2783⟩,⟨⟨Z267,(R Z4735 u76 76),Z267,Z267⟩,⟨(R u88 Z1240 88),(R Z5710 u106 106),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2090 45),(R (R Z7479 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u65 Z441 65),(R Z4942 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,(R u45 Z2304 45),Z3496⟩,⟨⟨Z715,Z5148,Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6917 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2551 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4364 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,Z5460,Z1091,Z1091⟩,⟨Z1927,(R (R Z7401 u16 16) u80 80),Z1927,Z1927⟩,(R u127 Z2831 127)⟩,⟨⟨Z291,Z4770,Z291,Z291⟩,⟨(R u93 Z1286 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z7589 u104 104),Z2199,Z2199⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z510 u106 106),(R Z4991 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1476 29),Z6759,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2338 45),Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5203,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1760 u106 106),Z6994,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2591 49),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,(R (R Z5283 u62 62) u126 126),Z933,Z933⟩,⟨Z1822,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1822,Z1822⟩,Z2666⟩,⟨⟨Z163,(R Z4563 u106 106),Z163,Z163⟩,⟨Z1146,(R (R Z5575 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1972 u104 104),(R (R Z7447 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u88 Z2881 88)⟩,⟨⟨(R u103 Z335 103),Z4838,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1359 u92 92),Z6062,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2241 u111 111),Z7748,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3385⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5045 u62 62) u76 76) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),Z6812,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2494 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4183 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5350 u62 62) u126 126),Z989,Z989⟩,⟨Z1838,(R Z7265 u104 104),Z1838,Z1838⟩,Z2747⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4668 u62 62) u106 106) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1228 88),(R (R Z5645 u62 62) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2043,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2043,Z2043⟩,Z2999⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4907 u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1409 u92 92),(R (R Z6322 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 Z2261 60),(R Z7803 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3455⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5103,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1590 93),(R Z6857 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2521 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4270,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1027 88),Z5404,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1868,(R (R Z7304 u16 16) u80 80),Z1868,Z1868⟩,Z2787⟩,⟨⟨Z276,(R Z4742 u76 76),Z276,Z276⟩,⟨(R u88 Z1244 88),Z5721,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R Z2133 u106 106),(R (R Z7484 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3242 127)⟩,⟨⟨Z459,(R (R (R Z4950 u62 62) u76 76) u126 126),Z459,Z459⟩,⟨(R u28 Z1427 28),(R Z6538 u104 104),(R u28 Z1427 28),(R u28 Z1427 28)⟩,(R u109 Z2315 109),Z3503⟩,⟨⟨(R Z721 u80 80),Z5161,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6936 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2555 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),(R (R Z5479 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1936,(R (R Z7406 u16 16) u80 80),Z1936,Z1936⟩,Z2843⟩,⟨⟨Z295,(R (R Z4782 u62 62) u126 126),Z295,Z295⟩,⟨(R u93 Z1299 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,(R (R Z7611 u64 64) u104 104),Z2211,Z2211⟩,Z3320⟩,⟨⟨Z519,(R (R Z5005 u76 76) u106 106),Z519,Z519⟩,⟨(R u93 Z1486 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2381 u106 106) u126 126),Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5211,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z7016,Z1765,Z1765⟩,(R u113 Z2605 113),(R (R Z4043 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z957,(R (R Z5308 u62 62) u126 126),Z957,Z957⟩,⟨Z1826,(R (R Z7192 u16 16) u80 80),Z1826,Z1826⟩,(R Z2675 u124 124)⟩,⟨⟨Z167,(R Z4595 u106 106),Z167,Z167⟩,⟨(R Z1170 u24 24),Z5593,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1976 u104 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z342 103),Z4855,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 Z1368 28),(R (R Z6175 u16 16) u80 80),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2246,(R Z7769 u104 104),Z2246,Z2246⟩,Z3395⟩,⟨⟨(R u28 Z568 28),Z5058,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R u93 Z1534 93),Z6841,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2508 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z997 28),Z5359,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1847,Z7275,Z1847,Z1847⟩,Z2764⟩,⟨⟨(R u65 Z232 65),(R (R Z4701 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1232 88),Z5657,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2047,(R (R Z7471 u16 16) u80 80),Z2047,Z2047⟩,(R u127 Z3042 127)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4919 u62 62) u76 76) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u28 Z1414 28),(R (R Z6329 u16 16) u80 80),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7815 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6862 u64 64) u104 104),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2526 49),Z3761⟩⟩,⟨⟨⟨Z88,(R (R Z4307 u62 62) u126 126),Z88,Z88⟩,⟨(R Z1039 u92 92),(R (R Z5429 u62 62) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u45 Z1880 45),(R Z7370 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u103 Z2816 103)⟩,⟨⟨Z283,(R Z4747 u76 76),Z283,Z283⟩,⟨(R u88 Z1248 88),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2156,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2156,Z2156⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z475,(R (R Z4972 u76 76) u106 106),Z475,Z475⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R Z6716 u16 16) u80 80),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,(R u109 Z2326 109),Z3531⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5176 u62 62) u106 106) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1723,(R (R Z6940 u16 16) u80 80),Z1723,Z1723⟩,Z2574,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4416 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),(R (R Z5504 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1945,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1945,Z1945⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z299,Z4795,Z299,Z299⟩,⟨(R u28 Z1322 28),(R (R (R Z5845 u62 62) u106 106) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2217,(R Z7626 u64 64),Z2217,Z2217⟩,Z3337⟩,⟨⟨Z531,(R (R Z5014 u76 76) u106 106),Z531,Z531⟩,⟨(R u93 Z1491 93),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2435,Z3633⟩,⟨⟨Z905,Z5224,Z905,Z905⟩,⟨Z1789,(R (R Z7053 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2615 113),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5325 u62 62) u126 126),Z967,Z967⟩,⟨Z1830,(R (R Z7196 u16 16) u80 80),Z1830,Z1830⟩,(R Z2679 u124 124)⟩,⟨⟨Z186,Z4608,Z186,Z186⟩,⟨(R u88 Z1177 88),Z5604,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2022 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u103 Z346 103),Z4864,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1400,(R (R Z6294 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u60 Z2252 60),(R Z7774 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3417⟩,⟨⟨(R u28 Z579 28),Z5069,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u29 Z1556 29),(R Z6847 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4220,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1004 28),(R (R Z5371 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1854,(R Z7291 u64 64),Z1854,Z1854⟩,Z2776⟩,⟨⟨Z259,(R (R Z4714 u62 62) u126 126),Z259,Z259⟩,⟨(R u88 Z1236 88),(R (R Z5678 u62 62) u126 126),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z2052 u39 39),(R (R Z7475 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u1 Z408 1),(R Z4938 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1418 28),(R (R Z6341 u16 16) u80 80),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2298 45),(R Z7836 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3488⟩,⟨⟨(R Z694 u16 16),(R (R Z5136 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u88 Z1641 88),Z6869,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2531 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4326,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7383,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z287,Z4757,Z287,Z287⟩,⟨(R u88 Z1252 88),(R (R Z5748 u62 62) u126 126),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2189,Z7546,Z2189,Z2189⟩,(R u127 Z3298 127)⟩,⟨⟨Z502,(R Z4980 u76 76),Z502,Z502⟩,⟨(R u29 Z1468 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2331 45),Z3585⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5194,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1750,(R (R Z6944 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2587 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4487 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,(R Z5525 u106 106),Z1131,Z1131⟩,⟨Z1949,(R (R Z7417 u16 16) u80 80),Z1949,Z1949⟩,Z2867⟩,⟨⟨Z317,Z4802,Z317,Z317⟩,⟨Z1350,(R (R Z5864 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2225,Z7736,Z2225,Z2225⟩,Z3353⟩,⟨⟨Z551,(R (R Z5022 u76 76) u106 106),Z551,Z551⟩,⟨Z1500,(R (R Z6791 u16 16) u80 80),Z1500,Z1500⟩,(R (R Z2460 u16 16) u64 64),Z3642⟩,⟨⟨Z920,Z5247,Z920,Z920⟩,⟨(R u103 Z1798 103),(R (R Z7073 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u60 Z2633 60),(R (R Z4095 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4115 u62 62) u76 76) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z929,(R (R Z5266 u62 62) u126 126),Z929,Z929⟩,⟨Z1819,(R (R Z7078 u16 16) u80 80),Z1819,Z1819⟩,Z2651⟩,⟨⟨Z159,(R (R Z4547 u62 62) u126 126),Z159,Z159⟩,⟨(R u88 Z1137 88),(R (R Z5557 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1968,(R (R Z7444 u16 16) u80 80),Z1968,Z1968⟩,(R u88 Z2875 88)⟩,⟨⟨Z331,Z4829,Z331,Z331⟩,⟨(R Z1356 u92 92),Z6006,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2237 u111 111),(R Z7745 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),(R Z6805 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4175,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,Z5340,Z985,Z985⟩,⟨Z1835,Z7254,Z1835,Z1835⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z192 u76 76),(R Z4660 u106 106),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1190,(R (R Z5623 u62 62) u126 126),Z1190,Z1190⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z360,(R (R Z4896 u62 62) u126 126),Z360,Z360⟩,⟨Z1406,(R (R Z6315 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u60 Z2258 60),(R Z7797 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5093,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z6853,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2517 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4248 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1021 88),Z5386,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1865 u104 104),(R (R Z7300 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2784 u126 126)⟩,⟨⟨Z269,(R Z4738 u76 76),Z269,Z269⟩,⟨(R u88 Z1241 88),(R (R Z5715 u62 62) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 Z2121 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u65 Z446 65),(R Z4946 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z6350,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,(R u45 Z2306 45),Z3498⟩,⟨⟨(R Z718 u80 80),(R Z5150 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6927,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2552 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4370,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5462 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1928,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1928,Z1928⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2203,(R Z7597 u104 104),Z2203,Z2203⟩,Z3317⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4992 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z6761,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2357 109),Z3614⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5204,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,(R Z7009 u104 104),Z1761,Z1761⟩,(R u113 Z2602 113),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R (R (R Z5296 u62 62) u106 106) u126 126),Z934,Z934⟩,⟨Z1823,(R Z7149 u104 104),Z1823,Z1823⟩,Z2667⟩,⟨⟨Z164,Z4576,Z164,Z164⟩,⟨Z1148,(R (R Z5579 u62 62) u126 126),Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R (R Z7448 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2884 88)⟩,⟨⟨(R u103 Z336 103),Z4840,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1360,(R Z6070 u104 104),Z1360,Z1360⟩,⟨Z2242,Z7749,Z2242,Z2242⟩,Z3392⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5049 u62 62) u76 76) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1529 93),(R Z6817 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2497 49),Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4184 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z991 28),Z5352,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1840,(R Z7266 u104 104),Z1840,Z1840⟩,Z2750⟩,⟨⟨Z218,Z4680,Z218,Z218⟩,⟨(R u88 Z1229 88),(R (R Z5648 u62 62) u126 126),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2044,(R (R Z7468 u16 16) u80 80),Z2044,Z2044⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4910 u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),(R (R Z6323 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u60 Z2262 60),(R (R Z7807 u64 64) u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5113 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R Z6858 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4278,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1028 88),(R (R Z5406 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1869 u104 104),(R (R Z7305 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z277,(R (R Z4744 u76 76) u106 106),Z277,Z277⟩,⟨(R u88 Z1245 88),(R (R Z5723 u62 62) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2150,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2150,Z2150⟩,(R u127 Z3244 127)⟩,⟨⟨Z466,(R Z4960 u76 76),Z466,Z466⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z6606 u104 104),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,(R u109 Z2317 109),Z3505⟩,⟨⟨Z722,(R (R Z5163 u62 62) u126 126),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6937 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2556 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4398,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z5492 u62 62) u106 106) u126 126),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1937,(R (R Z7407 u16 16) u80 80),Z1937,Z1937⟩,Z2846⟩,⟨⟨Z296,Z4787,Z296,Z296⟩,⟨Z1304,(R (R Z5812 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2212,Z7612,Z2212,Z2212⟩,Z3328⟩,⟨⟨Z522,(R Z5006 u76 76),Z522,Z522⟩,⟨(R u93 Z1487 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2383 45),Z3619⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨(R Z1786 u39 39),Z7017,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2612 113),(R (R Z4044 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z5313,Z959,Z959⟩,⟨Z1827,(R (R Z7193 u16 16) u80 80),Z1827,Z1827⟩,(R Z2676 u124 124)⟩,⟨⟨Z177,(R Z4596 u106 106),Z177,Z177⟩,⟨(R Z1171 u24 24),(R Z5601 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2015 103),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z343,(R (R Z4857 u62 62) u126 126),Z343,Z343⟩,⟨(R u28 Z1369 28),Z6223,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2247,(R Z7770 u104 104),Z2247,Z2247⟩,Z3399⟩,⟨⟨(R u28 Z573 28),Z5060,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1553,Z6842,Z1553,Z1553⟩,(R u113 Z2509 113),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4202,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z998 28),(R (R Z5361 u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1848,Z7278,Z1848,Z1848⟩,Z2770⟩,⟨⟨(R u65 Z233 65),(R (R Z4702 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1233 88),(R (R Z5661 u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2048,(R (R Z7472 u16 16) u80 80),Z2048,Z2048⟩,(R u127 Z3043 127)⟩,⟨⟨(R u88 Z385 88),(R Z4921 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u28 Z1415 28),(R (R Z6330 u16 16) u80 80),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7818,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3463⟩,⟨⟨Z671,(R (R Z5125 u62 62) u126 126),Z671,Z671⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6863,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2528 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4308 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,Z5431,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7372 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z284,(R (R (R Z4749 u62 62) u76 76) u126 126),Z284,Z284⟩,⟨(R u88 Z1249 88),Z5738,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2157,Z7494,Z2157,Z2157⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z478,(R Z4973 u76 76),Z478,Z478⟩,⟨(R u60 (R u28 Z1432 28) 60),Z6724,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3533⟩,⟨⟨(R Z747 u16 16),(R (R Z5181 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1734,(R (R Z6941 u16 16) u80 80),Z1734,Z1734⟩,(R u49 Z2576 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4426,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),(R (R Z5519 u62 62) u126 126),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1946,(R (R Z7414 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z300,(R (R Z4797 u62 62) u126 126),Z300,Z300⟩,⟨Z1327,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1327,Z1327⟩,⟨Z2219,(R Z7733 u104 104),Z2219,Z2219⟩,Z3339⟩,⟨⟨Z533,(R Z5015 u76 76),Z533,Z533⟩,⟨(R u93 Z1493 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2457 u16 16),Z3635⟩,⟨⟨Z906,(R Z5228 u106 106),Z906,Z906⟩,⟨(R Z1791 u39 39),(R (R Z7068 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2616 113),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5329,Z970,Z970⟩,⟨Z1831,(R (R Z7197 u16 16) u80 80),Z1831,Z1831⟩,(R Z2680 u124 124)⟩,⟨⟨(R Z188 u76 76),(R (R Z4614 u62 62) u126 126),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u88 Z1179 88),(R (R Z5606 u62 62) u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z2946⟩,⟨⟨Z347,Z4872,Z347,Z347⟩,⟨Z1401,(R (R Z6298 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2253,(R (R Z7775 u64 64) u104 104),Z2253,Z2253⟩,Z3422⟩,⟨⟨Z580,(R (R Z5071 u62 62) u126 126),Z580,Z580⟩,⟨(R u29 Z1564 29),(R Z6848 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2513 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4227 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5376,Z1005,Z1005⟩,⟨Z1858,(R (R Z7294 u16 16) u80 80),Z1858,Z1858⟩,Z2779⟩,⟨⟨Z261,(R (R Z4715 u62 62) u126 126),Z261,Z261⟩,⟨(R u88 Z1237 88),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2053 u39 39),(R (R Z7476 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 (R u28 Z3056 28) 60)⟩,⟨⟨Z429,(R Z4939 u76 76),Z429,Z429⟩,⟨(R u28 Z1419 28),(R (R Z6342 u16 16) u80 80),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 Z2299 45),(R Z7841 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3489⟩,⟨⟨(R Z695 u16 16),Z5139,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u88 Z1647 88),(R Z6873 u64 64),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2532 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5443,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7387 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z288,(R Z4761 u106 106),Z288,Z288⟩,⟨(R u88 Z1253 88),Z5757,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2191,(R Z7551 u64 64),Z2191,Z2191⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4981 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1470 29),Z6755,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2333 45),Z3589⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5195,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1751,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1751,Z1751⟩,(R u49 Z2588 49),Z3875⟩⟩,⟨⟨⟨Z139,(R (R Z4506 u62 62) u126 126),Z139,Z139⟩,⟨(R u88 Z1133 88),(R (R Z5530 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,(R (R Z7418 u16 16) u80 80),Z1950,Z1950⟩,Z2868⟩,⟨⟨(R Z323 u39 39),Z4809,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1351,(R (R Z5970 u16 16) u80 80),Z1351,Z1351⟩,⟨Z2229,Z7738,Z2229,Z2229⟩,Z3357⟩,⟨⟨Z554,(R Z5023 u76 76),Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2461 u16 16) u64 64),Z3644⟩,⟨⟨Z923,Z5249,Z923,Z923⟩,⟨(R u103 Z1808 103),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 Z2645 60),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4116 u62 62) u76 76) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R (R Z5275 u62 62) u126 126),Z931,Z931⟩,⟨Z1820,(R (R Z7079 u16 16) u80 80),Z1820,Z1820⟩,Z2660⟩,⟨⟨Z161,(R (R Z4548 u62 62) u126 126),Z161,Z161⟩,⟨Z1140,(R Z5566 u106 106),Z1140,Z1140⟩,⟨Z1969,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1969,Z1969⟩,Z2877⟩,⟨⟨(R u103 Z333 103),(R Z4831 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1357 u92 92),(R (R Z6042 u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2238 u111 111),(R Z7746 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3378⟩,⟨⟨(R Z560 u76 76),(R Z5042 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),(R Z6810 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3656⟩⟩,⟨⟨⟨Z35,Z4176,Z35,Z35⟩,⟨Z986,Z5341,Z986,Z986⟩,⟨Z1836,(R Z7257 u104 104),Z1836,Z1836⟩,(R Z2731 u125 125)⟩,⟨⟨(R Z193 u76 76),(R (R (R Z4666 u62 62) u106 106) u126 126),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1193,(R (R (R Z5636 u62 62) u106 106) u126 126),Z1193,Z1193⟩,⟨Z2041,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2041,Z2041⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z366,(R (R Z4899 u62 62) u126 126),Z366,Z366⟩,⟨(R Z1407 u92 92),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u60 Z2259 60),(R Z7798 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5098,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R Z6855 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2518 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1022 88),(R (R Z5388 u62 62) u126 126),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1866 u104 104),(R (R Z7301 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨Z270,(R Z4739 u76 76),Z270,Z270⟩,⟨(R u88 Z1242 88),(R Z5718 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2122 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u65 Z447 65),(R Z4947 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1425 28),Z6378,(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u45 Z2312 45),Z3500⟩,⟨⟨(R Z719 u80 80),(R (R Z5155 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6932 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2553 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4374,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z5471 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1930,(R (R Z7404 u16 16) u80 80),Z1930,Z1930⟩,Z2840⟩,⟨⟨Z293,Z4775,Z293,Z293⟩,⟨(R u93 Z1292 93),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,(R Z7607 u104 104),Z2209,Z2209⟩,Z3318⟩,⟨⟨Z512,(R Z4997 u76 76),Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2359 109),Z3615⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5206 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u106 106),(R Z7011 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2603 113),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z5301 u62 62) u126 126),Z936,Z936⟩,⟨Z1824,(R Z7150 u104 104),Z1824,Z1824⟩,Z2670⟩,⟨⟨Z165,(R (R Z4583 u62 62) u126 126),Z165,Z165⟩,⟨Z1167,(R (R Z5582 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R (R Z7450 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2887 u104 104)⟩,⟨⟨Z340,(R (R Z4847 u62 62) u126 126),Z340,Z340⟩,⟨(R u28 Z1362 28),(R (R Z6110 u16 16) u80 80),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2243,(R Z7753 u64 64),Z2243,Z2243⟩,Z3393⟩,⟨⟨Z564,(R (R (R Z5052 u62 62) u76 76) u126 126),Z564,Z564⟩,⟨(R u93 Z1531 93),Z6839,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2506 113),Z3690⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4190,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z5353,Z992,Z992⟩,⟨Z1844,(R Z7269 u104 104),Z1844,Z1844⟩,Z2757⟩,⟨⟨(R u65 Z221 65),(R (R Z4685 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1230 88),Z5653,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2045,(R (R Z7469 u16 16) u80 80),Z2045,Z2045⟩,(R u127 Z3037 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4911 u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),(R (R Z6326 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2273,(R Z7809 u104 104),Z2273,Z2273⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5116,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6860 u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2523 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4294,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,(R (R Z5410 u62 62) u126 126),Z1031,Z1031⟩,⟨(R Z1870 u104 104),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z281,(R Z4745 u76 76),Z281,Z281⟩,⟨(R u88 Z1246 88),(R Z5732 u106 106),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2151,(R (R Z7486 u16 16) u80 80),Z2151,Z2151⟩,(R u127 Z3246 127)⟩,⟨⟨Z471,(R Z4962 u76 76),Z471,Z471⟩,⟨(R u60 (R u28 Z1429 28) 60),(R (R Z6626 u64 64) u104 104),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,(R u109 Z2322 109),Z3506⟩,⟨⟨Z724,(R Z5173 u106 106),Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2557 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4402,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R (R Z5497 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1940,(R (R Z7408 u16 16) u80 80),Z1940,Z1940⟩,Z2852⟩,⟨⟨Z297,Z4788,Z297,Z297⟩,⟨Z1307,(R Z5838 u106 106),Z1307,Z1307⟩,⟨Z2213,(R Z7617 u64 64),Z2213,Z2213⟩,Z3333⟩,⟨⟨Z524,(R Z5007 u76 76),Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2386 45),Z3620⟩,⟨⟨Z894,(R (R Z5220 u62 62) u126 126),Z894,Z894⟩,⟨(R Z1787 u39 39),(R Z7026 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u113 Z2613 113),(R Z4051 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5318,Z960,Z960⟩,⟨Z1828,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1828,Z1828⟩,Z2677⟩,⟨⟨Z179,Z4600,Z179,Z179⟩,⟨(R Z1172 u24 24),Z5602,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z344 103),Z4859,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u28 Z1370 28),(R (R Z6234 u16 16) u80 80),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u60 Z2248 60),(R Z7771 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3408⟩,⟨⟨Z574,Z5064,Z574,Z574⟩,⟨(R u29 Z1554 29),Z6843,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5367,Z999,Z999⟩,⟨Z1852,(R Z7282 u64 64),Z1852,Z1852⟩,Z2772⟩,⟨⟨Z244,(R (R Z4703 u62 62) u126 126),Z244,Z244⟩,⟨(R u88 Z1234 88),Z5674,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2049,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2049,Z2049⟩,(R u127 Z3044 127)⟩,⟨⟨(R u88 Z391 88),(R Z4923 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u28 Z1416 28),(R (R Z6331 u16 16) u80 80),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7822 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3464⟩,⟨⟨(R Z692 u16 16),Z5129,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1606,Z6864,Z1606,Z1606⟩,(R u49 Z2529 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z7374 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z285,Z4751,Z285,Z285⟩,⟨(R u88 Z1250 88),(R (R Z5741 u62 62) u126 126),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2158,Z7495,Z2158,Z2158⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z483,(R (R (R Z4977 u62 62) u76 76) u126 126),Z483,Z483⟩,⟨(R u60 (R u28 Z1433 28) 60),Z6726,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,Z2329,Z3536⟩,⟨⟨(R Z748 u16 16),(R (R Z5185 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1735,(R (R Z6942 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2578 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4434,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1125 88),Z5521,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1947,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1947,Z1947⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z308,Z4800,Z308,Z308⟩,⟨Z1341,(R (R Z5855 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2223,Z7734,Z2223,Z2223⟩,Z3351⟩,⟨⟨Z536,(R Z5017 u76 76),Z536,Z536⟩,⟨(R u93 Z1494 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2458 u16 16) u64 64),Z3639⟩,⟨⟨Z907,(R (R Z5233 u62 62) u126 126),Z907,Z907⟩,⟨(R u103 Z1796 103),(R (R Z7069 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2617 113),(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z5331,Z979,Z979⟩,⟨Z1832,(R (R Z7199 u16 16) u80 80),Z1832,Z1832⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z189 u76 76),(R (R Z4615 u62 62) u126 126),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1180 88),(R Z5610 u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u60 Z2962 60)⟩,⟨⟨Z353,(R (R Z4874 u62 62) u126 126),Z353,Z353⟩,⟨Z1402,(R (R Z6310 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u60 Z2254 60),Z7776,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3424⟩,⟨⟨(R u28 Z581 28),Z5074,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u29 Z1565 29),Z6849,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2514 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4240,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z1009 28),Z5378,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1859,(R (R Z7297 u16 16) u80 80),Z1859,Z1859⟩,(R Z2781 u126 126)⟩,⟨⟨Z262,(R (R Z4716 u62 62) u126 126),Z262,Z262⟩,⟨(R u88 Z1238 88),(R (R Z5700 u62 62) u126 126),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2083,(R (R Z7477 u16 16) u80 80),Z2083,Z2083⟩,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u65 Z434 65),(R Z4940 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z6343 u16 16) u80 80),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u45 Z2302 45),(R Z7842 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3493⟩,⟨⟨Z696,(R Z5141 u106 106),Z696,Z696⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6886 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2549 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4362 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z7389,Z1924,Z1924⟩,(R u103 Z2829 103)⟩,⟨⟨Z289,(R (R Z4766 u62 62) u126 126),Z289,Z289⟩,⟨(R u29 Z1255 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z7556 u64 64),Z2197,Z2197⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4986 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z6756 u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2334 45),Z3594⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5196,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1757,(R Z6958 u64 64),Z1757,Z1757⟩,(R u49 Z2589 49),Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z4507 u62 62) u126 126),Z141,Z141⟩,⟨(R u88 Z1134 88),Z5533,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,(R (R Z7419 u16 16) u80 80),Z1956,Z1956⟩,(R u88 Z2870 88)⟩,⟨⟨Z328,(R (R Z4811 u62 62) u126 126),Z328,Z328⟩,⟨Z1353,Z5974,Z1353,Z1353⟩,⟨Z2231,(R Z7741 u104 104),Z2231,Z2231⟩,Z3359⟩,⟨⟨Z555,(R Z5025 u76 76),Z555,Z555⟩,⟨(R u29 Z1502 29),Z6793,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2473,Z3645⟩,⟨⟨Z924,(R (R Z5256 u62 62) u126 126),Z924,Z924⟩,⟨(R u103 Z1809 103),(R (R Z7075 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 Z2646 60),(R Z4108 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5279,Z932,Z932⟩,⟨Z1821,(R (R Z7080 u16 16) u80 80),Z1821,Z1821⟩,Z2664⟩,⟨⟨Z162,Z4555,Z162,Z162⟩,⟨Z1141,(R (R (R Z5570 u62 62) u106 106) u126 126),Z1141,Z1141⟩,⟨(R Z1971 u104 104),(R (R Z7446 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u88 Z2879 88)⟩,⟨⟨Z334,(R (R Z4836 u62 62) u126 126),Z334,Z334⟩,⟨Z1358,(R (R Z6043 u16 16) u80 80),Z1358,Z1358⟩,⟨(R Z2240 u111 111),(R (R Z7747 u64 64) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3382⟩,⟨⟨(R Z561 u76 76),(R Z5043 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),Z6811,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2490 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4182 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z5347,Z988,Z988⟩,⟨Z1837,Z7259,Z1837,Z1837⟩,Z2734⟩,⟨⟨Z194,(R (R (R Z4667 u62 62) u106 106) u126 126),Z194,Z194⟩,⟨Z1200,(R (R Z5641 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2042,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2042,Z2042⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4904 u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),(R (R (R Z6319 u16 16) u80 80) u104 104),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2260,(R (R Z7802 u64 64) u104 104),Z2260,Z2260⟩,Z3454⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5100 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6856 u104 104),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2519 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,(R (R (R Z5401 u62 62) u106 106) u126 126),Z1025,Z1025⟩,⟨(R Z1867 u104 104),(R (R Z7302 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2786 u126 126)⟩,⟨⟨Z275,(R Z4741 u76 76),Z275,Z275⟩,⟨(R u88 Z1243 88),Z5719,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z455,(R Z4948 u76 76),Z455,Z455⟩,⟨(R u60 (R u28 Z1426 28) 60),Z6426,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R u109 Z2314 109),Z3501⟩,⟨⟨(R Z720 u80 80),(R Z5158 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6933 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2554 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R Z5474 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1931,(R (R Z7405 u16 16) u80 80),Z1931,Z1931⟩,Z2841⟩,⟨⟨Z294,Z4778,Z294,Z294⟩,⟨(R u93 Z1293 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2210,(R Z7609 u104 104),Z2210,Z2210⟩,Z3319⟩,⟨⟨Z518,(R (R (R Z5000 u62 62) u76 76) u126 126),Z518,Z518⟩,⟨(R u93 Z1485 93),(R Z6771 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2364 109),Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5210,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1763 u106 106),(R (R Z7015 u64 64) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2604 113),(R (R Z4042 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R Z5305 u62 62) u126 126),Z941,Z941⟩,⟨Z1825,(R (R Z7173 u16 16) u80 80),Z1825,Z1825⟩,Z2673⟩,⟨⟨Z166,(R (R Z4584 u62 62) u126 126),Z166,Z166⟩,⟨(R Z1169 u24 24),Z5587,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1975,(R (R Z7451 u16 16) u80 80),Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨(R u103 Z341 103),(R Z4852 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 Z1365 28),(R (R Z6174 u16 16) u80 80),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u60 Z2245 60),(R Z7758 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3394⟩,⟨⟨Z567,Z5057,Z567,Z567⟩,⟨(R u93 Z1532 93),(R Z6840 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2507 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z5358,Z993,Z993⟩,⟨Z1846,(R (R Z7271 u64 64) u104 104),Z1846,Z1846⟩,Z2763⟩,⟨⟨(R u65 Z226 65),(R (R Z4687 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1231 88),Z5654,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2046,(R (R Z7470 u16 16) u80 80),Z2046,Z2046⟩,(R u127 Z3038 127)⟩,⟨⟨Z380,(R Z4917 u76 76),Z380,Z380⟩,⟨Z1412,(R (R Z6327 u16 16) u80 80),Z1412,Z1412⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7811 u64 64) u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5117,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),(R Z6861 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49),Z3760⟩⟩,⟨⟨⟨Z87,(R (R Z4306 u62 62) u126 126),Z87,Z87⟩,⟨(R u88 Z1034 88),(R (R Z5413 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1871,(R Z7354 u104 104),Z1871,Z1871⟩,(R u127 Z2815 127)⟩,⟨⟨Z282,(R Z4746 u76 76),Z282,Z282⟩,⟨(R u88 Z1247 88),(R Z5734 u106 106),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2152,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2152,Z2152⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z472,(R (R (R Z4964 u62 62) u76 76) u126 126),Z472,Z472⟩,⟨(R u28 Z1430 28),(R Z6670 u64 64),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u109 Z2324 109),Z3528⟩,⟨⟨(R Z745 u16 16),(R Z5174 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,(R (R Z6939 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2558 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4414 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R (R Z5501 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1943,(R (R Z7409 u16 16) u80 80),Z1943,Z1943⟩,(R Z2861 u64 64)⟩,⟨⟨Z298,Z4789,Z298,Z298⟩,⟨(R u28 Z1321 28),(R (R (R Z5841 u62 62) u106 106) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2214,(R Z7622 u64 64),Z2214,Z2214⟩,Z3335⟩,⟨⟨Z529,(R (R (R Z5010 u62 62) u76 76) u126 126),Z529,Z529⟩,⟨(R u93 Z1490 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3632⟩,⟨⟨Z904,Z5223,Z904,Z904⟩,⟨(R Z1788 u39 39),(R Z7030 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2614 113),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,Z5321,Z962,Z962⟩,⟨Z1829,(R (R Z7195 u16 16) u80 80),Z1829,Z1829⟩,(R Z2678 u124 124)⟩,⟨⟨Z183,Z4607,Z183,Z183⟩,⟨(R Z1173 u24 24),Z5603,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2019 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z345 103),(R Z4861 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,(R (R Z6235 u16 16) u80 80),Z1374,Z1374⟩,⟨Z2249,(R Z7773 u104 104),Z2249,Z2249⟩,Z3412⟩,⟨⟨(R u28 Z575 28),(R Z5066 u106 106),(R u28 Z575 28),(R u28 Z575 28)⟩,⟨(R u29 Z1555 29),Z6845,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1003 28),Z5368,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1853,Z7284,Z1853,Z1853⟩,Z2773⟩,⟨⟨Z247,(R (R Z4704 u62 62) u126 126),Z247,Z247⟩,⟨(R u88 Z1235 88),Z5676,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2050,(R (R Z7474 u16 16) u80 80),Z2050,Z2050⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4935 u62 62) u76 76) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z6338 u16 16) u80 80),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u45 Z2297 45),(R Z7831 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3467⟩,⟨⟨(R Z693 u16 16),(R Z5131 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6868 u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2530 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z7376 u64 64) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z2822 127)⟩,⟨⟨Z286,Z4755,Z286,Z286⟩,⟨(R u88 Z1251 88),(R (R Z5745 u62 62) u126 126),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2159,(R Z7500 u64 64),Z2159,Z2159⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z491,(R Z4979 u76 76),Z491,Z491⟩,⟨(R u28 Z1434 28),(R (R Z6733 u16 16) u80 80),(R u28 Z1434 28),(R u28 Z1434 28)⟩,(R u45 Z2330 45),Z3540⟩,⟨⟨(R Z771 u80 80),(R (R Z5188 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,(R (R Z6943 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2579 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4462 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z5523,Z1127,Z1127⟩,⟨Z1948,(R (R Z7416 u16 16) u80 80),Z1948,Z1948⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z314,Z4801,Z314,Z314⟩,⟨Z1342,(R (R Z5858 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2224,Z7735,Z2224,Z2224⟩,Z3352⟩,⟨⟨Z550,(R (R (R Z5019 u62 62) u76 76) u126 126),Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6788 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2459 u16 16) u64 64),Z3641⟩,⟨⟨Z908,(R (R Z5245 u62 62) u126 126),Z908,Z908⟩,⟨(R u103 Z1797 103),(R (R Z7072 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2628,(R Z4088 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4164 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,Z5336,Z983,Z983⟩,⟨Z1833,(R (R Z7200 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2708 113)⟩,⟨⟨Z190,(R (R Z4616 u62 62) u126 126),Z190,Z190⟩,⟨(R u88 Z1181 88),(R (R Z5615 u62 62) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z354,(R (R (R Z4887 u62 62) u106 106) u126 126),Z354,Z354⟩,⟨Z1403,(R (R Z6311 u16 16) u80 80),Z1403,Z1403⟩,⟨Z2255,Z7782,Z2255,Z2255⟩,Z3427⟩,⟨⟨(R u28 Z585 28),(R (R Z5086 u62 62) u126 126),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R u29 Z1567 29),Z6850,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4246 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1016 88),(R (R Z5380 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1860,(R (R Z7298 u16 16) u80 80),Z1860,Z1860⟩,(R Z2782 u126 126)⟩,⟨⟨Z263,(R Z4733 u76 76),Z263,Z263⟩,⟨(R u88 Z1239 88),(R (R Z5703 u62 62) u126 126),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u65 Z440 65),(R Z4941 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1421 28),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 Z2303 45),(R Z7852 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3495⟩,⟨⟨Z714,(R (R Z5146 u62 62) u126 126),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6902 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2550 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4363 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,(R (R Z7398 u16 16) u80 80),Z1925,Z1925⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z290,Z4769,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z7560 u64 64),Z2198,Z2198⟩,Z3310⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4989 u62 62) u76 76) u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1474 29),Z6758,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2336 45),Z3595⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5197,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u106 106),(R Z6970 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2590 49),Z3980⟩⟩,⟨⟨⟨Z146,Z4518,Z146,Z146⟩,⟨(R u88 Z1135 88),(R (R Z5540 u62 62) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1957,(R (R Z7421 u16 16) u80 80),Z1957,Z1957⟩,Z2871⟩,⟨⟨Z329,(R (R Z4824 u62 62) u126 126),Z329,Z329⟩,⟨(R Z1354 u92 92),Z5978,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2235,(R Z7742 u104 104),Z2235,Z2235⟩,Z3361⟩,⟨⟨Z556,(R (R (R Z5027 u62 62) u76 76) u126 126),Z556,Z556⟩,⟨(R u29 Z1503 29),Z6799,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2482 u104 104) u111 111),Z3649⟩,⟨⟨Z926,Z5259,Z926,Z926⟩,⟨Z1815,(R (R Z7076 u16 16) u80 80),Z1815,Z1815⟩,Z2647,(R (R (R Z4113 u62 62) u76 76) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24559 ok24559)
