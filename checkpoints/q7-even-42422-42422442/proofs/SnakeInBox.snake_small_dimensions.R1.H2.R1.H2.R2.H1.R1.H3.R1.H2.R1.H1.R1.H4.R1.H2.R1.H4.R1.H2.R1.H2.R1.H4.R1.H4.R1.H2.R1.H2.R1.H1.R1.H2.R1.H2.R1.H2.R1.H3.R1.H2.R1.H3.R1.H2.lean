import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s27760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 900818891990171700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744817) (lf 7674521152677973508110) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 9003074058645175894072) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205138888510980100) (lf 783715955963707422) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154485291) (lf 7379562415175108132908) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 7674674279463350894614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443662547) (lf 1153055660864077932) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206245908614) (lf 783712106733486096) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12148170899) (lf 10403102742) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 135253218738246) (lf 5839167571) (lf 5839167571)) (lf 3252619)) (node (node (lf 100615582834835) (lf 711652309242986520) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1071953477465128968) (lf 101717107974297) (lf 101717107974297)) (node (lf 48933972287513) (lf 1062957276011003972) (lf 48933972287513) (lf 48933972287513)) (lf 3391803))) (node (node (node (lf 1089541) (lf 810737552788455440) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 116558702215246) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1044931880103510030) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1153035866970128452) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490135177) (lf 900814488306475052) (lf 13490135177) (lf 13490135177)) (node (lf 11068532857727317475340) (lf 7379517380278345973806) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668971721) (lf 135250937036836) (lf 128107668971721) (lf 128107668971721)) (lf 134706416615636)) (node (node (lf 936828446616682632) (lf 6420241635954756255760) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 107763951951940) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 130857453863016) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3244303)) (node (node (lf 7896026205551489900690) (lf 7822203197156533583896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 9002893888271801679880) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1071971072335528016) (lf 778323) (lf 778323)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 7379508364282998194206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 11812372500) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535279146) (lf 8560262136579375169606) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11610988683) (lf 864791188308672547) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 864790089736650804) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906463941) (lf 13960085584) (lf 15906463941) (lf 15906463941)) (lf 1112522164304265398)) (node (node (lf 86321931657363) (lf 810727102998806544) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 8707502788712033533960) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 972874287541846052) (lf 1761367) (lf 1761367)) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 900803493592891416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499757) (lf 1153035862943596552) (lf 499757) (lf 499757)) (node (lf 2097360) (lf 140753864360052) (lf 2097360) (lf 2097360)) (lf 3408215))) (node (node (node (lf 10134560903) (lf 109961632350243) (lf 10134560903) (lf 10134560903)) (node (lf 12416589989) (lf 963857187447881758) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 11812388886) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960495) (lf 9076843033735778336848) (lf 7449960495) (lf 7449960495))) (node (node (lf 43432789811215) (lf 117658683621454) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 963870381587415094) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 135252279214136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 208914994790492)) (node (node (lf 7822122132367603810436) (lf 7896161305839299887120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 134149546344456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 8707800042780114944038) (lf 135804116164807) (lf 135804116164807)) (lf 3375405)) (node (node (lf 972878684850667656) (lf 810742501396086828) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 81373255860236) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 8560226100085774745656) (lf 1990851) (lf 1990851)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 87421510402190) (lf 864791194482769974) (lf 87421510402190) (lf 87421510402190)) (node (lf 141300197695665) (lf 108861181181966) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 8560181070686570725444) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 864780749256523806) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 900814488709169196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 7674737329858134196246) (lf 110514274869385) (lf 110514274869385)) (lf 1108019665060905138)) (node (node (lf 44531361898509) (lf 85771571281936) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 13154607172) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 129756331606096) (lf 16309215443) (lf 16309215443)) (lf 3416479)) (node (node (lf 118208171548823) (lf 6641602569237720039448) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 7231952413996934955016) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764505) (lf 140750643134532) (lf 119311441764505) (lf 119311441764505)) (lf 3408193))) (node (node (node (lf 4630585349) (lf 864770297789153296) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 6641602572536254922782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910847266882) (lf 7674728318260832927758) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040911015) (lf 9002983993249698086980) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 954857684640227372) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 864786791201767470) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 107763280150566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 134705476960436)) (node (node (lf 936845489248239752) (lf 7379472327789397770256) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447573) (lf 1044943975603830854) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 130857722298476) (lf 119311307530389) (lf 119311307530389)) (lf 3457297)) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 7969885227341442498568) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1044953872617767000) (lf 1728715) (lf 1728715)) (lf 3424585))) (node (node (node (lf 7231862348606289805445) (lf 900827138058944536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419399) (lf 7084369466302363254814) (lf 11745419399) (lf 11745419399)) (node (lf 127008023044231) (lf 114359142055956) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 9003056051943247773766) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293082253) (lf 900825489529700416) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567594819598) (lf 7822320306140008218676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027366541) (lf 15973351534) (lf 14027366541) (lf 14027366541)) (lf 7986815065)) (node (node (lf 117110136283283) (lf 7379517363785671557136) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508519) (lf 7674521149379438624776) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 8707836070477622345764) (lf 65426780905495) (lf 65426780905495)) (lf 3195173)) (node (node (lf 101715094462613) (lf 963853888912998424) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 9002983960264349253640) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 8560172056890246201400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539287))) (node (node (node (lf 11208351879) (lf 10469621795) (lf 11208351879) (lf 11208351879)) (node (lf 15637717129) (lf 7379481350381815316524) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 118757322850326) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 1153055658985029712) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 5829855753602429288464) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106114751783085) (lf 7896107289032050409536) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929432590) (lf 118760409858116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1711431637323710524)) (node (node (lf 7822230220957885309060) (lf 819740904289386520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 1153011673687425032) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068102) (lf 8707908129171172032550) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359023)) (node (node (lf 1302683) (lf 94568469610540) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 114358605185036) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 9076734934150581715000) (lf 7315726437) (lf 7315726437)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 963870386285101110) (lf 303139) (lf 303139)) (node (lf 1153027620231151792) (lf 130851414065166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 9076689904751377694788) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 954849988058832926) (lf 13490004103) (lf 13490004103)) (node (lf 11745452171) (lf 963864884029276204) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 11812503588) (lf 128107668906183) (lf 128107668906183)) (lf 958565)) (node (node (lf 1225023080250851336) (lf 6420178585559972954128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64324987412517) (lf 15570526312) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 17181573200) (lf 1744981) (lf 1744981)) (lf 3547567)) (node (node (lf 100615985488019) (lf 774702704026288152) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 8560117987306438590472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564368537) (lf 1062958375522631750) (lf 14564368537) (lf 14564368537)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 954852740864573456) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 7822194193255813709854) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565910645915652) (lf 8560262105793049591822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 1153055658179723332) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 95668451000366) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 7822320302841473335342) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 127554489745446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7986798679)) (node (node (lf 14161191059) (lf 6641611572038928285712) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1044953871208480856) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 134156391448686) (lf 119311307415701) (lf 119311307415701)) (lf 3162391)) (node (node (lf 31337759301641) (lf 7084369463003828371480) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 9076689871766028861448) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 1108004267401068632) (lf 761941) (lf 761941)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 89620802142238) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 7379562407478526738462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 134150351650836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742765) (lf 1153055658313941062) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537246853) (lf 105558351306816) (lf 10537246853) (lf 10537246853)) (node (lf 131404458762415) (lf 7896161325630509187124) (lf 131404458762415) (lf 131404458762415)) (node (lf 114362766885004) (lf 107764488110136) (lf 114362766885004) (lf 114362766885004)) (lf 7852597305)) (node (node (lf 99516071190661) (lf 864770298527350800) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 101164197019656) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511405016791359471638) (lf 891809494383247398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326245)) (node (node (lf 119309428007063) (lf 810734804814692382) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 8781695088973470040072) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 7674737348549831868472) (lf 1876163) (lf 1876163)) (lf 3473755))) (node (node (node (lf 13356032135) (lf 116559172567124) (lf 13356032135) (lf 13356032135)) (node (lf 15637880969) (lf 7084360466799689891884) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745221) (lf 135249997512726) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944145) (lf 9076843038133824847960) (lf 7449944145) (lf 7449944145))) (node (node (lf 96216999387271) (lf 6715299469142098378768) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953460909) (lf 954873077803106376) (lf 12953460909) (lf 12953460909)) (node (lf 5436465169) (lf 134153572876356) (lf 5436465169) (lf 5436465169)) (lf 17181884654)) (node (node (lf 47830836387863) (lf 954848893110747160) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 8707610875103090622472) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 972878686393663544) (lf 1777753) (lf 1777753)) (lf 3522863)) (node (node (lf 86321998758028) (lf 819750800162471982) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564831) (lf 792723703766220812) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 9002983986652628320312) (lf 7315693605) (lf 7315693605)) (lf 3277175)))) (node (node (node (node (lf 1335435) (lf 85771571191824) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 963875883843240000) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 882802293517877262) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 8707800059272789360708) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268778629) (lf 819749701120606252) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964965) (lf 810743595673223214) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 118758262374436) (lf 128107132035269) (lf 128107132035269)) (lf 7852433461)) (node (node (lf 114908697059465) (lf 7379409277394614468624) (lf 114908697059465) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 16509747227) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 134154915053656) (lf 64327135043605) (lf 64327135043605)) (lf 3293449)) (node (node (lf 118208171532423) (lf 6715398552731947221016) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 7969876220142187741192) (lf 516147) (lf 516147)) (node (lf 778333) (lf 140750777352262) (lf 778333) (lf 778333)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 85772108062744) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 7379481342685233922078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 8781695092272004923406) (lf 15369674949) (lf 15369674949)) (node (lf 15638257865) (lf 8781587036667273412678) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 900818892459933748) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 7896161322331974303790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 17181229094) (lf 1663115) (lf 1663115)) (lf 16577880247)) (node (node (lf 1220629) (lf 7822203192758487072784) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8707493781512778776584) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972894631594852500) (lf 17181868148) (lf 972894631594852500) (lf 972894631594852500)) (lf 3490073)) (node (node (lf 48929945329673) (lf 7379562404179991855128) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 8707800026287440527368) (lf 4362575917) (lf 4362575917)) (node (lf 17248755921) (lf 1071986465498316908) (lf 17248755921) (lf 17248755921)) (lf 3391829))) (node (node (node (lf 2617434119) (lf 98966986522676) (lf 2617434119) (lf 2617434119)) (node (lf 15637815463) (lf 900806792127774750) (lf 15637815463) (lf 15637815463)) (node (lf 48933166964805) (lf 972874286468104212) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 9002983999846767853648) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 109956397858883) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 7896071254737473241142) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 127555697705016) (lf 61028331806791) (lf 61028331806791)) (lf 1693418338862825528)) (node (node (lf 117108525670533) (lf 7822320286348798918672) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 118756383326216) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 7674674288259443916838) (lf 119311441748119) (lf 119311441748119)) (lf 3260711)) (node (node (lf 119309428007049) (lf 86871888216094) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 8781713103371979554824) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 9002902921859335503928) (lf 1892547) (lf 1892547)) (lf 3195235))) (node (node (node (lf 13745036271621) (lf 117658684194902) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936279761125512) (lf 7896017206044386557996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48933703852041) (lf 972874286602321942) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522337872) (lf 9003074085033454960744) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 6420178585566483398790) (lf 7822104113566684741648) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 972862740790706184) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 118760544075846) (lf 14027399313) (lf 14027399313)) (lf 2105537)) (node (node (lf 47832446984199) (lf 6641539518842936737816) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825639449) (lf 936845488643768328) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 891820490170613828) (lf 5973401673) (lf 5973401673)) (lf 3408183)) (node (node (lf 1302559) (lf 954858788983832622) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 972874285931233292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 8781695115361749106744) (lf 15906709733) (lf 15906709733)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 86441664369572064459407374) (lf 98966516121652) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557171377) (lf 11812323342) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 9076897063737167347768) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143286557491204) (lf 810737553727979550) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3020251147) (lf 864785691690139692) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 7969822184643240591382) (lf 114912455614661) (lf 114912455614661)) (lf 16443662515)) (node (node (lf 783713206178758790) (lf 810733704497758224) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308936883) (lf 11141341222) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 17181491270) (lf 14430150867) (lf 14430150867)) (lf 3293443)) (node (node (lf 118207768879251) (lf 7822131139562495524888) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 1098975075229401096) (lf 12953526455) (lf 12953526455)) (node (lf 5973385241) (lf 1071964475265761348) (lf 5973385241) (lf 5973385241)) (lf 3473723))) (node (node (node (lf 872488965) (lf 810727102260609040) (lf 872488965) (lf 872488965)) (node (lf 10773348927599370608674) (lf 117658213859406) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 1098975075632054286) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8560262135479863541828) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 94568939372588) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856059404) (lf 819750794927980590) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013001) (lf 17181212708) (lf 119311039013001) (lf 119311039013001)) (lf 134706416615604)) (node (node (lf 7674638247921714299016) (lf 6641602564839673528336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025331) (lf 1098979474550980664) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 134155988795496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 7895990173451506008088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 9076680864566774104072) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1098992670099800144) (lf 778315) (lf 778315)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 810731500307120152) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 810734799580200990) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 101165002326036) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 9002983994349209714758) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 864791188510081078) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 7822284277342989189172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624713357) (lf 14496956504) (lf 13624713357) (lf 13624713357)) (lf 7986913385)) (node (node (lf 117108257235091) (lf 7822230214356251344912) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 1152999579059339272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 1098975077108449316) (lf 65426915254343) (lf 65426915254343)) (lf 3490079)) (node (node (lf 10330573028832560988168) (lf 7822320290746845429784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 8560262102494514708488) (lf 12953559221) (lf 12953559221)) (node (lf 17181638864) (lf 7305793459875714990136) (lf 17181638864) (lf 17181638864)) (lf 3424599))) (node (node (node (lf 11208302727) (lf 109962102800456) (lf 11208302727) (lf 11208302727)) (node (lf 11879620745) (lf 7896161313535881281566) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 101165136543766) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 9003074071839315427408) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863553039) (lf 117653516173379) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 7896161326730020814902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 17181376568) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 208914994790460)) (node (node (lf 7822230220957885309074) (lf 711654513232298008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 135249057988616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 9002947947960004640806) (lf 118211661586583) (lf 118211661586583)) (lf 3391789)) (node (node (lf 972878684850651272) (lf 819749700650844204) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 101164465455116) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 8707800052675719594040) (lf 1990819) (lf 1990819)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 104464276209814) (lf 900819991501799478) (lf 104464276209814) (lf 104464276209814)) (node (lf 869299194305118384) (lf 114358739402766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 8707755023276515573828) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731907719) (lf 864777994370547742) (lf 9731907719) (lf 9731907719)) (node (lf 11745468587) (lf 7822320301741961707564) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 9076734915458884042774) (lf 119311039013063) (lf 119311039013063)) (lf 2007157)) (node (node (lf 44531361898505) (lf 954848892573876240) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 13288824902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 130855843250256) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 100615582834823) (lf 6715389545532692463640) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 7305739390291907379208) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384969) (lf 936857585956028486) (lf 14564384969) (lf 14564384969)) (lf 3440961))) (node (node (node (lf 1409392645) (lf 900799095143686160) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 6715389548831227346974) (lf 12148121765) (lf 12148121765)) (node (lf 11953868501719538221060) (lf 8707800029585975410702) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 1153040265016705092) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 963864889196724268) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 7822284274044454305838) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 108862791794726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023543)) (node (node (lf 1543675923) (lf 774698305979777040) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 1098987168514752539) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319301) (lf 134156257230956) (lf 134704470319301) (lf 134704470319301)) (lf 3490065)) (node (node (lf 13745439023113) (lf 810731501045317656) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 8560181037701221892104) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1062968271127281752) (lf 1728667) (lf 1728667)) (lf 3457353))) (node (node (node (lf 1105927) (lf 83568118751256) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 7379517371482252951582) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 118757188632596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1071986469458493610) (lf 9076843028238220197958) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10537279629) (lf 900825483422752832) (lf 10537279629) (lf 10537279629)) (node (lf 97318524510351) (lf 7896107282434980642868) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906513037) (lf 16376004724) (lf 15906513037) (lf 15906513037)) (lf 7986815033)) (node (node (lf 86321931657349) (lf 7822239221555506102288) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 1153003977105915912) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1153040262869221412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227941)) (node (node (lf 119307280507029) (lf 7896161310237346398232) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 9076770936559321677832) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 8707746009480191049784) (lf 1892581) (lf 1892581)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 10940022862) (lf 13355835527) (lf 13355835527)) (node (lf 12416589961) (lf 783720898397323308) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852101) (lf 127553416003606) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407344877742) (lf 8707908156658962727000) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365067) (lf 6346364587667236257808) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526737) (lf 954868679756595264) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 127556503011396) (lf 1712209) (lf 1712209)) (lf 17249001711)) (node (node (lf 1237015) (lf 864776900563173400) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 792724803009429512) (lf 31339772813337) (lf 31339772813337)) (node (lf 972895731106496662) (lf 882806693846089784) (lf 972895731106496662) (lf 972895731106496662)) (lf 3408175)) (node (node (lf 1269907) (lf 954857689472204844) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 118756651761676) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1153035866164822072) (lf 7047258181) (lf 7047258181)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 10940022851) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 900825489059938368) (lf 319523) (lf 319523)) (node (lf 1153027620231119024) (lf 134149948997646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927751) (lf 1153030369411907652) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 963857187447791646) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 7896161321232462676012) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 101166076067876) (lf 119310502125705) (lf 119310502125705)) (lf 958549)) (node (node (lf 1225023080250834952) (lf 6641539514444890226704) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339638464533) (lf 15838961772) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 127557845188696) (lf 64327403610181) (lf 64327403610181)) (lf 3383707)) (node (node (lf 118208171532435) (lf 7822194189957278826520) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 1153022668803866632) (lf 516157) (lf 516157)) (node (lf 119311307448473) (lf 1071965574777389126) (lf 119311307448473) (lf 119311307448473)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 954842291477438480) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 7895981169550786134046) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295834821) (lf 8781623034677966864398) (lf 14295834821) (lf 14295834821)) (node (lf 860263) (lf 7969930297422576746566) (lf 860263) (lf 860263))) (node (node (lf 9887652990688889487364) (lf 963865988708352046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 7896107279136445759534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 129753513033766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7986667575)) (node (node (lf 12013723795) (lf 6715398548333900709904) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 1098997066737025112) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771093) (lf 135255903092846) (lf 134704738771093) (lf 134704738771093)) (lf 3277079)) (node (node (lf 48929945346057) (lf 7379517368183718068248) (lf 48929945346057) (lf 48929945346057)) (node (lf 855787295240175770) (lf 1153030365385375752) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054863) (lf 1062977067220303976) (lf 6376054863) (lf 6376054863)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 86871888125982) (lf 4764803079) (lf 4764803079)) (node (lf 11879637157) (lf 864777995108745246) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575395639430) (lf 135249863294996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893029) (lf 8560262142076933308496) (lf 893029) (lf 893029))) (node (node (lf 11610988677) (lf 954868679756505152) (lf 11610988677) (lf 11610988677)) (node (lf 131403519221903) (lf 7379562420672666271798) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756332376204) (lf 108863999754296) (lf 129756332376204) (lf 129756332376204)) (lf 7852466233)) (node (node (lf 117108257235077) (lf 7822284257551779889168) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 107761266884616) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215052822) (lf 936845490657034278) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162407)) (node (node (lf 101715094446217) (lf 819742004069449758) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592311) (lf 9003056017858387312648) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 7969885253729721565240) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 116558702215235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828759099600830600) (lf 7379508371979579588652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 17181098006) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726417) (lf 9003074076237361938520) (lf 7315726417) (lf 7315726417))) (node (node (lf 96217938927759) (lf 7084234350616960499728) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 963880277192065096) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 135253084520516) (lf 5436416017) (lf 5436416017)) (lf 17181884606)) (node (node (lf 47832447000599) (lf 963856092365504536) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 1153012773199069192) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 1062950678941237304) (lf 48934106603593) (lf 48934106603593)) (lf 3391797)) (node (node (lf 103364630364308) (lf 864786796436258862) (lf 103364630364308) (lf 103364630364308)) (node (lf 1581121) (lf 828759097855115276) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9076770962947600744504) (lf 7852564549) (lf 7852564549)) (lf 3375481)))) (node (node (node (node (lf 1597579) (lf 734173610343907344) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 109961632399432) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 891809492772634638) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8781587035567761784900) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 864785697394393132) (lf 13490004101) (lf 13490004101)) (node (lf 59927477723173) (lf 7822230230848925761582) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 127554355527716) (lf 128107668906181) (lf 128107668906181)) (lf 7852433461)) (node (node (lf 114910844559503) (lf 711647911196475408) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337380) (lf 16510050422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 135254426697816) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326217)) (node (node (lf 118209782210711) (lf 7084333434206809341976) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 8560172030501967134728) (lf 516139) (lf 516139)) (node (lf 761939) (lf 972891880533196880) (lf 761939) (lf 761939)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 711652308504789016) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 7822203200455068467230) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 1153051256509267982) (lf 14295801989) (lf 14295801989)) (node (lf 15638241481) (lf 9002947965552190685254) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940491) (lf 900818886352986164) (lf 9731940491) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 7084369478396991160372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415749) (lf 12349472824) (lf 14027415749) (lf 14027415749)) (lf 16577781975)) (node (node (lf 46732801122323) (lf 7895990169053459496976) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 78074452492296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 17181884534) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3359007)) (node (node (lf 48932092846101) (lf 864774696573861912) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 8781587002582412951560) (lf 532541) (lf 532541)) (node (lf 17181638864) (lf 1099008063262589036) (lf 17181638864) (lf 17181638864)) (lf 3424597))) (node (node (node (lf 4764917767) (lf 100066498150454) (lf 4764917767) (lf 4764917767)) (node (lf 12416508041) (lf 7822320294045380313118) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 9002839851673342902292) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 1153040265822011472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 43431850270731) (lf 109964249645128) (lf 43431850270731) (lf 43431850270731)) (node (lf 7010555477762724118670) (lf 900819986267308086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 129754720993336) (lf 44535523106831) (lf 44535523106831)) (lf 1693418338862694456)) (node (node (lf 117110136348821) (lf 7896107262643771342864) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 127552476479496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 7674728331454972461094) (lf 135804250415303) (lf 135804250415303)) (lf 3309863)) (node (node (lf 828746454143238280) (lf 954849992890810398) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 1153051256106614792) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 9076689898154307928120) (lf 1892515) (lf 1892515)) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 117658213859395) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432230536) (lf 7084369473998944649260) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 1098975076168925206) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317388120144) (lf 1153051262549065832) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 711647915559436422) (lf 7895891089861657165840) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 1044920334828765192) (lf 3691421747) (lf 3691421747)) (node (lf 1712273) (lf 127556637229126) (lf 1712273) (lf 1712273)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 6715326495137909162008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 972874285662797832) (lf 4362543129) (lf 4362543129)) (node (lf 48934106505241) (lf 936856486444400708) (lf 48934106505241) (lf 48934106505241)) (lf 3424567)) (node (node (lf 10551816850382935736334) (lf 963865988238589998) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926223028284) (lf 1098975075497836556) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 9003056044246666379320) (lf 16443580645) (lf 16443580645)) (lf 3473785))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 954862087518715956) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728441) (lf 101164599672846) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 7674737355146901635140) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277830) (lf 810734798842003486) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7181017131) (lf 7822284272944942678060) (lf 7181017131) (lf 7181017131)) (node (lf 119310502125765) (lf 9076626829067826954262) (lf 119310502125765) (lf 119310502125765)) (lf 16577880275)) (node (node (lf 1187857) (lf 864776900026302480) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1441947) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 118761215164496) (lf 16309199059) (lf 16309199059)) (lf 3318163)) (node (node (lf 87421443301511) (lf 7895918115857467949080) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 1107982274484158472) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 1098986073030033476) (lf 5973286937) (lf 5973286937)) (lf 3350935))) (node (node (node (lf 1409359877) (lf 819744752043212816) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 963886878959517780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 140749300678670) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 8707836088069808390212) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 94563235029036) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856010252) (lf 7896026214343152943150) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 11812519974) (lf 128107132035209) (lf 128107132035209)) (lf 134706416484532)) (node (node (lf 936845489248256140) (lf 6715389541134645952528) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 99517816152213) (lf 1098986071620747332) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 135255500439656) (lf 119311307530437) (lf 119311307530437)) (lf 3408145)) (node (node (lf 7896026205551489900678) (lf 6715425574329711493144) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 1153029265873731592) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1107999869354557520) (lf 680011) (lf 680011)) (lf 3375433))) (node (node (node (lf 13221666949) (lf 864774695835664408) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 7822230222052832739358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 107762072190996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 8707908146763358076998) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 900819991971561526) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328842320922066958) (lf 7896071253637961613364) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906463885) (lf 15570698344) (lf 15906463885) (lf 15906463885)) (lf 7986913369)) (node (node (lf 99516339626131) (lf 7896017190651223769104) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 81372987424776) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8707745998485074772004) (lf 48934106488855) (lf 48934106488855)) (lf 3522847)) (node (node (lf 10330573028832560971784) (lf 7896107267041817853976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 8707836055084459556872) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 7674728341350577111096) (lf 843877) (lf 843877)) (lf 3473751))) (node (node (node (lf 13355786375) (lf 109961632350275) (lf 13355786375) (lf 13355786375)) (node (lf 15637815461) (lf 6641611587432091074604) (lf 15637815461) (lf 15637815461)) (node (lf 57730333745223) (lf 108861718052886) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 9076870055333542608976) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603750411) (lf 963886874261880899) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 900825483825446976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 108864805060676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 208914994659388)) (node (node (lf 7822230218758660702340) (lf 774704908015599640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 17180983304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 9076734924254977064998) (lf 135804116164759) (lf 135804116164759)) (lf 3457325)) (node (node (lf 253979) (lf 864785696924631084) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 107761535320076) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 8781587028970692018232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 104464276209806) (lf 100066027749430) (lf 104464276209806) (lf 104464276209806)) (node (lf 9445602264933595545776) (lf 118756785979406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449944167) (lf 8781541999571487998020) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499207) (lf 900806791725080606) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 7896107278036934131756) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1153040261929697302) (lf 128107132035271) (lf 128107132035271)) (lf 958579)) (node (node (lf 44531361882121) (lf 963856091828633616) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 13959913552) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 134154378182736) (lf 16309182611) (lf 16309182611)) (lf 3482023)) (node (node (lf 118207768879239) (lf 7084324427007554584600) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 7674674271766769500168) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 972886382975057990) (lf 14564384921) (lf 14564384921)) (lf 3473729))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 7084324430306089467934) (lf 11611185285) (lf 11611185285)) (node (lf 11953940559313576148996) (lf 8781587005880947834894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 8707908145663846449220) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 819750800632234030) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 7896071250339426730030) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 114360350015526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986896983)) (node (node (lf 10134659219) (lf 7822194185559232315408) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 1098987171132375110) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 135255768875116) (lf 117112149942421) (lf 117112149942421)) (lf 3522833)) (node (node (lf 31337759301653) (lf 7822230218754297856024) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 8781541966586139164680) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1071975470382039128) (lf 1663131) (lf 1663131)) (lf 3539273))) (node (node (node (lf 1006706695) (lf 954846689523949592) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 7822239229252087496734) (lf 12282290311) (lf 12282290311)) (node (lf 963880284776317062) (lf 127553281785876) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 1153049061244076102) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 900827140743299136) (lf 11611021453) (lf 11611021453)) (node (lf 97318524477583) (lf 954862082686828596) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906414733) (lf 16510222454) (lf 15906414733) (lf 15906414733)) (lf 7986683961)) (node (node (lf 99516339658901) (lf 7896026197850478526480) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 91268592222216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 8707908128071660404772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3260709)) (node (node (lf 101715094462601) (lf 774706007795662878) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 1153040260990173192) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9002893914660080746552) (lf 1925349) (lf 1925349)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 10469621827) (lf 11208417415) (lf 11208417415)) (node (lf 15637881009) (lf 7822203208151649861676) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874309) (lf 129752439291926) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976937) (lf 8781695132953935151192) (lf 7449976937) (lf 7449976937))) (node (node (lf 96216999387275) (lf 6420151563962208682000) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460911) (lf 963875879145553984) (lf 12953460911) (lf 12953460911)) (node (lf 5436465225) (lf 129755526299716) (lf 5436465225) (lf 5436465225)) (lf 17249001663)) (node (node (lf 17044108140551) (lf 900805697582202904) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655861) (lf 7674593206973476683784) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 891813893100847160) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457327)) (node (node (lf 1269899) (lf 963864888726962220) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 127552744914956) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 8560262128882793775160) (lf 7047258149) (lf 7047258149)) (lf 3539313)))) (node (node (node (node (lf 1597575) (lf 734170311808974864) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 105563585888320) (lf 1351843) (lf 1351843)) (node (lf 1153027620096901296) (lf 135249460641806) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927719) (lf 7969930296323065118788) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731907717) (lf 810742501865848876) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 7084360467899201519662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 108862657576996) (lf 128106595147913) (lf 128106595147913)) (lf 958517)) (node (node (lf 97316511015053) (lf 6715326490739862650896) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864357) (lf 15973179502) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 129756868477016) (lf 48933972254741) (lf 48933972254741)) (lf 3178761)) (node (node (lf 118209782145171) (lf 7895981166252251250712) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 7305793433487435923464) (lf 499763) (lf 499763)) (node (lf 14564270233) (lf 1098987172541661254) (lf 14564270233) (lf 14564270233)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 963849490866397200) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 6641611579735509680158) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369576645) (lf 1153040261392826382) (lf 15369576645) (lf 15369576645)) (node (lf 860261) (lf 8560226107782356140102) (lf 860261) (lf 860261))) (node (node (lf 1206988890263601156) (lf 864790095440904244) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707709976289488486564) (lf 954858784151945262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 134151559610406) (lf 1663051) (lf 1663051)) (lf 13798700558169410289718)) (node (node (lf 14161207443) (lf 7084333429808762830864) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 140751985139800) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 17181818990) (lf 134704470204565) (lf 134704470204565)) (lf 3408153)) (node (node (lf 48932092846103) (lf 819738700300075032) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 7969930263337716285448) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1071984266475061352) (lf 6376054815) (lf 6376054815)) (lf 3178833))) (node (node (node (lf 2617368583) (lf 94568940011564) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 7822284265248361283614) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 17181081620) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 8707836094666878156880) (lf 892973) (lf 892973))) (node (node (lf 11611119757) (lf 963875879145463872) (lf 11611119757) (lf 11611119757)) (node (lf 131403384971431) (lf 864791189248278582) (lf 131403384971431) (lf 131403384971431)) (node (lf 129755929673868) (lf 114361557975096) (lf 129755929673868) (lf 129755929673868)) (lf 7047159865)) (node (node (lf 117110136316053) (lf 7896071233846752313360) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 108860778528776) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 972874287676063782) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 119307280490633) (lf 864778000343236638) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592303) (lf 9076842994153359736840) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8560181064089500958776) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 1122313) (lf 116561320050772) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230564) (lf 810742496161595436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729259970569) (lf 891809493309505558) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317522370664) (lf 9076897081329353392216) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 96217938911371) (lf 7379382255796850196496) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953460881) (lf 963886874261880910) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252492816) (lf 17181474884) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17181819070)) (node (node (lf 47832446984211) (lf 6346391613663047041048) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953542169) (lf 882802293115224072) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401685) (lf 1098979475960266808) (lf 5973401685) (lf 5973401685)) (lf 3424565)) (node (node (lf 103364630364300) (lf 900815593455288366) (lf 103364630364300) (lf 103364630364300)) (node (lf 1441187619047702584) (lf 882802293383659532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1153040264211398712) (lf 7852564517) (lf 7852564517)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 774708755769425936) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 954873082634993736) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 936845489046421518) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 9002947964452679057476) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268844169) (lf 864785690951942188) (lf 10268844169) (lf 10268844169)) (node (lf 59926403915789) (lf 7896017207143898185774) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 129753378816036) (lf 119310502109321) (lf 119310502109321)) (lf 134706483601589)) (node (node (lf 114910844559501) (lf 7822131135164449013776) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 2097307) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 17181638744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 7379481339386699038744) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 8707745983091911983112) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1044949474571255888) (lf 761931) (lf 761931)) (lf 3162439))) (node (node (node (lf 13221568645) (lf 774708756306296856) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 7895990176750040891422) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369543813) (lf 1153055654555844622) (lf 15369543813) (lf 15369543813)) (node (lf 128108541542600) (lf 9076734941847163109446) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 954862087988478004) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488437388) (lf 7379517383576880857140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513099) (lf 13154779204) (lf 15906513099) (lf 15906513099)) (lf 16577781943)) (node (node (lf 46732801155093) (lf 7084360451406527102992) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 792711608869699592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 828759099465728036) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3408159)) (node (node (lf 48932092846089) (lf 7822284261949826400280) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 9002947931467330224136) (lf 4094074925) (lf 4094074925)) (node (lf 1769680) (lf 140753327489132) (lf 1769680) (lf 1769680)) (lf 3473749))) (node (node (node (lf 4765048839) (lf 105564056289344) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 7896107270340352737310) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 8707908119275567382548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8707908152260916215888) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204103) (lf 954873077803057219) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715651750) (lf 7822320307239519846454) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 130854232637496) (lf 61028331806735) (lf 61028331806735)) (lf 1693418338057388088)) (node (node (lf 117110136283269) (lf 954842291477528592) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 129751499767816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 7674737338654227218470) (lf 119311441649815) (lf 119311441649815)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 963857192145567774) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 1153052355618258952) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1153030368606601272) (lf 1990891) (lf 1990891)) (lf 3342691))) (node (node (node (lf 9739988966106397196292) (lf 774708756708950046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432214152) (lf 7379517379178834346028) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333745161) (lf 1107982275423682582) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986913395) (lf 9076897090125446414440) (lf 7986913395) (lf 7986913395))) (node (node (lf 783705509597364358) (lf 711654512695427088) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7717969971) (lf 10403037198) (lf 7717969971) (lf 7717969971)) (node (lf 14027399313) (lf 129755660517446) (lf 14027399313) (lf 14027399313)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 7084261376612771282968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 1044931879700856840) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401625) (lf 972885283463430212) (lf 5973401625) (lf 5973401625)) (lf 3522871)) (node (node (lf 10551960965571011592206) (lf 819754098697355316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 8707908114877520871436) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 9076843020541638803512) (lf 15638241477) (lf 15638241477)) (lf 3506553))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 855771350710796430) (lf 963869286773473332) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728433) (lf 107761669537806) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 7969885260326791331908) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277828) (lf 864777994168983582) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3154468875) (lf 7896071249239915102252) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 7674728322658879438870) (lf 128106595147973) (lf 128106595147973)) (lf 16577880243)) (node (node (lf 9346855575561) (lf 900805697045331984) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 12348489755) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 127557308317776) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 100615985504407) (lf 6420241640352802766872) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 140749300629512) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 1107993272284790852) (lf 14564384981) (lf 14564384981)) (lf 3375425))) (node (node (node (lf 2483101701) (lf 864780748316999696) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 6420241643651337650206) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 7674674275065304383502) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8781623064364780814404) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 954857689941966892) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 7379562416274619760686) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 101166210285606) (lf 128107668906121) (lf 128107668906121)) (lf 1103514964915290292)) (node (node (lf 936845489248256136) (lf 7084324422609508073488) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573477) (lf 972886381565771846) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 17181769832) (lf 134704738771155) (lf 134704738771155)) (lf 3440913)) (node (node (lf 7896026205551422750854) (lf 7084360455804573614104) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7674737322161552801800) (lf 1548443) (lf 1548443)) (node (lf 12765570287955020955674) (lf 140751448440912) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3408201))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 7896017198347805163550) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 108861583835156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 8781695123058330501190) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940485) (lf 900825483422728227) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852366) (lf 900818886755680308) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906513093) (lf 15839133804) (lf 15906513093) (lf 15906513093)) (lf 7986913337)) (node (node (lf 117108525670547) (lf 7084369458605781860368) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772698647) (lf 82472499068936) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 8707755005684329529380) (lf 65426915254295) (lf 65426915254295)) (lf 3178789)) (node (node (lf 84122774184073) (lf 954846689524039704) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 8781623031379431981064) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 7969876246530466807864) (lf 843843) (lf 843843)) (lf 3490135))) (node (node (node (lf 10134610055) (lf 109964250284104) (lf 10134610055) (lf 10134610055)) (node (lf 15637880997) (lf 7084333445201925619756) (lf 15637880997) (lf 15637880997)) (node (lf 48933166964745) (lf 114359276273686) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 1153052360450097232) (lf 16040943791) (lf 16040943791))) (node (node (lf 43433863667727) (lf 702645114417381392) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 7822320312737077985344) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465358) (lf 114362363281476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 208914457788476)) (node (node (lf 7822230220957683957892) (lf 783712107270357016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 7969732104954111623176) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1153035864956862502) (lf 135804116066455) (lf 135804116066455)) (lf 3522861)) (node (node (lf 1286299) (lf 900814493943660588) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 108861046964236) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9002947957855609290808) (lf 1876069) (lf 1876069)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 954863187030343734) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 127552879132686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 9002902928456405270596) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 89620801503262) (lf 10268778631) (lf 10268778631)) (node (lf 15772000427) (lf 954857684640317484) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 8707908120375079010326) (lf 114912455614601) (lf 114912455614601)) (lf 7852679221)) (node (node (lf 1225023080250851340) (lf 6346391609265000529936) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 29140480991253) (lf 14496784472) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 135253889826896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3514795)) (node (node (lf 118209782161559) (lf 7379472332187444281368) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 7969822176946659196936) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 1044943977013116998) (lf 14564368585) (lf 14564368585)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 89619861979152) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 7379472335485979164702) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115941660810297348) (lf 1153035863346249742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 9003074065242245660740) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 900815588220796974) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 118758396592166) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7986896951)) (node (node (lf 12013707411) (lf 7895981161854204739600) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 140751448268880) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 17181802604) (lf 134704738771141) (lf 134704738771141)) (lf 3277077)) (node (node (lf 48929945346069) (lf 7896017195049270280216) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 9002902895471056437256) (lf 1466539) (lf 1466539)) (node (lf 14094516378) (lf 1098997068146311256) (lf 14094516378) (lf 14094516378)) (lf 3359055))) (node (node (node (lf 1543577607) (lf 963853888912908312) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 7896026205547059920926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 129752305074196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893035) (lf 9003074066341757288518) (lf 893035) (lf 893035))) (node (node (lf 95118293049477) (lf 105564055650368) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 963869282075787316) (lf 131403519221927) (lf 131403519221927)) (node (lf 129756332376260) (lf 2097328) (lf 129756332376260) (lf 129756332376260)) (lf 7852597337)) (node (node (lf 117108525703317) (lf 7379562399781945344016) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 11812274184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 882802295128490022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861)) (node (node (lf 119307280507017) (lf 783713207050420254) (lf 119307280507017) (lf 119307280507017)) (node (lf 864795044384964764) (lf 8707908112678497615880) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990885) (lf 1153029269094957112) (lf 1990885) (lf 1990885)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 116558702215203) (lf 13355901063) (lf 13355901063)) (node (lf 15637815433) (lf 7895990184446622285868) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 130851950936086) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976913) (lf 9003056061838852423768) (lf 7449976913) (lf 7449976913))) (node (node (lf 87420906365063) (lf 6641512492847125954576) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879702673) (lf 7896161332227578953792) (lf 11879702673) (lf 11879702673)) (node (lf 44535523123217) (lf 130855037943876) (lf 44535523123217) (lf 44535523123217)) (lf 17248936127)) (node (node (lf 30238650343447) (lf 85772108152856) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 7969741112153366380552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108004270018969750) (lf 936849889374634040) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3506479)) (node (node (lf 103914386137229) (lf 810743600907714606) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 135249326424076) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8707836081472738623544) (lf 7315693637) (lf 7315693637)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 89620667826192) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 954868684588482624) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 17181032462) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 8560226106682844512324) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 810742495423397932) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 7379508373079091216430) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 114360215797796) (lf 119311039013061) (lf 119311039013061)) (lf 7852564533)) (node (node (lf 97316511015049) (lf 7084261372214724771856) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 16375832692) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 130856380121176) (lf 64327403610133) (lf 64327403610133)) (lf 3211529)) (node (node (lf 100615985488007) (lf 6641611576436974796824) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 7674728314962298044424) (lf 499755) (lf 499755)) (node (lf 977398781112287384) (lf 1107994371796418630) (lf 977398781112287384) (lf 977398781112287384)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 89620667891736) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 7084333437505344225310) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495621) (lf 8707908115977032499214) (lf 13490495621) (lf 13490495621)) (node (lf 860233) (lf 8707800060372300988486) (lf 860233) (lf 860233))) (node (node (lf 86321394720907) (lf 864790088998453300) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707655931444491223180) (lf 963865983540903982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 135251071254566) (lf 1925323) (lf 1925323)) (lf 16577880279)) (node (node (lf 7748434236364146507923) (lf 7379481334988652527632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 792710509358055432) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109380) (lf 135256305746036) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3424537)) (node (node (lf 31337759285257) (lf 7822239225953552613400) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 8560226073697495678984) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1099005864239333480) (lf 6375989279) (lf 6375989279)) (lf 3375445))) (node (node (node (lf 4764852231) (lf 95668451639342) (lf 4764852231) (lf 4764852231)) (node (lf 11879637129) (lf 7896071241543333707806) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 792724803814735892) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 8781623070961850581072) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 109956397858851) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 7822284278442500816950) (lf 131403384971407) (lf 131403384971407)) (node (lf 129756332327052) (lf 118759604551736) (lf 129756332327052) (lf 129756332327052)) (lf 1693418338862825560)) (node (node (lf 99516339626117) (lf 900799095546380304) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 114358336749576) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415315) (lf 1098975077242667046) (lf 135804250415315) (lf 135804250415315)) (lf 3227943)) (node (node (lf 119309428007061) (lf 900806797362266142) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592287) (lf 1153049057083326472) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 8707755016679445807160) (lf 1990887) (lf 1990887)) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 117658213859363) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044931881714614408) (lf 7822230229749414133804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333810761) (lf 936845489583292438) (lf 57730333810761) (lf 57730333810761)) (node (lf 202317522370640) (lf 1153055659521900632) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 96217938911367) (lf 684626313432203280) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544912) (lf 891797947497889800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712329) (lf 114362497499206) (lf 1712329) (lf 1712329)) (lf 16510730430)) (node (node (lf 47832447049751) (lf 6420178589958019465240) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 891809492369981448) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603545) (lf 140749837828152) (lf 48934106603545) (lf 48934106603545)) (lf 3359031)) (node (node (lf 846763051944411276) (lf 95667981238318) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047702584) (lf 891809492638416908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 8707908139066776682552) (lf 6778560549) (lf 6778560549)) (lf 3424633)))) (node (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 963880281889751112) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 972874286065451022) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 9076734940747651481668) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 900814494413422636) (lf 13490069641) (lf 13490069641)) (node (lf 11068532865973856059428) (lf 7084369475098456277038) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 130852890460196) (lf 128106595131529) (lf 128106595131529)) (lf 134705544077493)) (node (node (lf 114910844559497) (lf 7895918111459421437968) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593222676) (lf 101166882185272) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 129757942218856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 7895918115861830975622) (lf 783709903281045528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 8781532959386884407304) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761883) (lf 1062963873080770640) (lf 761883) (lf 761883)) (lf 3211591))) (node (node (node (lf 10000375941) (lf 774702703288090648) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 7084360459103108497438) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 82473304375316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 1153035867104346182) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 954862082686738484) (lf 10537246859) (lf 10537246859)) (node (lf 1433647) (lf 7379562419573154644020) (lf 1433647) (lf 1433647)) (node (lf 14027415693) (lf 13288996934) (lf 14027415693) (lf 14027415693)) (lf 16577650871)) (node (node (lf 83418980840614172431630340) (lf 7379508356586416799760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7969633025762309292040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070629994644) (lf 891809494249029668) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3440927)) (node (node (lf 10330428896601853558792) (lf 7896071238244798824472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499765) (lf 9076734907762302648328) (lf 499765) (lf 499765)) (node (lf 2097368) (lf 1108019660563857524) (lf 2097368) (lf 2097368)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 105563585798208) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 954849988058923038) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 91269531746326) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960527) (lf 9003056057440805912656) (lf 7449960527) (lf 7449960527))) (node (node (lf 25840603766799) (lf 116553870327875) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 7896107283534492270646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 134152767569976) (lf 61028197523471) (lf 61028197523471)) (lf 1693417238545760312)) (node (node (lf 6641530511650192507012) (lf 963849490866487312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 130851011411976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 7969930279830390702118) (lf 135804250415255) (lf 135804250415255)) (lf 3162411)) (node (node (lf 972878684850667668) (lf 783720903631814700) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 1153055654153191432) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 7969930289725995352120) (lf 1925283) (lf 1925283)) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 774706001822973982) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 7822239236948668891180) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7305739397988488773654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577896691) (lf 1153055660595642472) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908618) (lf 774704907478728720) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12282405043) (lf 140747891392526) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 134153707094086) (lf 1728595) (lf 1728595)) (lf 3219847)) (node (node (lf 87421443301523) (lf 7379409281792660979736) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 1062946278210371592) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 1044942877501489220) (lf 5973385289) (lf 5973385289)) (lf 3359035)) (node (node (lf 10551960982613777399830) (lf 864790094971142196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223011896) (lf 82472901722126) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 8781713129760258621496) (lf 15638241445) (lf 15638241445)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p27760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b641684eb108e3c441bb8eaf07763bd4759ceef127d3abe36a83771d5e3bf274fce9f0cf53abe76c83d71d661da43c68f0f0e1a3bbc3f483cb0cf619547574eb3876a0ee47594f11905a13ac4238ef31dfa0ff43c487090ec63c3c782830d05fe0f2c75781f507660ee4058827f1e013c3e3c6870d0fd21e24384880712520eec786c6551e171b8c367867a9e13195466d4eff83ce3bf2416c4eb108e3bfc2d58b0f077615f4416895b14ba3bb4579495b8d7e15a437b856d08423c22416c82d12b61afc2b486f70ada3c26313806f089d3bfe1bd8ef31dfe3c1448c893f12523c1e1dd83d70caa3b92782c3fd0f121c2440383bb1dde1a5437286e30b3219545178f031d353bfe275837b1dfa0bfc1e581f507fe0ecc05884cb02b609fc77f83fd0f121e34384870d0ec61ca40878f0307723c02781ca2f01c22a22780c65505453bfe49489590caa160c68a4efd87763bda77dc3f91df33b843734ef7920e286c77689d69de73a3c1dd8ef31deb0bfc7734ef3920e0ff43c48709100e3bbc34a86e50b32286c4eb8ef181c23a6a777ca41158e3bb60708eeb8b6e3a6a4abc3f91dc21b92423c8471d5a255c4b64ee785160f241d9495783d2082c0cd837b109215f450f484983d20834424820a908f07a410680f501b2082c0c8819b00ce3ab47478957108e263c546837b0afa21266618cd705a63b9a423c3b902d619547748849108e27044e2801f1d2a034432e81f503e21bdc1e5815906aa3b6c4e1857519ad3ba61bd83fd0f121e2c3c687090e161c3440387370e521fa4371810f0cf602c436781f1027207024abc1e9041a0364105819b1d5a255c49488f512b63a541bd857d0cba335c773c3550ded3b961bb86951dc70fdc3718ee19d3a1e2276fc0b103e113fe7478a810caa0f041e58abf0d2a1b8c40387090fca19ec40287130f7e0e8c57285b303ce3b7c1b3824706b605ac03380fb0daa02b42a784ff0b5d3b7e7478a810caa0f040f383a307962afc34a86e3100e1c243fa86db0aea2b9c1c38247029e0d6c0f88067017e03ea76ec1e7119a2324105820d1d5a019c0c8835501ea26e400f857d01a207d40f883cb02b21a9455f8ae706f21a646f84e958782195433b87e30fca1c4c38487af100e1b9c2cc8e949db70dec1bb89a89db3275c4bf8a411daf0f2c0a683fe9dab2ba4573850f0d2615d434086851ce93b4e0fa81f107960592760c3d507a62a8246dc2fb069d17a676085e9155e2b941dd83d507f61e1c3c5878d0e261c2c386873b0e6e1ca446d8ed303d2082c1068ead02d6019c0cd89c101fa2bcc1bd857d0382029c09c81f114353b4e5578ae507aa03fc52c81e501be07ec606811102d606cc03a89c11da30e1c0f048db955e2b941dd83d507f61e3438687e90e521e2438488070f0e1c4c3bb873b15b60dc446d80ff14b2079406f8201181a300c602859904da1b943678c0e91b707a4105820d00ce036407e8111002e02b403a85af11b61bdc32e86770caa2a247478a1a91b705ac56d88db0d561a142b2834f0a1e068c17d8ac71d9f0e34698c15503c517a676085e90cba199437b8aa70d560eec69881e9041608340b5806701fa02b405585af0aca2acc7678aa107a60dc41fd87870e261ddc1a782f905f60ecc54b83cb13e93b3e0f4820b06aa3ab44ce837b0afa335a698ceb9147117a62f48aa7077634c41fd83fd07ae0f4c1bd8a3915422674756c1e9030e082a698c78d0e1a1fa433b865514d23a3c4fa45e99d82038c2f48b150dee332468b8c1105ee03fc105806701fa002400b80ad015616bc34285651a62068c051835706aa2d7c1d98cdd079206f44d48377137134c60c386c10b96187c69086d50d9e3374698838d0d4517a676080e30dd617a475683d907ba2b4c52881e90416061c0cd89b915d215f46618ecb05ed3ab67568ecd95023b2e7478a129d8f17ec31e45e987aa17a43b4c3bb07f517a61ea80e30f0e1e34389870d0ed21ddc39487e905920b1c088810f1d0e19dc1ce828100a2008c05885e90c66193476386c90d862c3c68c8c0d01fe082c03380fd0012006c05685af09aa14ac764c607087d3b1e1098b1b1a36305466686d501fe3384105826102d632841a7822504863b163a38ec390021d4a760c957129e24dc1dd83d50cca0fec3c6870d0fd219dc32a89291d1e241a3c8c4fb09ee16e43c8895707e20fbc377891901fe24dc75dc0e71d791e463c883f11d753afe058810e9d770fac1f786ed0dde03fc75d8a3914b2038c75ec66518213aee75c8aaf15b6037c1b88c03182a303460286c904da303a75cc0e10b6e3ade1dd8e9a8f231be41f883ef0dde2b945288aa701c2199460880ff81fe003c08047118e221e423b8c7110ee13ab632a8eac8faf1bec3eb85c89d6b023c0c581e09d670efc757476d8fd61db2758c15503bd3abe74783ff131e05345394ead8cca0a0433b82c70fc63aae40887689d5304b400f4ea783d20832752c5030a753a8e11882789d4319dc3738e9f8fca3a7640488069d3707941eb83fb04023a663c38e9790221cea3a1c7d50e853a562ce84e69d270e241e1840a9d230f2415a4e8f83ce0354746c3cd03e907ce0f3814f03e53a2e2ee85d503d2082c0c481870d810ffe0f381f287fb0ffc1c983fc9d1302840f14e878cca19e2742c4b7099d3a0e1b783d307f9) (q (ReplayFast.packedGroup 6 0x1b2c12a8cd284a3096467d821704aa094466983590d963402226c5ed04490406082804f00a20134025844d16022ffc62f8c61059a040476e83e9041511360868051009a012c2268cc1181632b416682591dba0954683835919aa1b2c687444d820a0144026804b1e5611343178f1d04aa3cdc79a82591e72303a79bc62f04aa3c741668f371e73303436a8c049e3b108478e4f2b884232943178f2a9e6f0b3412c8c0e9e6b3b7431784210202066c2294f338a5616ba798c2ff06b93cbe02281649e43005c0cf444d809611347908cae889b10842264f2180963c8465884211e62114c3158f2e9e63012c7908cb10ace3cbe3648cb69e5b120c78a4f2b9e423c542298cc50916159c66186c919993ca628185ae9e4f121c78f4f258fa61e62791c8030e9111362ae848b08993c862468f1f8c423c5278ec55d09161142097c12f07653c6e3838750815f07b40574f19815a03ea78bc42108993c56210844e9e27189c31782dc9e1b10847864f1189c61c343a04f0f84a218a431686f69e1b18bc2274f0b842e0942782c12d03393c0e27b85bc9dff0a2c17382e09dfb0f340f9415982b2051c00f4ef78286054c00f4ef387661a1c3604eef8bba1a8a775c62b1dd310842294edf884218bc2294edd842e18bc1284ed98fde1c7a76ac1e71da91ebe40887ae8e5f1f8439747bf90061e5a3d8c8110f7d1c3638687b08ec720243b147c78faa1f1a3e1c70b0f853b561e381f49d9b0bb42064ecb8f321f4c3a74eb38d2a0efc3724eb18c86196a757c2ed1059270e3ba87f91015256e14582dc919b187c31e48618bf61a8c2eb863c9093212436786d119ad212666c86d31a25211e66f8d190daa348a3f4c70d0fd120b61c7840a8f230ebc172477381a207d23afc21904360eca395c75310021e52389c6c70d8a335a2f4c4b90b5d00be3c884fb09ee16e427586f9005e17a2387c6c50d86344a27fc06701f510ae3898777069d05363868729021d036e77083f680ef1e3c087870f0e5500be215802f09d6053450583bb120e286c1e9837107ee1e243c687090e1a201c3f4807712da036c4f386551dca1b9c371867b140216c434586cf143a05541c6853f098e37ba06dc861057e13ac14b80db14020a261e4828b05ce08ac27f84cb0569036e1b883d307ee1e3438687e90f161c2c3fb87890e12201c3b987870e261ebc3bf869505f63b94372831d063617c432785990b3a167c018839f105a19b411284e70e8e036c37d875f051120b636c867903df1aac32e86f680ef282c1b8890707a60fdc3c6870d0fd21ca43c48709100e1e1c38987bf0f5e21944308a1b03523bdc0f4820b041a05ac06c810f022202c403b81ef13ce0a2c17384ff072232ea27fc22b07920aca0f7c6551d2a1b9c371867b0c1a197c2cc859b0b3a1a3434886c30d9e138c2a785c9088e1f64401879e829b053474783bb06f606a40f3842309d621241c884ff0416083406c80f501ee233441683fd0f1a1c3439481ef1dbe043a0f7c37b105a335c2c1816b0776079c09681ef108e05640218be319262a2c14e8ee8905b0eec4a48929105a24fa466ce8f0776079c0fa83ff01a204b442348499d1e0eec0f3842309d60f2c0fa83ff016202fc06884cb028a212444f801f1dd6232607b820c90930dec1fe86550f121e34384870d0ec6201c3f48f010dc619ec13f86cf07660c846f7414d9d1e0eec0a689b3131e0f4c1b8865507ee3b943c489a90e120f2c40383ff0dce056c2d889c2829b079c2118e8f029a07c41ff84bf01a20f2c2d784ff1092231e09a820a829b3a3c0f38141029a052c42448c590121dca424c4ff041608340c280f5108d13fe27f8eea908f007c46288b9113e20b632a83d31dc9108e21184250b5d13fe759865506ee3b9478283d3129110ae017894f15ca10ac06c80e11d4e2942215cad3119a2324275842b14a207a4105820d00ce03d47658a810caa13fc096801f1426055c0ac814b157e2b9c4dc839106da160c66b44ff878213fc37188070e121c9408780b103e2284a39dc5b30e4714042a744ff919a2324345869315ce14ec29f85070876007a215c1e50b6e0f6c100873b0e2620142158abf0d2a0efc37186551d9910ae391842b161e043c0588a13079607d2215cecd100a1f8c1e08f0c805f13ac416894f15ca211c52881e50b6e0384017842b09fe2afc77a8849150205ac1e0865503fa1cec38987e3100a3c2a27fc42b129e2b9452880e10b6e07944668695077e284c7478a810caa3a54371865d100a201c37b87130e121aac35f86bd0e761c94574844b03fa043c2be8545016226e460484ff03e9212677a8a811d2a197437b86bf15d215f42ba89b915ce0e04758442b929e2b9452880e103da16ac57e80fb12b601ac0338ae916161514580402f929e03847668c0d161e232c46388cd068a0afc27586551d2a330c68a865d0cc60b3426384cb097a1bdc6578ce917d616bc35586bf047e00bc3a98a130df607c43ca81310856144476a484789d607a4105820d03360364574884715023a5432e86f70d723b7450948479d5a26e40f4820b03362ba42be8ef5157e0de4424482d89d6211c77f882d1d5e0eec77586551dee345426581f507963acc1bb8ee51e0a3b62775c929145e2a247818eea9db30f5c48c4eb3927e0eec7774eaf9de63bd41dd83771d65) (ReplayFast.packedGroup 6 0x16ba2b3c42100de159c2284f6580b23d92227c42100ca113a7d0c52f0b2d1e5e2fe85310f2d1dfe408877f073d00862fe80209007188440144df8c26137c2224f9f8bba19aa7cec3471f113e6e0ea8f998072028a24ac4210c421254227443f883e10fa7cbc5cd0cd520061d282da8e6320043984f95868e090a190c32906420eca043c213010d3e4e095817c9ed7188421084911ed517662ec85db003d3dd615f80fc8f433dd43d04f8f898616ba401c5fd1f1d15862b085ae8fb3200c3ec85c89f23029c08a80fc97c3084c02880878c322f82042c3ef076500060428001010d3e3e243863c9f1b190c3354f85848e19aa3cbc41f1f091cd639a87969f17084c30c834b04853e160228f849f13084c30d82429f0f0fc43794f85893610fa7c1c7a11eea09027c0c4190c2e150c2234f7f87e2082a7bec007002a181c297843e9ef714c40b04f798f7e1e7a7bbc6c10c4a1bfa7bac7d30eb515662ac85ae9ee7196c2ee86a09ee3105c2f98513085d3c360388f0c9edf16247b6c5030ad93cee303852f05513b2620f8ec88fdf020c38cc7d30e310d8e315806508a10d861b083a906c51d5e1088f3a8e431d5c3f787209ed715742284f698016001c0ce4f67800e067a3ccc21304821e64041444b8842112a7b2c213025606b41a3824302fa1d64399c7e10e650d0e035844e867f0d0c1d1833e9ec7156c2254f6189ee1aa27afc4990bfa18f27aec3bb078229c27adc3eb0de506960d28c430372335a0d2c1b7037a312a0d0c1a500220682651cd3919460c5c62a46a98b1e16f2352c6a90b9e1a927acc017017e3b4a7abc5bf094617027aac4f709ad3d4e40687658fd61d923b3c80f1e021e4c3b34f5185020b1a7a7c60b04713d2e29685ae9e9313c474a4f478cfe1a8a1a9c67f0c0e1a8a106c3a7074208321a8c35306a20eca7a0c3e706b53cfe096819e9d8313c47604ee39bc237943368de29d83038c3328c2c9cab395c729866d1ca939d63018eb0844b0844016829d044936866cf8da10cda3672463c1e9118e16ba64dc3c507ca10423bdc7f90ef507d60f381f497e314143444be9814e03ea146c219051a007a37dc0530df52f967498f4097c30d241214b1f8026179246bc61b088b10642224807900e1b443678df2900f380c36a8e748fef106402e84468f771b1c3628dec8f6b01140b0479d842e18a42f247999d861c523a9c1350ab2143a3a8c6950d26250a3a5c0810e931d2439ac8030e2d1cae29285ae8e3f096c3da46fb8832111404086838f3a200438a46818022005c07d432f8a360c8e40582ad8ff21eea154c41f093a00f421f42a78bca1a142d740038c02196c00184cd0dd61a0415385bd0a5e1aa435085d7074e0ec458d86cb05520acc1978b1e85530b9c33542a78c0216f429786a10bae2c44010c49b0c79000e300865b1d1e1a2c326865d0b7a1bac3778f470042000c15682a70ebe0ecc34186a10d460c8c17f84230bca19a430e862705e2163c37d8cfb1a0e33ac66c84570e120aa237dc58f0b0e15c431b82a90df61c261b9837b15a50aa62c785870b2226cc38f89c50d660dc467040038c023d1c01086ef0dd616f432d8e8f0d16193432e8003074a0ebc14582a90cd6175c31386a10d4614cc38483388453084476582288e3f163c4dc470b87aa0fe2384c3670ae23a4c1bf85870b1e1bea383c80b0e0b1b6c380c70b0fed1bee37d870107763b0477147018c6e1b7c3fb870b0fce19d237dca151432284c504844309da1acc71e442d87761b8a193c4170859096e400879c804316b426840039e8e1bbc37585bd0c02196c14b864d04b60acc01083c9020a04a409286a30d52017c2eb85e10a2214cc2c3858f08a2218433582bf05b21c140018be917ca2f841938be68007324401685ed0422000c1128cad19521d4479f87070f35000e30882130bda00b411287470e961bec38087530e3e090400180b28e0b2fb467d8cb1193633ac69282130c32017401685f7044a3b14120432788c210642f5803308521e64382874f17e20ac6108822484b7180415883b30d060c9c35140218ae20a5c34582b307460ed41e483c50d461aa42eb85e10a2214cc2c885870b1e2184335844b1e960084024825b1e9232ea12dc075057e0d9c1c8825b068a0d940b5870919f632c464d8ceb1a4a1064109861900ba17dc218872b04851c2646b8f4f03861cd438488070dc5235e65f84191ea23d4c65e85eb08621e64382874f09e2324446b82249ea7183c20c8ce7195a17ac21882130e5608fa7a8c46108b6339a7a7c63711e93d2e7a58391048e09dc1b28f4d80c2028a7a5c27504fa09240514f49999a1b2c6624f478b7a180432d82af098a2c142d78f3d0a4e1a827a2c3bf0dc53d0e30e863c9e830e3c0af4f3f882e17ac236842c9db33b643a546818c0213042d786810a561a8279ec6810b5d3cee18985ed0062089a79cc12d02c13cde1f886f49d5b0fa47564f3588661342795c6bf0de53c760f283db02de07fa62fc1e507ba039c1004bff87aa1da2105c1e904151bfe37c83e50de910562da81e502e207f40b4c54f0f861cfa0b1c163001605a2209c4150742104a37ec0050dfe1bf2229c06f08a51cde3fc873688a710842b3862b08a509461f786f68203013c0288053009a012c0808c0918ca32fc65582cd04b233ec128862d1a02))) (q (q (ReplayFast.packedGroup 6 0x103a852c28101ce0b1a842d0851015428e0c7835ea14316442df4771858e1dc4273509f82624276342850ea1370f0c20750998df217023b7c2c70e871d0c3b7509785f60db418d509581963b52849c281054542461dc87d307363b92847c3f707320c72846c09d071a078a845c5750d261b6a844c5010aea153a843ca410d2a0c72842c2ad0a3d093e1278f40818b0f2484240b9818a02e2842c2ff04560ce205cc0b9003d420e38684e6a1030ab425a851b20ff109c268507d8c0610fa83dc2fb0d36417283cc5b10db640cc37250778b52134a83ac0cd025141ce0b581dca0e3075c2df505d877e4172101c3db0b6a05dc3598203069e41be3bd873ea0db03fc6115029879a40a2835c4fb0b7941a62838136a0cf0fdc832c7110ffd418e74e86e4a0c316dc0738202a0bf0f141789044a0bb0c743ba880b0dc9416e74f86e0a0b308ac19d50578fd219e281dc3c505d240ea82ac5030ad5414e2c685bea0a30f14822504f80be040a826c5b11d6540de1f69036a09718ac22549c393860c72824c3af0569411e1d582b4a08b0f9437c8410a08716c434986e49f3f3ddc3128f9ea083056c1ff503f87ca103a81ec2ad0a3540ee1f084108a4f149c2d7503982e60d3a81bc0f31d4d40d62c385be8ee31dc43d950338e02202a818c4431c9140be315844ea05b1a54815c80b0e021b7a814c0c903e9409e29986a4a04b091c16d50238e1a138a810c06f1e2d407e1ef8385081d407639487408d070144233861b01061a0c2234f3f838e3cfa80dc8f711da039c4744ea980ce3aa280ac61b04813c2e1f5820a8edb01a478541018bda009c38b87151e463b0c22682270fd60ef4140876c8003020c08080008edb184402887eb04860bec1ec839f858e1db41cf4fa580d63ee27b8cfa51ee117ce28c85f29fe7175c7cf45c789b61bea0bdc02508e63fca072c7150e623b0c38b82131ff20d1c09585c7047a03940bd460b8c1640527a1c4871e853ed62fb8fb49f3b12147ce46498c920a5280cc02901053eb6011804d1f590cb6096832d02c9405e2ae84850fb94056023843ea02712ec2d7413f827e089a808c5eb064d21260228848a01f01c4793500b862a402a806c06f1e3d400e3109002a01717d411350098bee0c9a803c6130046043426c86fa8c9712dc325500585fe0d7a397c621068504fe397813ea00712341a15001823603f27ffc1cf1e993ff61ef8e929ff700cc18982269ff301641a382429fef0ab42d34ff58f363c6c1134ff38a2a10ba7f8c03b056d3fbe791836d044d3fb61a282428e9b3c8c113449580ca1252397c72f0e993fae1e583fe9fd30b4c07e4fe785a63e427dac035085e089c2888fb4861f1c5c38a8f231d86089c158824104860ef4187828107b21c0c3bc834e9fcb01447d54fd19d863dd47a780171fa13dd630d805d1d863dd41204f0b85b218a4785417b825606b40bd4fa980b63ea27f1c3df08193f860968f2e9fbf0a4c2f24fdd8aea23e27edc3e308213f6630e8f8c9faf0fac1d94f8380b23e0a7eac6271dd13f4e1f88ea69fa30d140d14fcf829204da2f9c5f3085d3f367e68a5d02de2b7a7e6c17302e2292a7e5c173088d3e76298843e9e1f0f1c1ff4f01860204da769c94106ee2542464c5a909a1212629a8ec8908f019478b4811897202ba404c78707f11fe674b81fe8fe3183c22247eb8c220902228c62708a11e8646b87a11e9d1f862fc863c8fbf1f7c46b4721816e007a074c0e90e4209023efc7a30eba09023eec62f08a11bf6310845081cb039437e479980a21e623edc1e71da5137e30984de8007190c00147d5842e3c3a3e9c3c11e011f4642488468f7701747ce47938d861eea226c211089907ee0f281fa8403079410042238422088a113c211044d10a620b84288863105c218420383ca080a0ffc1e503fd07f60f281fc848b084c122423d842608f2223c419088d09061098240847f084c11f478587da23223bec7930ef91d163c987448e5b1e4c39647398faa1ce238dc7850e3500163e980048c831fac32047ab8fd61eaa394c7eb0e511ea63fc87a88eeb1fe43ba478190121e02381c8090e051e0e40887828eef20443bb47cf8fc21fc2320c7df0c8117263ee85c88f9b1f6c2e445a78f9e169a3e5c7d10b4d1e0e3e585a68f031f342d3439f8f060e7a381c781073d001638180049ee718047b94fc98bba196a7e3c61b00ba136c2224fc58c4e112a7c4c5870b793d3e02e8f8886c710841b1434388420d0a3a9c2151e9d08962f88224884b10943a948d780ba235a62fc5b718bd3a360f38e8c826f07ac09b429584320a520f8c1e703e107de0f381f68473085411c445188421142185c21b0615143e212850e841307a4104420783d2081a2b3c62b0acd3cae1f58f2a9dbb01c476e4fc3875e0eac1ae4fc18a0615a215ec17f003d0ade15b83a505793efe0328ee89f7b18ac78a4fbb80ca3ee63138f149f6f124c210855b06c53bd61f38ef49f6b0c340b2475d8f0a1d727d9c4b909a53ec60d1801701f93d8e3158f628f7320243dc4fa988323ea276fc0711dbd3ebe09885ae9f2b084c1608240885f105c21742438426090a7c1c2130c223e5226fc21309be0b047c14fad820e02027d5c0250372020a7d4c545088d3e9e03381a29f4b1cd40414fa38eba17243c287dc9ed701bc7b545298a52) (ReplayFast.packedGroup 6 0x28a8eec4f323b718dc33c51d99a2a345c3368d12a3af197437a51d580c2068a824c1110cf21cb639687ec846b08d482451d39b5a36a43368daaa3a300e419f47238aee1c8a1afc19b06bd473e06f8110a39b13bc08847d587e21f528e5c3bb0dc9472635f86f6a38f055419f51c58cd209428e1c4f122c603840a651c18c6e1b7a316c3ef0cd20b74316915ea37f13c408751bd81be3a6a8ddc3ab057546e606c82c2a36f19748dac6ab22bd46ce0208538a363074410551af87ae458a8d6c4f30caa46ae31b867aa35316a426a42bd960a3bd20c2c185057945e61dd917907f5469e32a8281053d05360a68740a31b3a743734ee783d60c0477340f781ee463283cc6930b0641e2152c1570549469634586e4a3473a9c053916ea3431a8419e519f828a055c00f519d8b6e3c720fdce9903f5466e74c83faa3330f5c1bd90ff2251465e74c8200a32b12e48b747d58faa01a47534f978b963e5a8c9cec3047d0ec61d783a507623f7a8c8c4f10221463e1d783a50675463607a801ea317082c46381a2a31316c4373478f86061a2239cc7390f1d461e180801ea0af415c3c6518587923b9c3af83030bc9460e21991450a6d1dbe62f83dd0edd44be031912ea2b31af48ac5041879641043b983ff0f0a3d648c0c145003d45fe1d9827f054545f602084b29fbf1d7c7ef83b2a2f70be41d7834d04760b928bcc789196b3a748934cb1996232dc3618cb4a2ef0c0c1d951758b9e172c360517389ba305a147c3b30ebe0a3c2f25171a1fe3c728b7c20b1d4e45b603380fca2d7005c0d151699d8a089a8b3c05f04113efe2598fbf095145967628222852b02ac14a516381c216dc10051619f0e443c79b515f87e21bda8aec15b03ed456e33485e4a2b31ae42f2464b851e192a8abc5b5040145562788676a2a70f3406a82b8a2a3199c325514f8e220fea8a6c3e90765452e3b290bea2930f2c820514782ee16d40ff51458b52133a8a1c3c902b6450606a81f6a27f19546974325864a0aea89ec2c71d561e1a072c05901c9424632a909081d30154074513b83ce435a877c05121dd000601680009eb300247ac511f8bea447a7a1c5fd1e8544260299108a1470fac85150c7877e431a859c5032165431607890c4a1c316d487050e9804a43a282cc3c920b13f9623e8fe49fd3046c7f45009805a4022125c2e70495405602e90149e7f018479f4f9d808a3e7280bc06f202d3d8e2108f62a2730f8c7534ee587763b9289bc0db1e89201e40386c30d961b246f8477383ce1dca3c2c1e90f0944d61e381f2a20f108488347dd80e21f723a9c0470ea544ce1f190ce84970fbc334824b12b544c61ff81f5014e05627a0c2471e8144be02f82dea25b079c77a512b86f60ff20b4c16903fd4076100901d022144a62da817103fd40961f39024830f061c1f4835aa0930f24824833aa24f0eec8214ebd87ca2b941f883ef01fe2a9c528894f01be449c3778ebca24f0f942e084eb07e229441f78aa715ca317c3a08729129e037c1d0810f016207d45095125808a3d2c83e5123898216ba3f5c0510fd53ed63df8f231f6910be01a85f7085d4486030812d038e068a88fc317044d44760038f14a237019c0d3511980ce040a7fdcb09161e11645854ff58bee3fd22f9c5f7006a17ca580c16f16011f7e02e87de9feb00d47fd44df80ba137a2f9c5f3062e3fd258fc0352011005600a8b1e9ff70c9c76582b08fdf240c0db87ef0e9d3b6626c8ed88fbf186c3ef49038bee3fea398c903027a239a0bec7470e6205f288bc10302413dee0228f7aa22b1afc1b251138c520b3c7c651118c523e3287cc1eb03da43e2887c6250cd53eae39a8faa8a6b115404043378a6a0cda09fc5f5062e04fa886c7490ead442e76282b0a2131174222510783d607b410b8071003d1d2e3a582b089bb0b4c07f40e98582185426e80e8a20b16542c6844aa207001c081510180d2040a87fce9907f143f63b2878c9ef707ac0f38f7aa00f118c80350fb898e0ae2341c1b30a8a1a0a87cc5d10ba6007a863c13d218d43de0f581ed083e00f400f50f58c3e1bda777ceef0cb53b6630986fa81673b6405942e380860b8a879c71720231efc80850f18bd61e7c3df8326866f0cdc0b3479d8c861e72119c233056543be0de80828bb307ac0f685d8a1db3c6c2e450eb8e9201f2000c0010449122e2458fb8a1d3013c0d5807c80031d3c38c8000a1cf18747af50e5864e1cd40404f93809e06ac7c950e387ae0fe2870c17103f9437e123838704f5437630186010a6d1dee3bd878aa1b7191c2d750d98432085c16d50d7815a16ba86ac1930332007a171c33705c5434e1f4819b04151a9e2eb85cb0d4d43461f48187040d1f1638687c4a19f062410550cd87d2065c10342a581a207da150c2a5072e0a82859c5892165432e70b8bb708ba38d2864c45708de2e2a863c5b10d361ba419190c0a18b022c1778126a187155c2d750c18a0215dc28f50bf8772424a171c60904710b7e17183ab05bd42f60a781f0a17714043c150b9848e0d82851c6bf214542de1bb8371157942d66c286d31af942ce0a785389f87091c7e182dca163036409050af87720fda856c0b1027207c2855c0cb03e142a62c685bca14f0f9437c90a6826f050428581369d5f0f847575071878e0ffc1f286f920e2103a853c3c30716)) (q (ReplayFast.packedGroup 6 0x1d2e02980270e954b7601381b101053d1e3008f46988b00f476445178a2e31942a38d008a2f15142a18c708a2b1454622851318a1145628b851519e1430601785be80af015c26d87f09fef14047fb90c0a2430d142a09120a5b7014c01281b701050916109867d069617243ae8244865b013c0d890188087010c19652d98e1226cc1b889b8a16f42dc569836d157d0cde09681cb0345011e0238336a5af008c0868080a03311d480c52d58b1a211a969c55d20414b4627b860a9193232429e476f81ce1dba913c371244d4b3e1f1820a845317dc11452cd8196135a965c05f01454b2601380808fef186c3fb52c78c261f5a962c3151c394b0e81b866a9cd316a429b4229845210c26f5cc971cd20c546f5521980224862960c3c32566103a89bc3b70caa44da752c5871d49472e38391caa2ff0fb47e9820b02fe03da3fec3bb0caa3be48c047c78f8e1ff28a8c62108954216826869b21093d660f38f58a23f0e1c8bf429385264542286c031223d0c26184850ca57f009c64b430f80620c3a7e8c0671fa149060f59240846b17ec11a52bd973211b45e1527f8676212419c4d55983e49fc6aa52bb87821b92954c5fd255121d63498874a57335ec5bc845d1b1544a61eb9128a56f2e2422d8b8aa56b372422e8dd4a54f4a945cc92a717854ace1d483a106754ac60988160856b085415a52af895a107c21a85e4a2bb0f2c8ae4fcf8a0e3f3a956c4751c2945360f4914ca557467c1ff52a9808210fa952d2a51c46117472042b584320ad2953c45b17514a9623484751c0d4a8e2fe843ea5433a648c04593871a05542c95291842a4a4294fc0c7003d4a7617f929b87d60d6a7e7c3011f9d4a661eb83faa52f457c1f8856704150a3e1e4828ea52b142435b856ca527027c0935291842e09ca947ce331ca611a45da528d87d61bda945cc93053a336a1a0c3a907420d02923c3eb0d72491a8cbc3d7232d3f5e17f8fd6a513181c3505287875e0e941a052858bae143a8c3c3cb03ce1d7c8c383b2a507019409352819dc20ff293fc2c11b5949f62eb85cb0d41478610a821b23c147d61dd91f5239549ee06581f4a3c3178c2e991e0a4f3449c1dd80da9a832fe414e8d40a40318547b251a1a402468293bc37111e149d61b98946a2d7003c8b55213a4263aca863c655218d426e1f2909aa4e719a436047ef80521fba00ad253002a179288dc067033d04ce09983b281f303e488d527186aa0e42099c357026548260049208854f073410540fb8012001c07d40f9802e004407c401b88460a9a00ac015003603e2936c27504e6028431e413382661a1e343830aa0df0f6c8375233829649b28bfc1812465426e1c4909aa2830f348a050d19d2e44a2166c0b122fd061e0c382cd21a1499632a9264863b0edc18e526f8caa3b9218cc6110c2a19d210ec21d063149b606881f09f47084c7d1823e855f0abc17b526b87761b9a934d0ed0561499e3528d388e070a041de8702a4cb1a54371526389463e6a930c38f0825497e06781f6a4bb0f7c1c1840e86233a74371829f8ec61c0c188829e8ef70bec1e992270ef60d3286cc019002643622c9c5931d11496e11782b6a4b313cc8edc7e923b5495e25b910ea4ab331c664866d1989494e00c801301f1494635985750db5493e00b801101f9493603a81dca4970dac1a752498b5e130c29e4f6f8d7e3dba923c30706b9491617d831aa4870b9c12383e712b51a2624780a28a1b1434344524186120eca91fc4b50b5d417634d85b1027a417291ec215042e09d2116c22d01a60ada416c3e3105901de03b83fca477038487052399e6e0b4c7e951c987d6472234bc3df07061032347c68f0d2e172291bc66509cd081e1f4820685ab091c81282df075e0b5291ad025075e3d02919c3051e8148c616982f6a45f0ecc324c2d70c911c1640583790e0948b62d2854aa4573cdc7c38e8b221d3bbe17684128593180477742c585920e6c16252298bfe0ada913c3d307f1451e1ed9146a44b172c351506f82ee16d41a7906f03fd488e1f082e9081948861dc829ea2b7199c8ad42a387720a8a90fc76305454866003816088233f4c1f692190821487621d815d0a71486e26a85a90a7948661698f36a42f115458f4f699ed2028a90ac6932055484e2cd854ea4230a4405f881085330a64371520f8bfe17ec19f4f538bba175436046e98caa1ba26b9c4330a711df63be87fe846f08dc19f42d58dd60b5269ec3c10caa1f4c7a986e297e735cc69e829d17e5436607d90d8a417181432d42d585aa0d720a6c0e109e20534905520d8baa196a0cbc1970322007a905c3db22c5482600380fc8c9302ac3245207a2ce028a152c3cb054940e63599038a40b142c2d7518187720fea3b9d1490796079c76b87731eb246047f55203900a410a900c3390c120cf28ffc3e906b91ba61e082a31ea61ba28a6c2ff22991dbe140876ea3fb0cec1d9821d04fe0a7a8f4c5b50aee47a28fdc3c1208547e601c8160a3ef16cc3d787b109ce16942a751f59dc20fea1afc2ff06bd47ce3328e94840f066c103476f8cca1dba87ac61d21e905a635985010b6a05a28f8c28b05ce0ad28f7c18b049d47b61f1840ea3d70ea420751e98a0205a28c8c0e12321479e22d8ba6a2cf01848b351e58416019c75351e3994a300c1608cc8a3c31a8419d51df806e) (ReplayFast.packedGroup 6 0x177c2ed903725dd062694d885b06e20f4c1dd8f2d02d6062442893650b3243fa9b2d29b10b63cb40e491a586e20f4c1dd92271ffa1e247528e9d23493cb62ed85d30026178c2c693650b623cb443886a302aa140c9bfd0551ae63c529b2c38d2536216c1dd88591d66203c3889226a5370e1c94d4f2d8b1a16c4438905526363cb4854529ba5364d9443c51e1867205548f0529ba5363ab4428529b870e4a6a9bec59120d54a6e2da83bb253605ac1eb919b03fd1a8642d887910e2176c2e985e30d421b041b886b30d26380a9bdc65511314de604f863ca6ef22c41cc905ca6eb0bec82e53198afa1acc36d4b0183d22c020b4c17702d141961f482170436066c88a45bb8b0e16ea7fed27910e103ce10b821907da03ca6e0c6db20ca0ff2651c5db0ba6085c0068013042a028c5f2c63d04ed2c061f8875e894b0fe483286dc833b0f940ce440b8a4a3e3a202c69511050e2e27e86a8833b2f9432a840b0432004c00e821b080a0e2c7fe83c3107a22641d981e910fa067458044058816086410d9319080a174c2f186a326d63702205cca317ca19342ed85d3001a006420583c7247a18f404f849f094a035c26b4bfb97f60a746a14ca3999e086410d8ca3263122f634a88bc9947101494840f381e60b6a5f2cb050ebe0f1c1e185d3001a00742f19375080a2f943518ca2a6eb177c91e9009198d328e10a8ca2a6e71a54410532989960aca694c5df0ba6226c32d86551a5147fe10b8013003a086c0cf91ff03450a8e406880f0eca1c44151839b07ed108e9948422a6e3004c00c820904160fb407e536f8caa21529b6c14f03bd46fe07091be9e5b176c0098f2ca1b30fbc86c48b1a09a223e77093108b8713dc2e14881911e220407088b091731a5445c47f98f0e16643fc536b8d2a22529b4c69510814d9e78c82e4911f037c071888e9947328c42c5197a32e0ff29b2c21b21454d8e0da8b58a6c3003400e87daa6bf177c2e9865aa6bb1aac844529b842e086c94d535b87420d6a45ec6931179492e17d924a9ce703dc7e94def848e3cc23cec79d1bde1b14700479d8d8e1b3473942e185c21e7416d534d8bc22e5246dc17706da1acc1ed88da82d315d40b450ffa1fe07fa007c00f000e4d329acc1551d494d5e2d88780a6ab338466b86c919b14d4e2d984ef088613a29a8c3ed26894d3e74c8c5ea69b06140778208883f03ac20f5349878e07d49a483fea6971aec35b85e4a3ab47540058ffea6934b3c9a091389df30eec77c83faa68f1be41f286f28e73071439c83f8a68b3a9c20f820aa6870dec1dd92faa3d305c48f4510b804e01448858242a1cb00a4237805121c94d06053803f083d4cfe75383a103e94c960d59324a67b01ac78b46438c86189c2f2533b809a008c97053399a1e30540858b62918f0fc44635337886e034426853358776410c7708e82a66713ec2e04ea99fae1b0220fc41f1d5145fe20f917ea557107c955428f883e0a3a8c3c41f230d467e20f919e832f107c0cb4185883e06128adc41f22b51dce20f8772a083107c82040f7883e03da8c2c41f23093f7e20f8fde8763107c1d85159883e4562898c41f22611e7620f879ca1ab107c86a4ef7883e3bda0acc41f02b102e620f80b8851b107c14645e5883e179200fc41f003d4cc602781b100f94b1e20c92c69fdf184402880272662090c7f7837301053fbe2f68fef0e2d4cc602885ed004e1d543ad8f230e32089c1bc8082a65f014408092c8a65b33ec67f86d119a53eae68f866f1a0d171e08585c682f73eac0bd532b83a2125c7d084bb0ab14ca69948b5508b22d4a994c47308ce33927f0c53103963f82993c5311e5d42162d89084a64b009c0278082a64704b40e380391f6940262fc865a8e6b402439a92d6a59301449644a6b94d624840708a26a64300e403081c701454c7e0f485bd0ab2082a98ec37525f54c6e28185870a6d4c6658283b2a53f107c05d929e8e43107c06187209887318c5a881ab18853d9e0058f66a62f107c923915aa62b0f5c1dd83f8a627152467c5311876e0dd41fc530f87d61bd2986c0d923c54c2e2a48cbea6130df47985307996e34cc1608c1481930324159530583b207342b74ecd87c23b32981c46108f62e52980c0cd09a14bfe2d88501027a42127f1c3c31fc54bf61eb8768847308e413c4c3581be30d297dd1291d32438a97cc469172d4bde1bf9058a56f0df420752b587ca0eca917d2b7256a2e42185c30b245d4bd634a8d2aa5e7145462552f1a0ca1b7a7f1c37d1fc5485690a9126a5df19ac8af52ed8d824bae1f890cea56f4adc23484751b854ba63498956a0df0bec1b686b320dd4b9e1f8916e92af0eec4ab40db877e036c82652e585fe0df41ef835aa5c713f431e52a58cd630427fdc6f90b7d34fe28b8c6898f331e46c64b179b2234fc14e8bf6961b18547fc42d587d60b5243ace4308ba38a2433d2a508ce11f42398e088bc311642328b9a845300d411445d188e22eaa211cce919f211745ac442187da3a9a20fc41f0846079c43384f703ce17442f086a910ea1a8458b441f8842107c97284231ff62c2c22b8b0c9d8b3b1480551e788ea479a586d2e3161a108a972c41f1612108a971c5b9163a108a8bec03722f931e66d8854918f14b86083807ca5bf0134085847b01014b7602792dc9f973b0c12d8fcb0485)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf4629806900fe00ac6878c1502160094026826d04ca09646708ca1196e4a44189807d0e2e03947918c71044e3dac2e28d010b8f118c2e3402b899209b45f78ce1005609bc5b1929104ca466c650407f80fe1bf61378b6280ff346c0348c1518a601d40268025037209b41328ce103c63284189919b1a1e4ce423c807f0dfa1c5c6808f23090e089c47a85f123c204828cdcc15009a13245f792e10e2e3c8c7e3c225234d1bf6026807f0e2a096c7e38259196d01a637e8069196e04fc87646fd8dfa43b66508f6584ca333237ecc530dfa32dc793c25919991bf6666826f16c6466c68084870dfa3e9480185411a66343c30a826d19c23c9c7b2847921da31c28cdcccd04de2d8c01885fd16361e64687811b099212645f7919b2402119c68d84c71a5a08943a38ec3202a0afc07e80091ff9480600091a6a33706dc7bac26d19c11e66666826f16c61e642318105022a4b2476c8bef0e2e34cc79182d31fb20894696413f999a09bc5b180270bfa001c033806b18e234043418d1b09361e5c7be843f18a634dc28881ab025604fa3cccccd247a34941378b6304da33843cc845508c611e46808d1b0dfa3e943cb855d0a8234cc629920118e11e6691e8d25199a09bc5b1826d19c24a44013805101061c5c38a8f231d86096c8058d370f32314c42484871a023dd480a88d7014e49a23ccd23d1a4a33341368ce104de2d8c01380512522020c38a825b0e2e3c8c18982270b8a17c43cc8d2d057e200c68088d709b2466a793cccd04de2d8c01380512522020c38a825b0a821fdc7938d00a52306f40db8d1b0f2e314a934c2bf09b22fbc69980011fb234b291ed23d17de1334932c6731a5948f606c8b1924422d8c23d810d0ce24cba911d0751a354886666826b19c21b5468d91f79e76479e3688d368167029405951e1899a34b28d3c4c71a59466e7ec8d32a317019c7bf51218c36017499187550f3e090c89087f6a2f71efc58f50ed8aba346a859c6d51a3541d613586d519c11cd639a87ef17de41969a08c52a083079c2818f8f216540e61bc869520562c0a7fec43f1f8312ec3954f71805211cc7b84fbb8016001c0d147f987824a04373476987ae1da43fc87fc9f470bcc83a4f6fa09a276a734c3bb23351dee1db877a82d30f6c0b445e188ce1782701c46d23cd37be0c78f6e9a6b161c7e04cef878a488a0e4c3df2611010e0e4804280af118402b43b187560ec2325c6570c95123e2478fba853f0ef414f4c9fa3ca462a080c0510201304676b904096470ea48bd477b86d21dea58ac3cb25552c0e1de9264911f0dcc81c48798782469a11ac5f9046921c69a586f290d70f5c8c0441f8416107c7e94863a34642f23d9c5070a711dc61ea85990b3a139c3b887b3072e453a42ecb0510b3086410d92b490af033415b428f871a0a3a064c3cd0191100610c8b1d04360ecc1e3885685a305dc63942b585a234d410a82d1193e085c1d0821910ba0f8c1f08401033a0acc42c8297056a494c26684cb182233bc685930d1fea13cc40f485d87de216c16883a119923a3c93d82f690b7062442e42d18dde0b4242cc219042a033415942d1999e177c2ed82d10cd502ce01680b30561215627e88518b2a16f213bc5db0ba6085c10a809d10a209dc97185bc90a3176c2e98217042a02742ca8be4906f176c2e9923d26f24a42409c36905f60c723afcb0315fa0b0458a46a188663efa331c1c926e10fe61e8875e866b00648b7431b86fe37ba147c21b042a4782107c4fb1f1106261078879051e419442d83d3160207a40c4883706f60eec2ed80131ffa161c28185af0636218c78a85850c6e15a435584a48637003400e84331ae639a419a815e851f083c43c8189106e0dec1dd885107ae3ff42c385030d42438c3c38e9707ae43fc78e816b10b61afc2b6420f831220dc1dd820f23322142107c31b07e207a40c488370afa0dec1dd88130bbe176c2e982170bc6086c107828f10aa196c9b783f70f0e1e243c687771d3a1fa489386e310e21a3434883f9102e21ac2788b230cee19ec1ce8281050a1974331863720723e8c79b802f1ac10fe61f885df0bb640dc9618fd304163d8442b915f10d603640b588630d56199427691f6841f0c6c0c488370ba6178c35188590d2a223c41b83bb224e1b8c329864f10e215f41bd8813041e0fe46e0878b0d561ab435887011f0e1f5c36f87950c6e19cc2148863005e10cc70e431b87e207a40c488370afa0dec1dd8813041e0e6c1cc83d510ae40dc40b83fd0f12231474e886b1646216434a831b24ca370418e86e3006217c435686b10c9e49a2591c4f1031220dc1bd83fd0f1a1fa43c48e9d0ec60eec40985db0ba6083c2f1821b061a0a3c42a936f0fa61b8c33d8677244200b434686910c66197c87682268d4316dc4354189a536216c1e983711ffa1a8497586a10a0616240c4929b10b60dc42e985e31c061a8c42c8695164614dc8d2c5af097616f2701c8510d42162494d885b02aa140c1b883d30776176c00991a50b3243fc0b5937e8d434a6c42d83710312176c2f186c110f21acc701821504361a840aa935f0671380e2e985e30d46216434a8e0283134a6c42d83bb0bb6174c2f1818910f21b0435992270f0e3a5c8a3885116024d7c35188590d2a34da9afc3c926be4dbc69653658b621a4c2ba91ca9e5b) (ReplayFast.packedGroup 6 0xc4023802b009a015c2568d0f199a33cc5b1802901024b5c99c8bef00d63f9a02bc4f7008d013e0278ee90aba31c2026cccd006234940268d2d061e011c01881011a49013602380311a4a05ec1318ca102fa34cc12b8cb7009a00c4692802b19e6011c1298d370d9e17cc68d8c530926340402b9121182a045c7bf84dc84a700ac67986011d620a5c7fa417d80623494023867102f7343c080c4a3244501fe0188d250c2201fa023c0311a4a00ac679804716c600a48088ccd0eaa1c5c0238b63005633cc0188d250bd6040468d86cf0daa34dc6708d3b2222102409f901902f606a4629833104aa0e447f68cb6827f01442e241019a761c5c0188d250c6604fc680817d1a6619c4080417d805633cc0238b63005200c46928fa5182a4b7c080413f8f3e1c5c0158cf3008e2d8c01480532212020427881018b72343a023cccd008e095c65b4047808e039665082631999011e0188d25199a011c680807d0eaa09ac83a8ce11a363e0c095407d805633cc01a803120223492026c02b19e600d401890f11a49011e666802b19e600d40188d250bd609ac67080470f3e1e8c791875d044e0db47a74047999a00c46928047023e0392023c7f70a8200c46928ccd005633cc83a8d1b04d6338401a804720221d52023c0311a4a3d3c7c1834518e2010e0e791d48063010c0188ce104da3332018d0ed005633cc02380311e4e32dc028802b19e6011c3f78c5306ce00a403a90ef25ba020c0408d1b18e206a40968f6b1a02013468793390e6a00348ff8fb50a821e7c3fb404d805633cc2fb84a1009a089c805830d1a6e3b1c29986a6809b1d3c7928b1e808f00ac679847308de0abc68d4031a2f61c5a015c0311a4a00ac021cb6304de3332018c02b24422d8a015c02b194200c47b28d24805700ac0188d250f2e346c0218d01090e403c65b900d18e206cc023813f1e3d011e01380472336343a023c02b006234940218d01201e32dc6668051090e212469b80270f2e346c23c80830e2e3c8c8058f748087010c65b80311e4e3492021c02b006234942fe80451636010c687849909763d2c21f4043804e00ac0188d250f2e346c341861b18e2171c60a80670f3100c6018804d196d00c6018845500561844023807d0e2e1c54791825b0866040424b84830992131c68d8d0117de34b47d4822518e2010c6504101808e04042f68ca08203343c03e87151d861fac15f87171e46011c03a8027089a48f466682970ce634ec6968409099a048417b407d80a200c422a8075005601f465080272592020c0d48101092e346c0d98c71025a011421984c90fb63ce2080cd0f247a4ce203ec5ed008f00c422a802b19c23fbc6668ca1008e01f45f782ab05c6479a023c02b0e2a3b0c7c186d118e234dc09682e31d1e011a03ec02300a2115496b90ef1a1e125c68d404d999a00c40268d3304aa338436a8d1b092e343c33991131a5901360268d1b0daa4782026c04d006300ac4248d370da2338401588491a6e01f401580451636075c298907d1a5a0c3c0188131202501f63678d1a80630114298932702c20ca426481f4805700c4670802b1a4a479c0be81011a0200c4670807d005634946298f3b0a5e2d8c305846925b64434650417d820234040188ce100fa00ac6928c5308aa127424b8b631a1e014c96d871504b61fc436884d91a6e34ec699800324c904060188ce100fa00ac692848502023284305852f23cd04ae9698c70820301f40188ce10056349408091f716c50406080803119c200ac692812b196e0a747f7412b80fa121478641018062338403e8ccd00563494629860f0c2218346808cb71a66121412990170fba095c1678ca118e215045b18edd0eae013c0d5812b068a05f2018cccd005634948888ccd00621712026c497234d00c662985ed1942122c7e38b6300a20134004800700822fbc0188d370a1a1d1c3a78ec30e3209049648fad057e041407e8c14806301340208bef0bda32842458fc716c6014403e8c53163600c496b93251a1e4cac638403180fa14bc0158d2518a600c438b8f23089a089414b8f731a5901362f68ca1005634942458fc716c60144629803100fa2c640268bef1fca34dc303852f087e121424b8d011a1e401c2e3810125ad3f960288c5300fa14343a7871925ae0abe68785b91a7501362f68ca1005634942458fc716c601446668c531fca34dc28687470e9e3b0c38c824125920afc0828d3b08120abc696867300993f960158d2518a600c403e86070a5e10fc26484851a1e340491e85c718293f1e1358ccc891717b46508ccd053a09ac5b1429d88aa00ac692823b00fa3334028846908f63404687829d0012001c020848b17de3f1c3a38ec304820afc8009306853b131c6968fe5053a13245f74fe5898e34b40158d2518a600c403e8b1b089a1d1c7618241057e3f943368d329fcb189c33585cd1ff917b61308ccc861f19cc687407d999a42cc67086fd0056349466690b319c2444468d807d16c6314c0128b190bda480465b80511fca0c3c38b871502d63c8c76181dd044e090c18683450722102469d5201999a42cc8f0c25519c1469e3388d0ea22318442e250b3805642cc69246fd84c232822e2c255196d039608b8d0f00ae305203ec07d1a3501fe7868cb680fb333401590751a4901a616c9110809b1324687402b999a)) (q (ReplayFast.packedGroup 6 0x107420d8693207a169a290c41d083205c42a6450d8a42166c29144a38696442a250c37726ed12767b789d0891712ec7d78f2e890f106c20e8780890b0f9c7e1448386e20dcc1b689a6889b0504171442f80ba11647c08f79085d107e17390248813065c1054407861a1a543528cde880b151c2a18c7e88070ea43c8440198fe32142a18c82801b003443843f9801a107a1ccc00d2681003e006800e86d300343214339801a4d2a19ac00d26a10cc6006934486530034739430f801a4d22171c00d0e410ad6006929e8557003498b42a7801a45fa13bc00d1629086e00692ae8037003400d4219801a467a0cbc00d032d06160068184842f00348ad4215801a1dca0c4c00d182103de00680f682b300348ac4101801a44c2079c00d21ed039600690d48193003477b40b9801a056200fc00d0171007600685e4802b003400f401380b23e2a006c189001a00542ed85d3042e0854009827724da198c1ff83a123620a9c7818be4802706240068101002a2c047bf83cb002620dc796835501e5004e2e985e30312003400a8b0107961a8c7bf8fd303ce176c10b8013003a0854651845509ee16f402382ab0d52143c0f888bd1f1e36146a18d57163e3ba43ca8fd11b29003610d84fb0312086c065818901ca086c00a85bd0ba6177c10c82150192196c006801d03e21f6c29884d68437005410d925318062204417881b01ce207a10dc01521b103960c4821b002a176c2e982170bc60854747926d01ca0e1c35182b5117a174c2ef865b002a176c00680131b764dec17190a909ee00bc31e843f1e2a36dc6c2845b1b290b8e10b80151aae176c009801d0bc6069c3608c7b069636fa15ac591217a053c03e421b802a333a0c4c0150312216a0cec6b3005506260ce83c510b903ce1f8801501e6177c2ed85e3106e19ac1c892ed0ded006608b8fd2802b005417a801882fb4d3c5ff401982fa233c00a85df0bb6006444490370cd622bc33282f31a51006619481f902fa233c2ef85db0026006433588af02063aea0bec30f056a0b8c1878189077605f41eb83fb0f0e3a5c8948015066216dc62f8f1d03fe05ac1778217043622b445983eb22290cc600a88e1041e032c9b0432d9e3a3a64741432985de0052171cb0105c60f3442d42e38bbe0c3c2e9865b002a003400e818905c63f4a187c0150bbe174c0c48ed71d1e0c3c32d85d3001a13ec83590ab259a0aac21f430fa17a164408e85bc85c7046c08a85bd03e21f6c29892cc82fb00540c48e8f077621f432a837b0196003400e81f10fb604e40ad840502fa220a15ac01503123a3c41e8655056a0b3e1e5927a856b0eec0c4884126d20ddc58182af830e42b415142ab801a0074354859502c90a3e32a8ea084a70ff47708b0283f73a0c0b781fa82f7038475b412b87923f5a08fc7370f160ff203ec53f099216f200ac12b05ce05ec0c4811f00fa22bc2ef85db0ba6178c1478253066a222400a80df2549094e12988ae853b10942d7428f823e22bc15a82538cca233a0bdce8f025504fe1f786f4825704ac08f82f7027e05ec2e9800d0432004c2f1801907de461c44a86a326d60ddc129828f114e036c1cc83d307ae417444c887d1d5a20f2147c5db0ba6004c7b08ea5113e18f478a88ab0c6e40c4451425386ee0eec2ed85d3027206d482688a71ec2227c31e86371a4506d6405880f0eea1c44847418786ee0eec0becee51e8a0e644e1417b8ba6047c09585e30432006417b83ef002600348c386a30bb619542ef865b1a5622f47b088b90c7a18dc68f413f8256047c17b85d30bbe196c44d86550ba6003410c80130bc600641f791870d464bd445a412b90b6047e08f83c5078e101c2e985df0cb64dbc697411f90b2177c2e9811f16260bc432d411f83d2047c32a82f110f9047e17683e500fa047c2f185d30bbe07e42ed801501be2bf442c411f8df2100203ec07d023e209c201812a823f01f41b3811f07a60f541eb8825103e206c7e98f7f05a60d54128411f87760fdc3c48e9d03123a3c40e865524d616c4418914902f501f608f8827027e05f40c3807d0caa20747478816830f0f5c580881a82fb086c10a8339102e079c0ad883107f245e20bdc82124de3a3c40e413f843200641d08013001a047c09f817b230e208440e865505ee174c2ef865b104e086c66d807d06d20dd41eb8825102a061c40d417b8312209a09fc11f104e0f340c4411f823e101c095c5df0ba60bc432d881d0caa2c4c42c411f823e0f0c81f411f8bbe174c178865b103a19542e985e30d464dcc7404101878e079c42c40e587960a3a03fc37712ad01f6772882080af140c2c3856c809f08bc8f8404d836a06c45ac40478b1616f2018c27b007609d2015c0311a4a00ac679804708ea2d8c072804d19c2011c22a802b19e600c4692846d1a1e116c680807f08ea2d8c03284711a363334786811f196e3e6c62987570e8e3b0c7fc812a809b00c4692802b19e6011c23a8fc716c5011e0158cf3006234940268b63005243cc018802b009a011c02b84b3095a343c6798b630052349496f8c1500d601f40288cb70c5e013a03ec031008e00ac0268057095a12cc5b1807d19c233cc692832d18e215740148d0f25be305404192d7035206dc5f791ff20c901f60268b630062015c666813f1a1e34943388d3302021c5c03e86fc8203) (ReplayFast.packedGroup 6 0x1fe21fcc3f107f115ce85580cb24660504299435f87e21afc1af454b8a16064c0a28f00831706040c582e28a674cfc290c0ef01d6005228ec1851efd14361f48ea689df03bc8664487883a3f4a240c0b903e1107607787ee883700f483e441982d63dfa20bc13d0a19056e20d815b082e211427785330a22106420e81e510be222c76b881f116e1a6c3528b2a883b13bc2d8815b0902235429988cb0ae610744458f7f02d6169c243441d89de12040ad88d50a66232c2b985c4882f056c42f854b09de12040ad88d50a66232c2b98417083a1064290888b1efe05ac2d8851d0f6e1ec42a685a78b6623422a5c4ef02b604e409e8feb116d1486277848102b6148446a44ef82b614cc20d88cb0902235427788450af6217c4699149116e18dc81c8e8f113913be0ad841b10be234c24088d50a66232c77e8ed70b22227445b85bd09d615e42778b031d3a1e9a20dc5a709021bfc9a386f90cba1aac2e085bf09d615c4436887b083a106420d85b309c21f142a545a7890214cc2d386f920e2165c2df45a78df216fc84c85239e1e3b540f384bf0a51120624084eb21321a0a277c41708321d5a240c4ef0f7a1eac29186830902177c2b88533082e106484a87571055148e27787bd0f56177c2b88533082e10643ab886489df177c2c3857109de169c43944ef89021a0c2ef858709de425441944ef8d063c3c09c85df0ae2105c20e85b10a3912062ef85870a66120446e852309de237a291c5df0b0e14cc24088dd0ae21634426807b0d0621cc76a80b10e4d120629185df0b1a15c4299883910ca178c24087a70f72169e20b841d0b4d178e299852310ca13bc43645238d063c3c09c8e8f061e177c2c68571082e10742d8851d0f7a0ab43d5880b0f02178c3c8848103ca148a2f1c5b10a6622340f285e311b11e0629991fb09e62282341c68302b614cc46584ed11a11a0e0ad88d102b61a0c44585df0a66232c1f8881f1efe157c7c38637102d1a0e0ad85df0ae216344228533119616dc20c841b0f961e9474b87af1e3a1384461865d2391178e20e84190836178a2efc15b1ff6177c341888a8bbf056c2998ffb0bbd1a0e7fd815b0a66232c2de84eb0c6e1e042c2857f108a234c6f788c307b613ec468868310511e4641d858509011e0e25b801c8f03105c20c87808bbf232c31b83f1103e4bac41285851089121e20e8419090d143634c850c82b7056c2b885bd09f6177c40c815b0ae216f42ef878309d621b43cc88528f07056c2ef87830f2215e42bf86370a66105c20c83f1103e433c4728ce519f610e441047838f22161441c45df82b615c42de84eb0f2216142bf86371d1e1e0c2ef883f1086195474f8b028bbf056c2b885bd09f61e442bc857f2466177c1f890cf054e218c47245df8bbe1fc441988910f92237a2efc89311c61f2441a415b903a1eb440e88090bbe20540b58e8f02b60ddc3b4881a903b1e4431b853307e2207c40e4825882e10647208e07104717f4410d0f50c79205e20b84190b72381440b8e34903f3f4c7d29296903b105c20c8cf919ca33ec40bd0f5004120263c8863710a63a3c40448159efe20543d6c85307761e443d6886c902b1e4431b8f7f1d1e20242ef815b06ce0dec1bb8783117e210c2c8936c8f073b5c8a4884c82b7177c1dd83d71d1e1e4431b84170832205434a88170dba1aac871878d0f561fa423f84f31036195433a865d0dee0e8493d83ff0f06056c411481b912e452445448179d1e1e443fd87ff0f561c443e590af114920561dd863720ce1b7a404c87f0bbe22448a4888516060ddc81647f1a08242f23f7c0eb017242aa3c8c53310ca3a3c45087eb0f2216448a488bb1db6094a3c8c5330fd615c43c847eba18216f23e5c417083218dc276847e8f5b0f5c20b84190c6e13b423f914f0f5903260648015087614e23e4c4ef0f311e8e7d2856e8f330f5c34140cf8c560d0a05ec3cd1d1a02f41ff80cf06691a0e07086828903105c20c807b09011e462ef88dc8f07177c4194727882e106408984810f521c9a3c0cce91a26200c67c4773807a019405147578c6e11fa3a2c3cd1d1a02f41ff80cf07e20cc2299c4f70a651cd61bb92808e430f34746839907fd1b56136826b096514ce2de85710b16163c2ca86d50bbe1b54299841d08322244439884d11ca0fc41bd8f7f23ca05ac1fe87870f121ec474e854d0b323acc10a88be87030bfc1c090a28dfb0dc493c4487890e1f042a6460f8d16183c37346d589ee426442f853309ee426444585bd008e15c42c785951fa63dfc46a88d3108a4bfc45b83cb1fd60e640fa432f8d260cba351c58f0b7d1a0e20c841b0b6e3c4410045218b6a079420e841b0aee4d5c290466382b63a92321c37b2629183e32691828a431f04290460186f649e22f9c3d70776080474b837b101114ce2998f028bdb1e0c90145eb8d7e15ba2f2c4f7008d178e2db80e120461f2a291c5230b6e212a2efc417083a176e34985b1065e449a299c1e50ae2162c2c785950a66213c42685c58b6a148e2d885228a67162c2c785330f7217142b885b50a421f243a291290bb6174c46945db83ca107420d93568ba713dc84c45c58ae2105c20e88e50b4f1a4c2d8851a8a67163c2c585710f8214cc2cc85210b622392299c58f0b1614cc2db85b511c514ce3e0857103ca14844728523882e))) (q (q (ReplayFast.packedGroup 6 0x26544b98189135e1cd41a8412b934609140958984848b2ffc3c483d507e206fc4ca828112e6479410a89af0caa0a7a0dfce8f12e504ae0be89c880f304ac03c82770f4e06fc89587871d2e09144ee83d70a590916315912b0f0e3a5c3c48e9d0ec60fbc1228287058a0cb458191af148d0cb65818ace858b079c1e5915d05fe0ecc058827f0fa50a1e32a926b0b622bd431680e114c50916315912b0f123a7432a842d0d1649ac2d885990f161c043c687e90f0e3a5c122837b058a197412886ab1ea645d432d832d050e458c41b84f70b1e460a196cae3065a298a316c3bb0caa49ac82185991d36298a315c3bb14660f5c1fd87871d2e458c54841bf825601e40df82768c231a2c21642018b6249aa0dfc7a7040206fc511912b0f121e3474e87e90caa13c4935867b0cee16c4318865d144a04fc1288637005e287c219858f0c5506fe3d382010f0a3dfc0b58611032203440f8813906f60ff43c58737038206fc2b8807b0fd518467bf878503d206241f683f3193e068c1bd8391025a07c42628f0884030eec548837b07fa1e243c68e9d0e52410c54984211ec20364100412b84ee01e40958e8f0c220f5c4ee46118f4e0eec1fd87871d2e14b64ee91631445139e1a5802a858b091477c86770b3213c4143ca61065a2b82095c28b0f4e07a4747828707a628440959243083e197406c8a0706f61f2c9bb8a1f1ec22892143ce8f03d20a2c3d383bb07f61e1c3d782e7050e04ac162859d0b32288c27892430cba139c06c841e858b0eec1fd87891d3a205a143c28b0c5a0eec1fd878d0fd23a3c14385b11446289427882c50cba19e43188637143e13dc2c786a0858b2844145862d03d20fbc8af864b12b61aac8ba823b230a1dec503428787760fec3c48e9d1d1e0a2c77c864d102e08ac748424587ae1b92100c2c5151901e603c82770f4e14b4414824514de28f497e87fd0f0e166474b830f040109161f982f70f4e03fc414828709ee091407184f1183914b6308852d13f5184603c87a70a5a288c307c82b13d914b61f881e91fa63dfc8b791a3015a3d6489d81f11ec214a42969321103e108c3f542c580f6473203cc07904ed0a1e5ff878d0e520a1c0be866510650a1e5798a61022201ec8e7424589ee2ffc3c48e9d077629841bd9279237a2bd42cc858f0c1d01e6747807913f5044627984f115e501e63d382971d1e01e205ac7c9087d01e61ea83bb144621dc071866509e22ffc3b88ea10f0e1e348fa864f0ca63aac39487e9058a0b1c088810f0cf20a1c03c8611016a1c7434687d682b7056c122468f82b61a3a3e6c15b0f991f660ad87d88b93056c2e447d782b61f5a002c15b000920a61eb83d514790d461e08b03208620a213bc277137e148c4b9427784ee0d44418483987061a5c1d18f40906f29742c288358c6e1b72419ca3d14ba298407187ca86a31e9c41a89dd144616dc07084f107ca1bfc37c93470cba18943558e9513da0f1441b8cef05d20a2c1b38833143e13dc59783511de520ce2c286370dba1fcc74b8697106520de3d38a2313ba038407f82f118491f2e27987ca906b44e4967806701b20f8c37f86f9268e426432e84eb14463a544f683c51936103c7f4835522d520ce78e8a10906309dc50c47cb80f618dc82442778a4609da396c1b318e50c3e06f80e1156d09de13b830f0e5a193432a8827150d1cb63d3827714ae0c3c57684f101c216dc39688310b1e2bbc2d886930dc220144068e970e52458c0fe83931d1e2a1c74a91910cba06c43e5825090631e9c13b8a5715da3c0c396462b895218ac7df472d89e22ba403d86370cf61cb48c847218bf22082386ccf50b7233a2187c7a7155a295c1ee80df15da317c2db91c309e219943a0901d01621c343f4807b09ce19dc57484b50c9a13dc269427790621e9c1878aed09e210841f6820b0e422a1c1e0878501ea09dc56280d91d2a19748af86ab10661a54581907910162bbc3808f610db616145744833861e0dcc1bc8ad9158a20261e5880890630c3c55687a7061e1d14417ca8715da20ae33280e31e910a7e74e926b053e10b21fac3bb07aa0fd43c487fd0caa0a0489b829f8b3e0a7a414c9af2292272a413c28b05ce454a412c3d5050244f4857481d82b2457a40dd1771d5120661b791708dcb0f4c527460f8c1e1b9240bceb3140d2056349905a80ff1a5403f45239e1e3b540f393470df242642df84bf0a46427c2d742af8caa2c0c34a82ae901307d41ff803f0ff30fa420480a71d4d1f2e35590788f93002c28747a78f92247c486830f12aa0fc43d38f7f1fa6479447d8721125e1f2c07a8277128a0dd412947ef9d3a2c0a3e5c7c9123e0c3c4aa8f7f1fa61c8449783f123ca24ec5ff87891d3a085458189448f931f24747890c8f9324bc3e4895507ae24343fe85b112c249bc8a489448f93243449786551daa1be484c84cb1a5d1f161eb92a118bd1ef607f8c168f6f051c6b947ab81620a823d3c7a712763ab44a683d306e21eac1dd870b0f1a1fa43f5895f0f5b18dc2768e868f57164493c89608f4f0a9c919890c8f4b18dc74347998c563ba4229879180d608223c7c5211d4d1e061f586b90ded1d5e284878e8e4f16dc07391968d0719941ee90a48bc7026488f808f0029177e1db922681a302fc06880148b8b082482a806b015a03dc07e45a78caa) (ReplayFast.packedGroup 6 0x1ff453a4a4f8272450251ec65d1ea1258691990ab24f605041d191ef12c104ce0f483f11e6e3e1c7e981331efd289634a86db0fe61fd43d88e9d242528461ee906085330bec1de87890532231492249c391b61df492849ad87620b7214cc7870f121dfc74e8298934b3e342e58eb086230efc1884961802a03b490845ed8b6217b23c1c4d709a610e43c1493390be24ca4afc00b000e069a4adc11b1fa504ce324813290bf256c42f88b492b711ac23b84791735255668a8b5d0372313a4a6c0671e4244624a2cc4b187e06cc5a2493b976e4a3c2328ba692674af45da47538ea609e2004c0092205023604b808d00290fe60ae83f8822b04547e9492f8a8615240e0491f87464d6a0a1c305028641a2486c83b056923ee15a88de91cb13e494948e3813a3b42215c09f09f2048a1cac395085520661e98818906b15e441a48e19fe61e0246fc4d709a610ec46ec4b900290d861c38360912b39a40ff43af8c6e13b433d430387722252170c3af06060b8234bc69718bd236605890b085570274179824b070e091c86f9243106218ec15548d59f1a1bda044c0890029234e1f8922a91a30ddc385475786721d5a431c863133e03844bb451f8a02147a2f6c5010bd902e628185870f0a108407a8771017246cc24048cfa2962032465c37112ad230e2d990ba917f0ddc4d54895a12643f444a48bd8dea1bcc7f98625221e1b042ab90da82b305647ad48bb81f64b2a45cc3cb1fd6051417181f4916f056437b46c980561c3c68c86c91a4522d670b8e5308e62eda459cf1506864a0a457d2a710ce4d32291c6f9268e079c76a85230b7e426425f90c285a3068416848ad83ce0f3404246979d322252286c2f10d2d0406241839118c5030e277850d01d6040424080b90746030c171819720d122ae1e4914c915302c424048a785ea1a5a452c6251035228e1d783a50679153e0b986b30a9d228604f8128913f0e24766489b848e09e23b9c0ed01e20052374d02b1d6508de14086e882b71a7c0ae823680b301640ad405b80b6226a2adc55d0ab50c961e48324882f160c20b440987d210222bbc57725fd12262448772883f0a2c20f431b87ce0c6a151c3b9054522761eb90fe82b718640ad489b8c363f2a44cc3732631225e2318ed881cb0394105489587721c2a2a5c6950d2626b20abc54b02ae030c05b852101ca08220abc54b0a660f2c0ab81f69113472435f88888ad318842b44893900e39ba448c3df256d223604d888b886e12b2444c2d906c122163498a448bd7063c2f548838bf248a2440d1a90a6d21f6281887f10fa028a43fc03d007214e243ec06100ca415243dc27b21ea20c243bcf0d1062188413d483184f620c4139487389920ada438c6eb0add06ee8068568834b06945a28b5103762d62436d1a90ad114669798d190a3233a2097c1eb025d21960718a5e90c7037c07189808c0b0ae430282b290bf11f42388b969097212c693485d81fe302c422c85d108a294a42ec0e101c628da41ec83d1f0d216e1e983d5126521660a48d72909b1bac42647b78d3e1eda429c5030ad201bc7b6484f8c4215ba426c64b0671212e22d8d02908b037c55448438ada15a40c68fb8908310ec06984d6907f316428c8d7c906317fc31e455b8ab620c241ec55f1efd20ee0f59204851b00f402281dc81830a3406080148e631cc448540858516021241bd27711e520ce1bd9274894718642fb84a29063457c7d28208905f120c1c88cd4890720c4241882e9063120c1bd8377134920be4d88379157520b634a869315850c961d783249053196432b801c851b0a3400a481789a24494269451f8d26147a3e5d0cb1c064be470247c99b9e2e4c22e8ddc8f6f10e429b428d851a20423d2cf0d1f4a256a39ac18d0e691a2603286888ef70eac8f2828c8ee30fb4753820b032603da39ac18300291c760c1814103bd0dae1b593748dcb40bc7b646a18022001c0b2464f8b6e193a329c37b06ee26ba13bc63725e10016002875a8443087c11082768c9f0ee4778462d848e4a72315c76f15d9183e28387b68a5b19947a841538d0a04d42874111a49a044a03cc11102a601e4162c2ed0df24982122c5cf1f9107ee2dc84d682a704440fd80790f4e1be485385bf01fe09142c882c502a50abe2ca8f0283f707ec08841538d4a30f2088c07902221e9c0a9860f0a5a3a3c76b83bb0c560f5c5238a3306ee0aba315c3bb07f618ac3c3926f1d2e2b3c8b18a468c1f286476b8ac51d1e2a1c32a8b03101a1fa457684f10cf618dc57485950fd5054e30783bb054e3ab49198a23142213c41e9837107ee1e243c6878b1d3a1fa43809127144a164421d81530fd614fc31b868b0cf246dc36c460f854e48cc50c452d8776288c77689dc861f16442de41bf8742468a088c30f00f206fc3d389fb17fe1e243c68e9d0fd2449c51285911ec21fac08887a514450d461b8870a865b46dc33c430f80f23b5c3d38e8f05ee0c3c0f990bd0742468c07f824518050c3e3528ccb058b1a543498ad0853f10dc26b4287a4660a9a13bc0050f9909161878a3d01c629820fdc3e300f2468c76a81fb078a20b41f191a31daa0bc40fdc7a71446183c4fd41bf8f4e2ab450c8e8f105d06262eb85dd25dd04ae1eb81fa80f301e413b87a7077604ac0c4898507ae0fec3c38e9722c627220c4c1e9037e)) (q (ReplayFast.packedGroup 6 0xa6485e80b103e60ed477e859101260afc34a81130c0a292444386551a7a0bec1b686b316060e6c1418805101620343bb87750fd20d3c1a6909702f205d418c8241043e0012089c5b502260db409dc6b302ee28942bc87ea822729ec32a8b03101a1fa433d86370fd50446143809281bb438c44e878d02d61ca408840db8532037404980db02763a3c34a8377050e293451883d3022504ee0498a6f1942449c09c880d03e20ffc3b280b1079a42441438a2a81b70f5c06d8e8f20de29fc77240db87ae036a06ec299105a024c06e813b050e295209dc3bf0126410c405870116560a1c52440dd81ba2b5c74788db150a1fbc3bc40dd877e024c65085750b62410c4e18139027620344a388c103e21d9474780b114f634f432a828505060a8418987070d561ab4358825104422b5432e80dd1e910a6614c832306ee0e1c20343238d2a0c8c2df859124cd0c8e14c86950d4a3a3c191865501260f9c756854103ce447c1238387248e143c2d7876107460e941ae91ef0dd64d9a3b0c1f5098a34aa2f6c5b503ca17b2191ca85194204e419183fe8a3f110c72842998b22050c14c90bc86470e8c1d2809307ce3ab42a081e7223e091c1c3924706ba47bc28786eb26ce16ba14cc3871d6a0342089c3bf07ee255c2cf82988127148c04983230a823b5c54a8931022628d47478a9914c90c8e291854102263b5c04983230a3e1d841dd8c85145220ac521476187763b5c1e68efd07fe04e46428a45037f15d40df91268a3f0c8c76b80931d1e29c44158ac086473b5c0498913127a3a3c49182f70caa0c8c85e86a50ea203fc6298c228647244c05890bf0ec23aac341894084ef15d40dfc3230a3d06260f881bf07fd024e2a0809302273dfc0bf83f11fa6079c8d1916f217a02b42d7909d0312143a049c0930b2242f405887671dfa044c1bb8277144e1eae32a82a3160509de1bb8695077e1c2c3c587eb03ff1c042bc91c08127044c3b382af06ee1a540498a3b14b621742bc827681270ddc34a80db224e15d41ea880b012628e2089c7ab0ece0f5c2da83bf146e053c2c890bd0b7a02c427583fb0f0e1e3474b872903fe2d140894a378f561d9c1eb85b5077e036c8de926f1d1e29b23d5c7ab0ece24441ea80db24de247477e890e8f571d9c3d585911dfa0fcc17b87eb0af2330a3d5c767055e0f5c34a837701b625642bc86370dbe1c0449c878b10b9036e1bb80da8ecf1d9c3d58a37226a3c3c6518a3a8f57148c3b38c2105ee299c32a8b03100a20343bb87e911b62a7c1c387ab1556053c2c88e890b7a2a9c27591aa8f572c0c40687650caa1a54186851119421a9409c8d7503e20c4c3d54c219dfa32dc55547678a4630843b38ccd145a20ac5294ccd879a3bf41ff8ca314a93086291876701be0c34666814f0b223bf485e85bd05ee3d843f584c901fe14fc60f8c1910c211c46104ccd8ece037c186882d0d4a3a3c17b906c996f0f341ff8ca3827232823b3c7670a4624d23b3c523077e328c4a98efd217a249c05882810ece2c0a651c5b11d66328440681390eca07c41ff80b1079a249c14087d2994314042ba9084993715d428f4c858b6a46f2625c6551895320e8bb8c7f879208ac125882923e131ee287923e8d2f27744fd8a230d2e27b2432c865123931c647e8c71139d20461d288108e1f1c3c0154c7181c6276262ccaf50f79314e07380df128121964328a3a98973a3c4934c3f8ede2b3a09bc735026e005261ec76f15a9307609e8a1681df3f4c08a80eb01de1202471c18f11c506160c29118982b1bac2b648438dd6210a049c7012381007e00f809305e604a25a2c07520e503265a280c890cf009c433454f8afa153a28fc5b10a3d23462d8907a830f1a540c3485f8ae2217a3abc5cf0ead21761db88d08f3b041442e41b5876e06d224bc4971ff9100e375879d1a59093e201824e982335046d549c38d320db44e1489b87a649ba242c387113506060da904c81e302741778387223e091c07888310cd212120a1c1810285121635e8484941f4134507420385f60db41014c0391b61df45974b4583da2d125f7c3eb06c92f960b381eb1f5d2d8e8d48538968b16bc25c80c8965f0db4359883496571a641b692508617457c7f9830a915f19fc9394859815e03c2147c3c1051d1c1e38392ba8c0b273489a8a2c85d72c1489142e18d26285a15cc525224508ce0e78f7e810b0fbc77383c905d608cc582808484670f2414582eb019a02bc11982b90c0a0b8400a40ed8a0e2162057c29101da12e405d80ae81e313e40468127025203c415a42e181e20b82433c05122d208f22f0c68122350aee7c782ba8ba34a9c45788670bc2174258dc4631c8108c611891d0963331540db8b648c7318e431d801c962b3eec7bf489f8786227a119c2eb05160f241194b0180de1e6257ec29110210866281921c83ef08640fb4af590c6406a448c3c311212bce74789d483df19d40f786d694ff195453f408981260222571c125209e04a254cc86b0f0e3a5c8d78a988a1b211449a43c5878a1432570c5d7244917263ae85c8806309ec0188ffe95b3482496547998f323f548af42959fa60fc414a86491d16457a19ec389067929be1b88a6e82670f3c0994ac3812a04a214fc4f901de148415a829e957706447e7435f86fe0d7a537c6b326c9298e2a48d0294c3) (ReplayFast.packedGroup 6 0xbb41a78523070e03fc32a86ff134a30ec48089cf01c227da1c3c1e9259e44e41f1916f015a44fc122829d0b7d0d3e37c82ed0a46426c2df85710b22163c4b389ef13ea18dc81c434d889e0c8e2e5920c86271664831430ba0561b8217dccdb16ba06dc62742b187763bea155c49f007a10fa150cd130a8a33ea0c5c6ab268d050e27d88fa816f42f40a781430b2202dc0c5808903b90a6e93e8ec6852b12b42dc84ae85072c64671422181ea1022101cb65035631520f7c19709fd04de5b2872d1a390436173925a811b3b5c03940838d764712040c0eb160207a44708191032e143c046829f111616bc322863880b70fbc379400196a2324c0138ca704f2186c02d8cd10002020c602813701021bea041cc9316a2080c06c861b004e2c1c23188d70df61f7c3d0879f021a0f647918be3099a336c2f882b1044e0a0414d82fb0cde0e7a000cb511926329c139827900b6334430d80270102000409b8c05010607bc1698cd509b2337209bc5c7020e33542648be2810309e45a88c93194e016c668845508c604dc66a40018c362d440298c93004e2c1c04087170e2a3c8c76182411e9e0afc1ec800103de335426c8cdd1fb2336c2f882b1044e3d4417d87030ed5000630d8b511926009c26f85c719ba33547ec84990001020e0828b5101fe020c5f1810d040733540f7c499026f131c0004083a3163e4202dc61b00a6009c22e8137180a2c7c3ca879b1d86096c38d82411e9e1fdc9648083057e0d142a081050352016c9278fa718c504de22e85f7004e0c9c22e861b00a61e543cd8ec304b61c6c120910901c64b22000cc9319b617c410884c917c64a2c11287470002337c2fe863d21ce187c66e802b0c7e19f4963400189922f8c5a8800108ce335c763852f24f900064248b5100a6186c11287471d86090415f874f0e32096c2f8910b068a00043a587f71f5a06a40d28c43020a15046028f7d1f61007e09b801f052e07bc5038f0713b904de00f8297026e07be75690371efe0a540bf83cf1fa60fc40f483b30d0e0c2a09bc01f03de0ddc9be82af1e0e275c24e821f026d07be9be8a050aea0abc50086370caa1a4c8fd8a6f101620344fe87010fd20fac0f741ff816241fa0e9c06b1fa9007e00f89ed012713ec04940f18a2e4c4c01540bf8b221faa00fc0bf01e23ab49be818d09f63dfc0bf800f1fa6007c290418d93d629bc4f140f1a6fa063427d80f0831b12744e689db101e29bc38889d310ba0aac4e740f18d2a0ddc1eb885102f215e431b80f10dbe27ac65a87f481e31a541bb83b70af218dc60186df0fea1ffc74e8711209a283c371885d0c9a27e40668fb301e105e693c8a1c826f07fc40540bf817e281a06ed0f51ebd02fe4f080bf13a23ab44fe8a6f26fa281205fc3bb26fa281434985b1208617b440584b5055a13ec28085750a36109c9804093813a3e8a039c00500f24bac00280790fe2001403c858d00e616fc91980930e3a02fc24a826f04be023c0688203002a07c40fa80ff0156071c1d0887105b902fe35287d0812748cc0e981f107fe023c05f83a3026d01ce0028079044201cc06c858d21523a3c04987eb01fe0fbc06e882d02f2063210fc695110906361dd86a50fa20d9c1fe87891d3a1a540c69043148906361fe87871d2e0f5c8cb91af0b32298206ec00500f2163403980ff07de1fac11086a5215203740bcd00321ea3d7c21140dd800a01e42c683128127001403c858d00e60abc06e82210d4a42a474787510fd6087c07f813907de05e480190f51ebe024c141857f03190a0e43a8bc8812724f4049836d128d05e63a886a5050605e40c6c91d125a3c1c4a141798afe18dc73740dd831e472435f87a280e7001403c858d246605e4101818d03c2088435285bf0fd642a474782a104ba09b403988030646330c2bf8ccb0d8a0d3406e8d8708e62e121a6c69514ee2b344158a9a86471a943a88daf1b0a11cc5c142a1800a01e42c6923302f2080c0c681e104421a942df87eb21523a3c150825505ee01cc189870f01bb0fbc0f386eb0ac20b9425f80dc86272d84691847d1a310a8666186a519961b3c66242998caa28aa143c2851126201c6fd86cd1cf90a163458793100e39c43698dfc8507253c49e89530c6e15fc34c8e6e8443053c2c4821fa46607740f880bf0e69080e0688015102207d20f9c93310be07cc45a846f1c4507ce23d92ac82f305040c181dc82eb2ac454b88d11541044e36886cf1ae1024e49e895311a2251a002ced70a46001474781131eba024a09dc5950b85024e7478093050e0014157817502f228a45218a410caa13c42bc8637075e110c3f287e71d3a1ea482186e308fe04ec52241798b6a05e443587870f1a3a5c3f491af235a2b1a0bcc17b14e905d60028923128224fc32a85790c6e13b41d784430fca1f9c74e87a920861b8c23f894302771a2c213814f0b2214fa089c093000a24f41438a3f0b6a3a3c53882af15822afc32a80e109e23d242bc83af088619743f182510f5e1ec4355922d09c504462d887fc81bb0e940fa40db81c2080a002c5230532036c0a785911dfa07cc85e85bd076a02c42758111000a044c06e813b0bbe1e2c3808b2f0fd504ee1bb87ab145503761bb85b501b9044e08989151136243a089c3770b6a0f5c09d869506ee44dc492400581b616442de811109d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22427d906b056a0c3c8d881cb05c6135c2688049096e482a171c60b087a208413c40c3892a030c0a5c14b0ae6284a0a5c49501863f4c0a5847f083a284a0a5c0c3092a13ec4dc90d31f122b4c573836b157e0b3c50940c386a202041ea8fd301b20fc48f28f7f092a030c1c0902911720eec85b870b0f0e3aac1ca817f02960b8c0f84395938214b44c7438186a225b41c080c301024bac1ea8a1d0b620e5434988cb15bd0e565378a0a87030d4427d830f12d9030e1a88ead21a611fc061896c86a306a41a8838101860eba1c0ca1b06a20dec04086651efe064486981a907aa3f4c06c83f123ca0eec38587871d5613ec23f82c71ea223ec13f817b0c9a22ac7728a0086a302041ea8fd301b20d4456d866506f60eec38587871d563d441b6ca7d2052282a1a8c3bb01020f547e980d907e247941a887870f123aac74e836d205222e41b7852d20861074545436f95122c0c563436d86a21e2474e87870eee3aac1ea8a1b2086199450e82c709f60e747c4888f143d052e007844d029614ca0abd04315250206040933282331bfc7cf934681031be404040e593ea40a4534408182ae039481b8f7f16020db40408aab15522ab41c58aa70c6e13b4221906b07163dfc7e983f103d213ec08c436d82ae3dfc5808fd307e203941c0903703d2268c4d0899f09f641ac7b0899d0c6e13b422181199c6a43d40108ec70c7a17e426b914507324922040d037023202041c5848713e904660ab808106f63dfc5808fd307e240dc0f4836d0dea3e1c8b085c10b7e3fcc31286c121b604641aa85250f910db681b815706da020424389fa86db055c040863706f63dfc58083f106da16f4243836f09da110c6e88e3521ea0084136827125710dbe81b89f686db18dc2c28fd307e216e408c842301ba344a0bac5b919f102060728157206e3dfc7e983f123ca0e0427d906b08fe020419b90ab13f1055e072903703d20fc47bf820f156a13ec83580470ab2157c55884b722be13b431b866b21ea341a072c499072a0e041b680e50a2211fa072c39509320db41c0903721a603944cc899d0afe0dc489386930c6e40aa072d0d3072a12641b68511070240dc07289f513e2160431b836f2429039681b83f121a61f547e980eb01ca3dfc0c9881f23ca055c1718483072207c409c8045007205d491790f5106218f44ad85f909ad0db627e804707e247947bf8381206e268c580837b0b060db489386930d56202c7c3809f055a1c0436f863113f60a5445c8427082e2a7224cc39509f63dfc7e983f123ca15042889037093241ac0408337215629bc4f84499870211fe2cb906a872b0e542888381075f0fa4753820b21a640dc27d906b0102165a1cac395206e0fc48f288b913e50e5681b8a9f152a0e0481b836b13350e0642a903707020e549be8ab0872b40dc46986f9072a0e0475682af154e29bc550439587024bac81b82af15650e069758ead206e0e5427d9099061e0e041d78aad154a101e1e986fc875f110c5548a6f15450e5699990371efe4bac5808ead0df24df41ca84ed15522a8c55b8a6f15690e5627d8cf687032ae42218ab486db1a4c2d891ca831b41e41ca87f282f705ec37c8499027627340bd86f9031a1a8c4f593470d560efc1b68381226641e44b2438193da0db40bd93470d5627ac2d8908b20663aca0c6c13b139a05ec37c83f1031a0d9c20783c313c20db609d89cd06f20db44b28ead13c506364f3817b268e1bfc31286f9027627341f8818d12ca3ab486790a7214227844f5869b22ea1a9431b863d1cfd06364f3817b0b0a063424a88fe831b279c0bd93470d561bfc32e86370dba49643fd417b827627344f2817b12ca063447f837b07fa1e343c587e90e020e044f3863723ba161432e91b50db90e064f2817b12ca0dec1fe87891d3a449c7b089ea831b04ec4e689e913ca40dc4ef817b12ca0dec99983810e161e243c68e9d0fd241ac3d689e72086163c4f5417b827627341f890cf13da3ab44f186b306e20f4c1dd818d0b220fdc3c58701106a1faa09dc13b02f623fc37c838113ca0f5c23f83fa87031be41dd89e482f70ebc4b2817b055e279a0bdc13b0df227941d789650c6e13ec18789eb0afe449c34985b1100a202c40687b1055a1c043f486d70dbe1aac1b3837706e227844f1838107d627b437b90050b6a140432e816b0a3619e422b854c82774ccc47f8407027627940bd89e888ff1e1c74b91af13d104ee1d7896513d204ec4f39347214e16fc4f085910b1a3d8c34a86a50a3e27b21d7c47f13ca1bfc32e83af13ce18dc2c2849511fe13cc24e91db0ff512769a386ab0df21b5c34a8499a136278224ac6f926650ebe23f89e50df20ebc24a89ed0932160c4f584f70b75126623f89e50df2347224ac47f13ca1bfc9a386250df20f940d481f90a8205c42be8c8d166a06841aa8df506f227841e1881b1fc6229c32482f1186a23fa1d7c47f13ca4d1c35586f90b16163c4f689eb0b6a05c439187c11d3a410c1c983ae88ff4d0c4f6837b07ae49e498a89eb0f0e161c74b85bd09f623fc8b189e8880f16dc4f443afa3d205a43558f5b13c50e7e1bf862c870f1a543498a76869f0f048c442f185da0bc41a782f50df21bfc1f286f3221e191c2e689a5070e29ac3de438787ca07a489c91a3241242642df849709a90d3e37c82f505e2) (ReplayFast.packedGroup 6 0x1e2474e814e80ef40dc03b8929017a021203bc085206e0fcc04680bd131e1e1421080891512036407a8a7309e20dd4250807711522a2a0c5c64d0cda3eaa0b4c5570b2d02fe49b8eb9155d021605f8085142605a44eb92cf2272019c0c58a01078606340d486f90dfe41142e0889122d63fa20c6c0851426062c50090a712d9062e0428a1302d2275c967816b017e287c37c93470d56062c4b685bf0ae20de450d85b31449062e0428a130df20efc0b489d7017e287c75690a1041e28748219033165505a60c5820f031a05a43f5418d810a284c0fc80bf143e062c10786f905a1062e05f8a1f010a284c37c93470d56062c5008695031a25b493386f9214106362da81710afa0de4512418b810a284c37c8890817f021450980bf02fe083a0bcc60b24fd02fe3f58587143a16344b68571017e275c0428a1307b605bc0c5813b86e61a4c0c686da817f021450992cf268e157c3f54085810a02fc1e983d7041e434c4eb40bf810a45e43168a1c810b287c04282cd13ae241c05f896d07760dec1fe87870f121ec474e9043143a05e40bd86551606169c2168a010b32166c345854f041e2aec1188a1b02760ca44fa423194360214483837b07fa1e2474e8655085a1a2c5818a010f1a1fa4278813b0cf627d4318824706fe08c20bcca1f0fd6021405f896d06f60ff43c48e9d0776410c50e82cd13ae0fc40f481790d161a5450082bd02ba034c21d8185119216e414488bc857b0f241f884871efe11fc8b581a31dce45ba0bcc3bb010a02fc4b6837b07fa1e2474e9043143a1e2c380857d059a275c1f888991b8210b436f820f0d56193433986f3005e33044208fd3090e0b9c3fc924f11bd04ee17f882b25ee279a05fc085059a275c756820f14de02fc50e40b7841e030c15e80b6810b0214107813b1d5a275c0bc82bd06d905e6042820f02761634471413b810a083c4b6837b02761afc8e490d313ae0f5c0bc85871a6a214c7dc413b92da287c9a180c313ad021606189d709f6138c3c387891d2e3a748a38a1f010a28048268f891439021606189d709c61e1c74b9147143e1e2474e83d3010a04ec32a87fd0ed210b42d8816f0d1628749ac896c810b030c4eb80850765138e06192fd13ad05a62c68591143a05a450f400580f20014129414f9d2e279c0a784e31251053e1dd84fb21560b3c539904d1516053c7c4898f263a2a32271d1af151102de03f80b7143e0b341b6c3d702761ff42d8937d14390af610780b700fe0fcc747836d003e0bcc15e83b393ea05f450d436d841e3a3c05b8079059b16d41dd89071d36038450d40b780fe297405b89d72052001205bc07f145e02dc76b89d6816f01fc1f9821d1232290400f80b714b616c41bb85a6843b041404689d680ff0eec1298a5d12fe44ac3c487631d3a01fc517865513ae49ac2d88a5b01c628e41f38147160629020a3c1e705fe0f2c166915c81c73a7432a926b0b62296c2cf876307760f541409093062202c48ae8a4080ff25fc89587890f161c0439b88c50f0e1ebc0a38919043a28e41ea917914b601fc8a189d680ff15f41bd83d5148201fc34a8ee513ae16742cc8dc10dbe4504339813914b224bc07184e2843b0b9c14583e712fe0db41dd837513ae079c8a083cd01aa04e41d982b305f208721b6c2bd1481051e4eb9029145e195489587891d3a49ac2d884fb21560b3c52d8a41028e0dd41fa8a39015f0bbc057425384a60db432183d70f0e3a5c8948a1f20522a3416786551dca2b2a1b6c3d712da0b3c81489a924de263a129c3bb00f216d49a188f51d3603844e0420f84a619145698649149617344d9820f1f9a1da41b6420f8c8a2b4c1298649149617344d983d70e1249e41078adc8c93030c129c25315a619162918a0a88230f8c0f486f9082222f2129c2531415181614583c91905094e30283d714960fcc0468e8f01124b6453e8253157918161f989490c8a292c505808d25b2181498a464594163a3c0448a7d24de2af2316c5870fd518163c38e9722c62b6a2e6c3d709f60c3c8bc8adc89331404402880b2102230a249c2f1082508360f883ff23be017c10644879efe019c7e9420787de085c4d6419b83362224103447f87d2453410581910ef50ad623f8493090e12645d440af815e431415a8ac30029171e27d84d70a6241aa2ddcf131e2916066d9866f1b6915361c885168a6718547ca4521983a27fa28fc66f1991146e8ef8ff08003000466945178d4a058c398875118b508c61188ea289f337146e8845d1719137e1e6925e818b0dfc06244d189f2228224fcee3093e37fc3398df8893f3b8c24f86711bed127e3378ee2893b25fc0be89c08933124c2308bc2892711fc243847708be2eaa243c47b08f22c6a23fc93b251e11f42338e34889b13ec980441d8926211a202cf89008e10fa1cec4051bb50e561f588b6870326fc4e4898502fa268a1b5c3a123750c4e18987cb1c064c0a0d5cc6b035631320dec1bd18d106be4a281af035606e463441af96b206bc5a3435195560f7452a43138f960c4c237845717550c4e5cd84631c110b8e7b18fc50de108ae28183f101723a9c8f2913b01f906161159287115505fe37c8f2a81271a541dd9315113a0c4c3c44089879607d47f58fd307323dfa024c3230fc1003e0078ead206e024c1f88fd31efe1f54075817f030a)) (q (ReplayFast.packedGroup 6 0xf2c2bf83bb0caa18448fe458183ce276a2a7c3d30546260c1bd83fd0f122314522821f24de204c4ed8a4f14610f6e2a78a4d07b60f2c4ed454f8546260c1bd83fd0f123a74345842d0caa153a2bfce8f14610f6e1ed854f94623a3c4ed43db836a0a8c4c1837b07fa1e1c3d885a70b32166c2a7807907b6297c0da82a313060dec2d3859b123a0ff43c387b10b32153c03c87891d3a195421683d3021e1e343f4877709e220ac33d8677147618c411886c30d9e19741f7808309ee162c72a8d9b16463f7c6ef86030da915ee2ce8599246d043e06c81b5123a0a8c4c1837b07fa1e343948a5f0d0203ec278810f01621f6c4ed457989ee1702151c3f3036a247421189da836b15ec5188579148a4ccc37c821f14aa19545818377036a0a8c85689da8af740a44ed4579859e276a2a9c8cf0dcd09de13b90428aa30f040bd454387724bea299c2311ca50cbe19791268a33163400f45158a2a1462290c8a50de913e627c8cfb1a26116467544f989f211942388ce489f333e422d8ce889eb053460444f3a4f22882276c4ed09e6387422c8e5889e7117c22b8e2889db390c70783cd1c7513a66bf8d8f08b236a2272cd7d08ca35e2150c2a118d511ce6f88dcd08b2376222ac45509e910a622a8428864f1154193444788aa111a222c45508890016239800488eb11d4002447188e20012271c4ed000912ce2bf8004896313cc002446f88de0012236c46d000911e623c8004895b15ec002449d8af20012234c4690009119e233800488cb1194002446388c60012230c4610009117e22f800488bb1174002445b88b6001222cc4590009115e22b800488fb11f4002447b88f6001223bc477000903262c480c881270ddc04944218a4225aa0fbc3cb03ed007e1f9801e84430884210446b87e601ca221c0550a65108e082808c87f70bcc42b43db8bba1d5a0a9c56502a50aae2fe82aa879b11ac00243b389d2168c272421d8e8628420b0c009043a05821b7c60b018506ee7b685030375060e82b8bfe8193140c4298f6d030603221b6cc790a8a150c63e40f181e234fa192cc7518f2151c6cb407b80f6001218ec655062716c440a42f9a6a60012168c4bf1e510ad66d082b50b010b362b19122856b368433886731b710a2604a808b0029094e2118004846318dc002402f805e3312095c12b0009087600b8011020507ce0f984b30009066666381991989083e6638cc90cde33020ccc67319810636283853c83132f940ef416f800a212c67a414f8c060aa20a6c4430009052e1eb8738828f231c00a413b9f763d32095c4f921922e242318dc2822320cc41b40e589620ad400240e380de3f52061c4ad0626001205fc5d1000902e62a985a10aa102162c1813a80ff161400240778a4a4512017ccc10ce23322002c0850a46001403b8a51005e0b3c55f90ab20522a0434a87eb15ca409c3b78aa705de332a03bc005029600be0028ae5129e02344dc81e71d7a01fc37a86f70d5600bc7478a81078220ac553807715d2020c8e486b7041e1c2483c8ae70172161c2818f2914a212dc0a68339016243743c14077800a3af403f8e8f150219541e086f70d5601dc572894f011a26e42be80bd157e0224528923b082a1cf42cd918c817b2c0c34a870480ff01dc0028ae5129e19747a48e8f150101de0028ae5129e03640708fd314a10016042807701860014167807f01ca28e47838a9680ff01dc81483bb01860f541fd87870f123a5c74e80e318be0dba03bc0850fd60fcc046807f000a01dc24e83f3000a01dc03f83d506f60ff43c387891d2e3a3c0719129017a01e42c380bf01be2094095865d2392083a071c0e3145d01de747807705ee02da05fd17912b101fe00283f300fe28e40428e8f00ee0bdc3f580b78b72333a03fc005017d01de0f383f1031246548d18816800b0fbc00284eb029e01dc32a92fd0f1a1fa401791d70ced0016042800500ee053c1eb91790c9e2bc4002814f07ae01dc8c087891d3a1d8c32783f300fe023414b83ef077227043b4865506de05bc0a3820e800b01fc03b814f07ae1da43fe808525fa05ac00285990b621e1c85489591d2e23d402b8f1d0d7e083a03fc14f07ae01dc03f8f890222063203fc07f06ce0dc4107819912c202da0ccc253029d01fe0cc814f07ae07e403b83b921c649e43c3818d1d2e0c3c4e2807f228e083a0ccc7eb06f606a40a783d703f201dc93c818d0b0e1da403f8fcc831b053c1eb807724de02141678ac8829f01dc0a7818d010a0874407871107fa0ddc0cc421d960606661678a40831b01dc0a783ef07720fcc48c8655043a25fc042912b0f0e1e243d887631d3a2c0c89386e7085a290452d85990b361a2c0a38663041e153c52e414f80ee40dc04287850842036407a808907e601cc76d83fd0f1a1ca43c48e9d224e2c0c49f8ac7159213c475f848081ab07a42c38f290326066410c88dc80ef01dc06a80bd145d03560a78077010a22b417c823107ae0fcc082808d07760fec3c387891d2e23148d788ad079a079c1f7828b228203541449177064a0634414808300f10a2609c82f91db60a2434a8ac685130c74563423187e60414046897f077644ac3c488c51d3a450406a813906f6449c52d915d210d06361eb9157228e036420f820e829f01dc042814f123240a4517414f810a3a3c05ed2fd0f0e) (ReplayFast.packedGroup 6 0x3541c5823101aa3f4c06c838b0102022466282f312de05ec27191f281b733dc673845b1a0d035607b81e901da16bc28380d501b60fc47bf8fd31e0616f440f8c9f021e10ec06e8f331e96481c194818505ee0dfc13d8359050d043e27c8721104213541bf8399241d03de0f480ed0b5e141c28280d507e2163c29385290a4a47947bf8fd3103e327c08785b91f0e3cdc00d8355042e056c07b410f9192043c26740ed87e216a425c815d01da10e434f83310a7905d65e0845d1c7d03b607680d502ba0af425b865b09724b9c1f8858f1042022406b81e904420cd40ba921b1f821adc1188d0682eb14bc0fd863682bb12dc25c85a901aa10ec0ae853d0d3e1a749738217103a2c52076c5a9243a16a43db84b901aa0fc47bf8b01032e05d40a487b301da12ec903882101c905d624381a281ab07a42c38f2901aa41ac10c8fcf0b89036e00690d301b5043e39091df0185036e37c85bf07861042019c00d11d200cc06c80db046212c40ba865d0cf21f9474e897d224e043c11789751606258c8a48978845f25f41dd86790fda1c440c18977244e107c4bd417581b600cc0ba8af4821b1a541bb92f107f9036e006807912fa0eec7b0810f224e09dc40781390e220ff41bb89791fd6258a019c00d12fa036c019897707aa3d848bc810e806723a401984f1130100ce00680db12fa01e408689630c6618d431883bb057e13dc117810f14de14042d885750d260cbc13b897b027200cc1239141064e25d43ca8655051e3b0c32e823f1fd609446b08f471ac508be27b858f0866183c25481f300ca026c06880151e6a02b457e410d801a036c4be810d0cf6193432a8975104e258a086c7e51d3a449c7b0810e81b723a403c8231096204340ba865d0cf2036c4c0417591d212c403c849d027e09444c0904b029a05d41f782311b1638d439082e71c6e19544ba410d91d201e44bb898109623a1c33280db8fc61ebc17c400d845e003424a8523021a4b3c37f865d11ce3d240708962801b125408692cf0df21bfc03c800d11d625d40709173259e0034475897501c20f1444f88391312036c4c543c581fe3092086c10d092a01e2086c10d045f148c4b7422d89f62534093415f834245ac1f1849522dd04362e986f9029a4084681401b83d20fc49998f371f0e189492b85af0d0a155c9278f8d0a1e14948d184d4801b170427b800d097a196432b8c59027e016c334801b05ce2c12006cc590b7e016c7b1815f0b82340c58e800d00f206840a686d518e5003614983ef001a155c2d784bf0219057e2e085bf1e564c3c7ad85970d72057c7e08439160a085c26e8af515fd057e7ad86b9261e3cac7e2807902be085c1e28af501fe13d4370415f9eb61ae435e930f1e563f1403c83451d1e179c7cb82bf207631fc20f8247045e036434086e105ce08b4965815f029a190c76386da8dc326044dd85b51d6d1b6e6238b5519fe32ac64a831710cd1b5e25d8f4a8dab26d40bb89808d9f2dec22e8d7c89d3119c22c8b7489cb13a4272845b08e2363235dc3a110011ade25884e311ed1ac631f87d88d5f11c45a946ad96aa11645a9469b8e26337c3668d188d1f00ac9aa86cd0d96344a343cba308ae2ec2338ce1f1c7a11745df46639a0e11d467346438b9a190a327cbaf08ae2ef2324d17511990dbe13d827d0fba0dba322cc0908d2303a321cb5316b6116c5aa463780b622bc09f462d85220a2c06b461187e2165411991b110f517460a683b28b9b1734675845d19f51736234847519c9166e5f3846917d910be2178479079a2dd2217cb79000a35ea112cc910422166c138825d0b4617342178467000a365c6a88d790c3213248738bf71b26131c6c88b170be2089431f910b0e8e1abc3eb442f8b4612cc5b58b77170a10bc5ba84c921ce2cdc5c085d1098e2dfa2e8c61b00ba08442f882250c7e1d1c76192c70d5e090a2e6c5a30c3e17345bb84591ebe2dd22e6c61f08ce00147af8d788b47168c5bc84671b15168e22f847916ed166e3108c9104e209742cd8b6b10062dd41e680350bee2de48018b3d0c7a17e42fd8b7f17061b145c28b870b421bac5c045a184221854221863f0eaa1d74347874c8b370974002859b1006353a2cdc5a1000a11e4310807f192208444018d7b2006306431e8ec70bf236143628d870b462fd4375859a8b4718847638d850d8a361c31e85f91b02400c590825d096601fc24e85a30b9a272c25f85608b9b30641c686eb1b060b7c30a8443058218fc3ae868f1535168e16891508b4300144018d888b374cec38b87151e463b0c11284431b7116260538be90ee203f22c2c0ff01fa019c96744558e3e11522c0c007087d15fe423933d024d08ae115817a8a9f18cc35886dc823b08c42718e868237047408d933e843b0874341440199ba2d7c0d88c6e87c32f4c72f84631c910e76200839d1ba615246f9439d8a8a0e721edcb5119ae06cc63143c78b663fda13fc7510e621a94628412f821e2954097905f146104be0da891d025e20ac52f412f821e295451d83e105e2276c7878ed5078e00fc0588e931d5e087c0b28d3d04fe04ba151c4b1046219ea087c1b5123a0a8c4c1837b07fa1e2474e87870f5e043c1ed8a450a9e2c0c7598a4d1462107c52f8865147613c42bd43db8b020a8c4c1837b07fa1e2474e876307b60fac1bf82ff13b6))) (q (q (ReplayFast.packedGroup 6 0x8743f28e9d0dc61b1c36882851a5a2f542c5855d1cea173210ec65d0cea1b2c4d28d2c83f70dec00f41418282003c17a81fb13aa07ec0a0801f06f6003c10e81b50b624ba41ea8280843b050400782f302f619541dd801f06f60e2c118821d0fda1c44385828185de273a10ec00f0cf6138c4ec41fb803e4d0c0fd41ff89c617420fdc2f5028207ec17789f283f70bd40a082f302f6007c0b8821d142905060fd8281077a007c0a081ff0afa003c17a8b030caa40e405e8577100a203411886ab0d663aac3b284fd0b7a163c56b83eb05de027c37b8aab06a219747a888d921250a0600f814103f607fc0b882cf05ea0bbc54a821d158107fe1bd854283f70504167801f05ea0bcc0fd934314e107ee0a0801f06f215f417a82f326861a542bb83bf150a0e2c11886df0fea3a740ff86e282830b3c00f857d001e0bcc0a0837b03f628a434a8577036a0e2c11886df0fea3a7421681ff8c9a032c2e390aa83f70b3c0a0800f077607ec0ff82ef146907fe32a801f06f6003c1ea870b05621e342d887e9036a0e2c08e8a4283f7007c2be800f207215dc118838b0369050617a800f059e28fc1798a2d003e15f40a081b520720e2c11841d7a012036a0a0c01f001e0bd41798a2d218e28fa00fc2810282003c8358591003e04bc2ca82f302f627642d882310d261954271905a8283007c83582810b2a164427d90a9001e079c167923324f642ac0658141043e1a941d081d503ae04841178773102e03ac25c88230c16440413c401fa0d60a042ca859109f642a400782f303fe079c167923324f642ac065814107460e840ea81d70396205c09084b90ee644041ad81fb003e1bdc9668f97087d07fe8358281057a1464186859503fe138c2c884fb046205f4683826f04da099412c829b16ae335464b8cad1a1a0dc42fa8866857b41ac140859503fe138c2c882f505e605ec50b823105c219542d8905a83ff0bbc4fb82f302f60af41dd84fb050241ac2c890a90ae219545118a210a0216c42f6832f0aa612d40ff42bd85ea2852140c2ef05ea003c15e897d03ca0bcc4c6899b07ba0a0432a89bb0d061dac4b58311059e269a15ec2ef057a0b2416182cf12cd0af616482bd07ae49bc3e2896f059e26aa164c2bd05e6261c0be899085870af41eb926f05de265a15ec2f3001e25d432a82ef12ee0f547728979059e003c4b1429f961e2c24002811681d703ac71d8bbd08ba3872122ce5d08de2f3a11fc46d08ea2ee211cce271c1a119c5cf422f9f8a412c37b421784622f3c73584671c8907ee8ba8649047107de5b28cf503931174681415182a22f145ce8471179d05460a88e2508fa38b20a8c475000a39aa0a0c14103e1045620e80da81df325c95f8035172d03ae0758e0f08c62e82075c46f0c9d007e12283230d82235200cc11b20d60fa42778ead0416165c0c88142801f0bcc04080ef07aa256c00c8fd31efe045406c801f001e08c407583bb02f6054432e866522be25bc355837b00fe12920a8c3d51ea23aac3f186550ce903ae40f8fd301d60fc424385bd03ee12040f88fe10b2e030c2af931f21ea1bdc32392c2805b28f437b401f81de256c0fd801f07160ebc1798fd301b20064040802d05e625a40bd8371039100b61dd83d506f60fdc3c38eab02f60a0429682c310d200b4506401f9fa603ac975851d0b2a007c0a8908c83f7256c1c581151efe121c2de857303e2011c10b411b87d23a9c1058191053d03be0fd9037023616f4044801907e23dfc08a80ef0ae607c47f0822f008e15742af80c30dee3e5c410422f9efe121c10bc3af066d07ee17a82f302f602047e98f7f142a03640b586651d2a138c15785e5071625ac50c8a17075e28241ec86b3010907be29086f283930ee41ea83f70f121d8c3c38eab050221e43e98211016200b48dc8120832f08c4693418d8cc62d5a0c2c13d13a105765ac846516a9056e0ad8e2b1cb611bc5e6415b82b6388423c8ba482b70f340028bc0822f2d6c3578b58821f4b942b381c881b7036c0878ceb08ae33ea087c46d08c2339206ec231093a1b7205cc14d095a02e206ac07b038500b632a83d3215e1e343f4831907721e2474e86e30ec60ac42cf859d0f0e0c0c1fa828110f200b43bf85f505fa089c3a387d70cc21902069cb010f221e6200dc0dd01aa0fc48f28f7f1fa63d8400d872121ea218441084392636003401880d309ae486c26a85b924c60cdc8ca8f872472091c938883081a73dfc7e9803107e247940f48399014e49240c6801500ee034406985b9026500c644083990a7d006e00d85bd03d200c425d8f330fa2006c2de803109760fc40f48f291e66327c7bf83550d91010e24e82311b5100c67b0881f09f2006e7b08fd31efe037406a8587001a010c2dc8f871e6e006c93882d305b200c207bcd891b3211745c340438b0e003406e8f610d6e207c7e98f7f01aa07a402180c3087614942d784b903de120c1c882311bc1010e2e085871ec23f4c7bf83f123ca477c9038f9b15b2010c005843b11be232416480032485037606a83f1041641ac1c592d323ca037407b8fd301d641ac81b849509f607a4061843b0a4a3e3c20481290faa0e44179875281ef3f4c08b80ed8462331206ec72121ea21840108143025a063206ac3f101aa41ac1c591e507f2037439090f50042050c763818c81bb) (ReplayFast.packedGroup 6 0xcfc41686d306e235f46c6883f00ba06aa11bc5fd0b72172c1a181fa84470afc8b641fb83f62d64386845d19f107ee356800508ce339202ac63b05de16e42fe85cb00aa07ec6038b3b000a30320fdc26f089e08a202ac63b05de03dc2fe85fb00aa07ea109c5e7171e2e645b38bc50d8e00d45e585a10dd62f1a0fdc5b90d36069401581d70da62d643868b0f020e11745f58cf9097e15848a841d799e22d840028d18834b335c5a8800519a1035e161828480ab17ec2fc863b020a0bbc7e98055062e16e411d80f70bfe17f42e5826f089e0b7c119804f0dd61bbc16a82db231e0a4424184230132035c43680790906108c37585b903f6127411b83491b61015602a83170c760bbc2dc80f70bfe17f42fd85cb0bce3e5c422823908861d5479181a503ae09bc648823306ee089c01a90b483af110c3aa82c10c2a08ec109810501ee17fc2fe85f90bf618ec2e585e710620bdc14b82230586075c34686b084473c8c142868d0d2a1f64111863f1a910696082844f22a23c5480688772636078417b88631d1e48640d242398472113c80681e1060508e6188826f0472345c161807f1ee211645d643178df20bba188cd931b0611646d643038802218a17ec0ad014e135217cce3108ba394217acb9317ba2f7c5d28b69088600d476242ef85de09bc66741338b7e017c10892630c22481c19f813285e703dc31d9175261e3e5c91a81cf1ece3ffa177c63b024217f42df8f630ae20b4e5b282cf83921c32164c2c908ce001470942c9976611645d242c385862e8422c8bae8587119c0028e0e850b38a4721845d17910a065928b2d08b22cca11bc29901c22832119cd6b1ada11646b84229983e306422c8c1a843b03dc37f8eef1f2d04ce28d820d026508465f48f1909a9051e0a38be883f716e420141d783ae38bc22c8e4e83af075c7058dcb1a8a405418a916483af11642898d471bae0c5411441818e8e3b0c0c041c5838a38545cb84671c0907160e2800508ba38ca0e2cba708b22ed20a1c1431c3106d66ad845d1ab9060680a82bf1f2d03de12e826d04e202042ff85fd0bf217ec31d85e7192203dc6bd8da3085e366c6a98b7902ae3dac63b8d9f1af608447b18da50cfa186425180130ca2172207bc0f70bfe18ec1368225198503de2dc863b01ee06047cb8f630de103de13682710bfa18ec2dc80f6835700d421887950f363b0c78d823d044e355c18b8c56830f1b3c6c641818b723d8c02d416d8ac2412a027c6bb009d055e5bc845d1b15052e2e588b2828738dc22e8bb882832d5c22e8cf6827b1a5437441218de2016c7cb40d996a6118c67240818bfe02042e5863b0bf217f41fd84eb259a0004275817b0caa360422b88b31b21020631d84b109c613ac2fe85f90bf6172c8a284d7099e12d42d6808112a20eec06c86b706f6048448d83d7268649e403c931b12b904862438fd3103e3dfc8ef839901d64924349895c81b316f418790a9220a257403c86930bda03ac119891a810313ac84c402d800213ec571401f81b616e427c400f801e148c814800109f649ec06590ab059e41ac1da8129027215c40ea8075003e194c0168a3302962652016c6530caa00b40a58187135d00b60c38a46803f00045438ac5137e40e42688230801f15cc7e980d90112148c81480010102003c5438aed0cca3a5427180cb09a1003e329808107aa0eec38587870f121e347558e9d0fd2003c1fa8a91023a0e2c0ab400f959e14b453c4001803e0e2c00781fb02820004016812104620ff43c687e90caa19ec2718a2282430bcc0bd802d803e0e2c0f3800105e613ec93d80cb215641ac40b83a10b8e14c411784b703ad003e0a082f300020bd45438aed001e295c3b782ef1559007e0a082f300020bd409e8a8707822bbc82188051d56050c00f90790d561a4c0d4906b0b2e13f42d8800f14ae06ac177809f155a0f7411b80b103ea04841d080d9005904f617980010282003c09e8a33077206d40d581fb059e42ac523821f0272060209ec1ab059e00040a08281027a0bbc61f8a9c827b007c10e813d20d615c41ba83d726221e2c39b81c102da07143c487b9118a0a041dc8001035204142cb8699082e0c7c01485f70a6a1c5c3df8326850308741eb801f0002050417988b114f10876000814107ae2b44179926f152506ae0a182ef0002050400782f505e608740008141001e0bcc34b4001800241aa0cac5b10b4d05865a9846d16b500062c5814302c209b40ca826504b209bc1188001100609345a8846f19a106562dc8ce282c30b0c2c5858705de0a0414280750462007c0d4819503561ed47bd81610a163e3a0b0c01f0352003c0b081208357341c0d584630aba33ea161c58b0b0e0bbc140828500ea007c0d4800f059e032c8558f590d42445a15ec46f19d50a162dc81968503162c118814319b209ac2c5823116b5093666a826d1a0d050e00f800f05ea0bcc1bd837905de050c51f8a71152a1dbc560414385de007c1bd8141001e0bd41798143043b295c543862b1559050e1778143003e0dcc17a837b153e0bcc53d800f187a29220a1c3eb02850656675846f0cc5050e17f82ef003e0dec1b3800f05ea0bcc35f91c906ba401412b824d04b205ac0ca821d145a299c45c85510286201474b8a111505050e17a82f320862a144d28142843b0bcc1e083670caa)) (q (ReplayFast.packedGroup 6 0x6c40de417588aa11120adc50b0ad5055e23e847716f1051e5be8d9d08f236a20a1c1ed03d600520a0d01f0826095c48f41218b1a048209fc47908be0f345ca41338962138c76941218bd6063c78686bf06c1043e01888cc81fb3b5c23540f587ae2252077c041025102ce05980f501fa02cc49380ef0f4e0dec08785030b0e0eec115890f262a1e1c74b892b233a16dc492889d239205ac60a410f87760dec4969043101e1c4499a84a121c62494491835f121d03f607787a701fa40d449640fd8166249c1dd80ef0f4e03d41bd90790d563cac379892507a21bf2077c0ef0166249a07bc031104103be1f980ef121e4d0c07ac8eb011a05ea077c0ef124602240bd40ef876e02cc49383770d2a05ec04688eb0afa4bec2bb890f125a3dfc1f8816b1d4e47940778925032203dc3ff87110e16248406880f5090103de36f8f61046103be1e986b311321df492540b38a4605ea043c28b0f4a0b6a040c14d1c81016603580c280ab1f74087405186da0c92027c4bb008a3d2c951404d8c3a012e018863c806b00040944031810200c42fe863b006a3c3412f8259026500de0a08ce6806b00dc2ff80810062325c07b85fd0bf217ec31d85cb0096378c70c8e631ac200d480587471d8601342278343177230ac5f080b30dd634b2026c0f7010200c42fc804b1bc617ec73185ff192e17f470c803520161d1c761863b028609bc0ad404b806e00c407b80810bfe17f42fd863b009e3e5c37582bf0096013402880fc809b35bc6e28dd104de0132028c05100b209bc02a86710e8e0d2430c919280b31b1c6d240519b4609bc075404b809e3e5c15f80370dd617fc0408031192e03dc2fe85fb0c76172c2f3844f22a23c5480680ef0a82012c0a380590eaa1d6479187cf044e01446f38c811bd2186433e834b0d69016611e82410c3237a41a38c8a809f17fc0408031192e03dc2fe85fb0c76172c2f3804f089e0d0c80680ef00b2021c09080b3184e30b45868c00824335646b18b6d000a357c7b1813e8167110c5dd8de517c200147328f631cad021e6ad8e1b088630a202cc7551e46089c09087551e46089c0288de71ab22e346f28c271902001431f82c100b2377c7b18de880a30c54686404f8bfe020464b80f70bfa17ec31d804f0eaa3c8c02a826f016635ea027c0f7010217f431d815b04de021c028804e810f06d45b64051838a021c5d38e3900a22f8430a82430ce23fe41a281571911021e0e2805d0f763d3c04383450ce245d42af8b4908ba321a0adcd6f1af6354c6c5845900ba1eec7a78d9b010e31dc1a28da502af157c8ba41479ab2358c09fc6c71ac904869628dc4806f020401880370002369a01bc081006217f431d803704be3c34090413382ae35ea090c1751c4100de01880f7010218ec01b40fd9aa606d41378b6c816700d46b7900b1b45015664b80ef01d6402c027cdc51ba2013622e8b8c806f17fc64b85fd0bf6172c2f38e211ace37ac01a82270e8e3b0c09080371f2e0afc80a8e3f089e3d8c0ad4037827e3cdc73380ff088630ba018c031009a097c27d80370c7609bc07b85ff0bfa17e42fd821d0242013c0998fd305e6163479581111aed013e2df8037806213ec31d85cb009a113c12f826f01ee17fc2fe85f90bf616e405984bf006e03f437c804f125601547e9890f0312051c1f7847305b61a548c78922831324840738228809f18ec2fd85f90bfa17fc07b8031009a09bc12f84fb0b7202cc01b84bf0b96113c11a8e8f00aa013c7cb81810dee06242d785370ea20a020c4c1891aaa24020c4c4b300fe127403c931b0aca062447c41818742411a07ec655030102ce2dc8181009a09bc07b85ff0bf217ec0598bf317f61b4c60840b38c7613ec01885fd0bf2135425c85b90bf62204026826f110624b4059805f1e3203f41f6820b26421452059c26f110617f42dc85fb0bf2220449684b30b96113c2ff85e7192208a40598bf8830318ec2fc85fd009a09bc2e5844f1b7a16e46c08d9108b236aa0a3c3ef05aa0b6c088808d0c59015601b82fd00be051a026c63b009a17f402a85710b721c3478681c916c9015631d804d1e1a06aa026c03101ee17fc2fe85f90bf618ec2e58831000201542dc81fb2006454478a900d2636012c0f08213042206940eb8c9918d201340c0421383c2084459f8b6f04262f22108c07f096623e20fdc63b00aa16e40d5c5fd03f5060601390eb201501562e580f70c7620c400085ff0bfa17e42fd805506860bf40d58181174a2ecc5c98b6916e600d480587471d861eec80a82231695060616482ce80ab03dc31d85ff0bfa17ec02a818103570be45ef418185920b3c5d28bb317262da45a18b73006a402c0c082f480ab03dc31d85fb0bfa01540d58211000a1b4c5c942118da6373a0d5cbdf000a38c202ac5fb01ee18ec2fe900d006217fc02a8f63024101567158bcd1bea39dc6a58c8d0052402c3a49330806317f431d803100aa06ac65c8f0d05920b4a0d5c0550062097c65c4055806218ec2fe85cb0b72015412f844f195e32ac22c8ca880ab16e402a8caf169a001465440558b723c340fd40318c7603dc2fe85fb0b960bbc2dc831700aa0d0c01880d704de36bc6ca84591b0900c62fc85fd020a0bf42e583430b7208ec2ff85fb0bce08dc1378c9100be08cc10880fd057e0fb410593210062) (ReplayFast.packedGroup 6 0x102c01a4023808a14c426484bb092e16bc2e780230262163428740a596ba004c0528cfd08ce3452052c5b91a5d008e02281310fb64ac2009c013084e08ec0a880230b722f6c23a85b91cf5008e11d8013047e0912009c231014a03a40848f0d1ad22c4c0b682ef25a63d8c6478d2d0696004c3aa87591e461ccc08585410aaa161c7c98f8f0c1631745fe8d4d1f3a008c2f385cb044e3c5418686a0821705b47b18d2d1e1a35a49698c8f00261d6c38c8b1305a6397416d933d0a6230dc62e810b21d105b67868d69162641ac73584791cba12ec0b68d2d05e6408403c8547191d0bce58985410b5e158c647834b00261d643998f930d8a31744248e78821303a458991511e3e001c15f92a281d308c411d8e2c814b08c45ce8bcf0c4217f458991511e3e3c341a1800716e22d0421f8f290976130c5dc8b3902123d0c05280e917b105b625d816c85b73c5c16d844a85df16342c891051e2e0b6e2e5858085a712ec39585af0aaa3c5c2258011250907ee0fd8bb108f638f2148c6710d0e11bc2318e10842f393423d8bb28393344c2308d04837b07240de41ab83560a420e2c1c505a6085a043cf0d010d06ae16d846703550b6e5bb846516f9078658784651615045e08b81e108ea11f467442d79a4e2d9423a8cf485ab2d6c689846719f50b4e32e91d30cda363c2338b7c859f347c684846119f90b26283859685870fa40c8878e8583244449a893907ae1802148cda916f611a46c642819ece3d320f0c1e1022d099617b84e4848309041404009889e13e2002c0091afe36a40028b7c83c3344c0028cea82bb057423e846919f107166908d1708fa2d7a09fc1c5027e07141488b9908ae2ea2096c61d0c3e17542e58001058216f4137826d04ca0b0c09680791a6a0b24129412d83c2078c096808d0a82457c07b8395075a4acc4af81670dae094a164d2a3055601140f142c390c234c493e42c18c3e4d1a148c1c508c611bc7034285811e11042c682af04ea0306281887f20aa030469a4241848237b422c8dc88483110422d824084eb09d404784410b1a0a14138810f04de00ac11986cd19850a162c68275011e110427c4275811e11042c6803d055641f42df8275260a09ac375925484eb163401e8ec905561f42060c7350aca07b204cc58d1ff5023e2c685bf0df2023c14280f3014202642c682bf05563b24060826b0fa103062c6809d25d602640478285014203cc15f82ab20fa10fc2e5844f2152132425d883b018203fc2df860b05221bac16c930504e9030600a80c115fa0bdc7cb8290857f3e2428190128523364c6c7866d1b210a061408dd4850b0a140508291205e163415f80a1089e1a3c364838d0d4d0afe050858d0a0614e40e386e485731be42094291850a02842c684f8850b0284018863d0c42043c2c6827104de363401586cd19a50a066e184711ba509066e384651b8508ee310804a843b13c4529421b8bfa10120f6c1ed0bd1084e025810f0ad105d620389148247110469a411b8a0614e2076c04b021e213a057ce4708ce2f42034ccf708ee33ea010c45f08ca341a004c0091afa11d45bd400988fa11c45ba40038006002400080ec80071794001800f12e5000e8358001199e002427d8001005e046c2f2806d197e02bc375802b0a92318400084fb001200bc2f2806d197e1bac01586170042000c658805d00d21b0c6654069801213ec000802f0b1e0ebc2f2806d197e0414683817509b601a44a68c0e8237000427d8009005e17940368cbf015e4ccc37786eb0056152463081a1193e131426840af801201c627d8001033101b6000841d03a6049a034c00909f6000401785e510b200447ea830507ce2c1401086eb06ca04d42d7809f09a2130c0614021801213ec00080210b163b7c0389333005e2c1431486eb005632fc034811b015e1524630806d033e04d486d8f84815f0034123838080d3000427d80090042162c76f9333197e00bc375802b0c522c140348f8d024a216406584c50b5e04d4630854912e501c600484fb000200bc3b688e48043027c00484fb000207cc0728437086a18bc76f8071220e00840578ff30a120b647c7842a815f13ec1b4801d0c8e243426940219dbe002427d8001056a1334260812310761dcc8e48edc801341ac1098021001213ec0008cc919822c143378cc7009618840578cbf0016115c11a8cbc8427008427d8001199208ec66040218c3a012c10984fb0c3a012c2c5800d094e000409380cd0196031c004866707de00043b982d705b208749994009a0d6002430e84fb0042086a004c00920d508f6226865a801308f427d80010096043c07b86210c46457c1d083ad197e3304664927b12ce115c33791e3197a331c0048234847b13ec0008cc1199241ac11dc001020a129c2488b4f197e014c26c861302e908e627d821b093641aa11bc3ef01ed08d615c907c8457043c026915e844726444dd89811e0e26aa10ec6eb0c72490418483cf06660cac139421b8c3a3f64742866a842713ec0008129094e41aa0fdc46108d22efa0f5ccd718c6151466940bf895e02fa0d2c1890349075e76f80c2830f061c0eb84e91af1075e0c384e9000a2dda0e4c5a316f6118c6c641bd96f2366c23e85a322a236720dad2a301df000404a80ee835711f46c741a5968e4d8c1ed418f8c72086a0c4c07507b6)))) (q (q (q (ReplayFast.packedGroup 6 0x11f457b40db81b613e2099c67f1eed036e06d85b902dd04ae16c9100822b008c2de40f9859a4082050c0a1028d035603f80d481d716d4070923b082a1d042d29082819712ac09f40c598c206cc66140a182ae2dec23d8d9a813b457c7e9815321ad00860e68020811f016c047828500f1023e0118cc301421272034c1c70041016e8358023804616542c8858d00d2016c04e804d021e4a8c8af895e80b7008c2ca805b0b72023c0e88591018a043c11d829b052204ac36380ea818b008c2ca805b0b72023c0e9406980b616e4047859507d603dc0b080350b22008c0e885950b1a016c1f580f7011e16e406581cb0c164b4c242827904fa05441ac82f703f6031436386a5042d016e034808f0b2a016c2ca809880d3008c2ca92d2804702742ca823b0062043c047859101f2008c034826d03b503e627d8053061102760478595013a16e407c82d70b2a0bba07cc09d0b72023c2ca805b80b62d9204ec595011e16442c6822705b60582047c1cf01f1016e69384691a05008e2ca858d004616e418482f30f2e089a011c5950ae22c745b2805b00461c340fb847522a2349a02dc59506123444179879702d9008605080210882023c423402180b603e404e8021050a01e409982a101e2007c37584c703c204540ef814184d64952099c09d050a01e407c8119821e03c208ac4bb0b5e1b5c84f402181f242a408a810f0041045604e80f9215203c403c40f98b2a02742c6884700b616e407c80db021e09bc034c58d00d201e207cc58d0b2a211c04e805b0b7207640ea859105563cec0a782b9108e0aac01a8079059e182c19f80f900561bac24f818b0266342a07cc5492659016e05080f920a6016c2df859102320aa408a91748233414c087884702dd04562f1911f213a07b202dc05b01f3027482985bf01424b5403c82bd014202642c8811522ea03e208ac0a101321644987816f1f2e0aa207cc2a902dd0266087804d0de100d604c8ffb0b2a0ba437c8413006a03e4184826f022903e601a82e90df2104c7fd859501f209bc0b780f9091e1bfa07ccffb006a1be42ca809901f20b8c32140f99ff600d437c8595009618840fb403585d21be42098035058a3fec2ca85912132046407c804b009a4a8c3cb82590bae0b2425d81db241210943af85ae81f3026416283051ff616442ca909905d21be411681790d4a00d408c84c90c160b1407c83a70046076c96980ff028103e67fd85910b2a426417486f9045a05e435280350232132430582c50132103c80f83ad0046076c07c92d3028105e61e1817882832d9416a92c10b361914083875082333fec37c82e9058a02640e7814102310c2601b823b02c10c16756811885d30b141c28099023100d61c7803485ab348c67f846916c90b261c7849284f70ba48284021908e0082116c3a323d5069e24e8dac8157000405582cb0b0904b6096804a8183023c220858d018105562c98113848a069c2c8906b02aa08b4142838d00f2077c03080f3061e12ec79991c704c612746d481131b5d05760ae82d4848b0e340d381550b2234c40ef826900c20cfc079852b2349069e0aa85910a7e091408d869f045a0e340ef806104f6013431e810f0baa457c1ca81a684f708b40aa85910236211c27c422d8b223b3a10cc37b06f22b02007c00f00f1083647b860112b9082602f85888073083401c932125960822102c50b0591078e2c3887c804f140c10982188033078c2c580270002130c00c81a106fe09ec123822c803313ec0008019024e081464f41e389f6165c2ae81e301850c0e1bd884485f34d0c93c812e85a726349b28992856f0c840b141c9856e0be2034c2d3005500860348021039101a60348cf885fb15ac7de856c85f3304405940098012045a17ac11b20d6415499080be82eb04bc0ba891681b349e4485403781b200da15ec2bd00550bce2ca858d05de45440b041b786f606520c6c5050cfe14ea0b0c18d036e0582169d30b18c1097e137825f11760b7a0c2c185025d0b0e32a8a82857b298c639404587d20b0c1054041808201140f842b998ca31ac2308c668433161c0f984f704310a7617b80048433161c08b4149a6361a742818587029205543db821909f613dc43e8213017e0a7414f85ae853b12dc25c801d08920052122c1490f6505460a882451ba211ec6ea424588d2118c6f0423f83e20104261843f21f2173c14e410b82162d5a113c2311a0e33ec2318b5a83f707ec7308bd508c6392a10bc23107c1078e2618001024e019c48641d3a5a6030a0dbc18d08f60af20b6c21702da118c5eb416d88c2085a0a8cb8d171611845c8413189f600046608cbf08ae32f2084c5870afd036606c845708de2d52065c4fb00020dba029c4fb01de10fa01ac0010571009e04f802700022d3a013c5950b1e009c27d80350196058a013c0270b2a000c27d8001188206dc65d82670331009e0848001192217c4013800109f6049c2c58105041e074c65f80530a6a1c5c3df83270332126c65e410b989206dc66a4025820a124401241098002331a052c5950005009667e8139004a029413382fa814b004c00182670b2a078a012c025014a004c42a8002814b1c5c3df8013014a126c67692171939009602980250a6a004a052c13912a9004e00980a516ba118c6844013802633f203bc041254601dc7c740e9836a) (ReplayFast.packedGroup 6 0x242a082c00100a6022c1f7802311d223dc1eb917911f203162c380e30f4d022e0008023011623a447b817d11d9022e000802307e60dec0458231018a0f5c9a180790b0e0b04393820c818b000448d89110cca138c0c1408b80020fcc2c5858f0f4e0b041ea80c480a7000402981030116254408284e300020484479807f07d603dc1188f2b1a2604262dc8d06820b1794045c0010f4e014c081808b07d625447818081846203dc24e822f0101022e00087a700a6040c1f5802311e6022c4a880e312a61a4c2d88577127a241417f837f03ce20241e589172342079409c814518f60f1a071c58f046203dc117814d09c6036c5948fc11c69022e02981030002173c2ee81590b721ae418387810bae008c47987a707d619ac123831b06ca24f4071857712a61aa45f880f70116036a081d3470d7a05fc37c83df1ff6426427b844b01ee497406d83a702d1014e02980ff8df215e405c40ef817e04fc80940b98df2062a046d3470df200d40f492cf0b7e4264229855f02be13dc0b4823701b5014e00080530f4e251c359808d11e60dcc0b9807712a625447b080b90f8e037203bc37300ed014e2f28001011a23cc0888053000201fc118858712a61a4c2d8830b18962412029c001011a23cc03f82310222014c1f880f71bda0e44044890480a70004479807f0462014c1f780e981ee344a029c0010462254449a80ff00a61994619804d18610236000808d1209039e0b6818a819b07a42ac8c9e818f078c01340c3817e16e406140438002010c47588ed07aa031c93788ef000223b447b86b70cca3a54473880915e9010e00080c707e60bdc000812100f2008c1f580f70085031e7b082af000213dc47688eb11f20f5432a85b104020ac4405880d055a1d940238f0310f201e42b885010bb6326c4818ecb242d00960398024818b0dec17c409d813a3dfa05dc3ef0c09025e0a48096815f161c17a40ad89ee2232054c06923f1029627b9336813f003c51140978b0e046a04ac58720a9022e0118fa080e7000476b803500e50216000806523bd016e0b184210d4a20b4628403f87fe07d401f8164806f089c02d803680ef02141c9907880e3123411d4057800205ac355854700ae01e2036c3c30679019e011859680bb008c0d08c730316163c097817102ee26da02dc0410435014e0008053122d01660b1827e80a70004073850c808b02bc232847d175900e600080fe805b131c43940298caa2632012c1dd051a059a00cc00104e608940e440158136024400a40178002140c2c381a900f601fc11881e304262f0a001c58b0071000600b80010006027c5a74003802e17940128029000213ec03a8003002217e409484c5160a005c835858f099a08f42ee850f0b5d000e012800109f601d409380190252029c08184cd004a000400180290bf200b42ee85d5040d00b6014800109f601d401285f90252131411e4029800213ec03a8129004a00a426681f28053000427d8075024e006409480a7004a133402c8103002e162c061806d1dd60942001c00109f601d40948025002e000c014858b099a075a014c00109f604a400b80e503e645f476f86030809000e016805b000600a412e81888053016c0018025000213ec03a8129024e029c00c812b005a005c08284cd092209740388045080200a444b8c650362334a016c075004a41ac00b800109f604a4262805b024e019c00c858b033e04d458285ae804b005c04f8001004a330c27d812702522d3c02980c503720e64620402589f600040cc800100e200940168cc6808b000465e402d8002147a012c001002e129c5a7800109f6005c25381270252029c00c812b00e2126c0128cbd000213ec0938129014e006409581050bde43946524025800213ec00b84a70252049c24d8491014a04146768cb319fa0094014805d189e14d41cc8715005a31b200cc077008a005c2f2805b07e2327c000801909a213ec00084c5041d00668359333002e17940698f7f206e0e2c02d80010472027c2688019052901de00b84fb0002025c06381288033133400c407189f60004660405380b6000a016c25b1d86186c0c9401780a641ac045809500ee13ec000857f116615542ec85af002e0a240568070802f13ec000906b00a601dc2bf808b1f723edc00b80a9019a156c128802c8153000427d80771166175405485cb0cb502a6029808b00ee3ee400084fb1e3e0ad2029c05309f6058403b800109f61cbc093407780a604c2038c0a90249014e835805b09f603bc02980710b56081411a907701760a22038c00105d601dc038405389f6014c03b822680a741ac27d8001021213ec000814b00a501de27d81b500ee0eb407b4077a0d614940f6819709f601dc835804d021e13ec00080e9024a022c8af82370205065e00082ea8327090c0b9844682d312ec0118fc102d216ba0c5c1790c62065a0bcc0991a4d017e1018c72801b00d4006405980be016201cc83d004600e42dc858700460fc407b855b090e3dfc04480c3047e064c797416f807a481a0b6c58b0b85046683580db0502046403c41578a4641ac04682530072036c83588bb04e2043c026826f04be4a34119822902220c0c57a415183ce13240fa81f107961b5c245414fa0d60a720a3cf3d0c0e16bc79980b4827f051c09f846508d22be20a3cb3115f6119c594413f964e)) (q (ReplayFast.packedGroup 6 0x4c83e832322390076008800b003600140768116802300040058005000e006c13a801100ca122404282fd069a46a2008c001000a002c13a8011000e014c1f982f7003603b4132841b007a10fc7cb821123a50046000800b04ea006c002805307e60fbc041844f02b615bc35f80110222182c622803d01464b2c124818b0dd60b9416f83a504d6463c01f85168017000400280070036014c1f987a70016006401e843f00fa007401280fd02360fbc04040258002014c00383f30036006401e88470f4e028c965802504d609240c5803b0dd6093c8ba403ba1720362012c01b225e014437585be803b000402983f30036001c0058019007a10fc20d82ab0f4e0bdc7cb808f0086474a00cc84701b603dc00083ef07e20bdc04781188017001c00d805307e6002c00c822f07de0b6c0a7401980a60fcc00d800702ba002e8a8801c800b001c00d805307e60014810800b0032007600e8025005b08dc00082f7030d009600085fd046e02d417b8b05202606f200ec5d70095006600d800520420574005c0052042006c00581530032043c06d401980c203cc8d2400b8002018400290210036002c06d8c45007a0344051400b80020134137928d011e04ea002c001000e006c02983f3000a002c13a80610146477c01e801110da0124003801b09ca09ac7b9828680230004029801b07e6043c35f84e5022209ac120400b80a60fcc00d8007000a002c087856501de0392005c01b001601340ae400b8002014c003801b07e6094417b81ab030e012c30592a90c460c8c00c40058002114c037900d0ac63c547dc808323921bdc8af82f7075a002c05085af09760012003c01b00b20074016823b009e001c229902100de158c37b928d22be0e841d583ad0016045c30580f90575002e00082751ed1001e000804f00b200b400e805307e6002c8e48007089e0194817827524fa1bdc0518f99022200ec26f83410a99001e003801b00b200b411d8116801700b402c823b0191001e016801d00b20b6c00e8059009e006c01685bf0476472494a92890022002c003843d05fa0314060401180b200b400e805300363c3411d804f20fa10fc2e5844f1e2a00448ec807f0c1609e4056838d0049013e00d8059005a16fc00e86ef1f72001c027843f1f2e0b9c043404f805a189c00d805904760022016c001003a016400d802d009e03dc14d83a907420eac82c8751013a13b406b826f04d24ca40c0409d8c164aa41b584c70b79013e02c801b02ba007402c804f0036311401687d080fb00040f492070a3a0a9c7cb809c809f016406d402d803a016400d804f01b6016400d801d009e16f4968802d04d60572027c0f704e2099c13683a107560acc0c092a90996032a00ec0590036007405781bb22a203dc1d083ab009e09c4133826d0566060426584cd0195013e02c80af01ee0eb41d583a1003a01348af928d0096006c0dd915101b216f4122812d15c201f4027806904a501f62de853f00fa43ea06cc0010f4e006c02983f3022206841ce40af803a02bc06040d180420a1a064c0010f4e006c118849d1a25030600d86c8815f000400d8059003a009c3d380270b7a02bc42380db09763ccc079806101e102be2de80c109f204fc05740c18b7a08bc08b83ad015f14ac8094027800234d4064885303c63ee401386f7075a0afa00ec00101821afc0298059003a043c34586ab003616fc37686eb109a0eec21c8609015e3c34067902f04f208c477f83670db2216c83340c180b20074087801b2096036c1a985bf0b7a055437584bb0c963ccc060813e803b0164068810f0039034602c904b2636039c21c884c803b022c02c801b0b7e1bac325801d02ba0306000801b00a60fcc0f187a701b610e4263816f072a0a04088814103d50076000801b0b7e1bac32586ed00a61aac02c83bb02aa034406080690f4e036c0c68439003a092c1ca885b01b2000402983f31da608c424e84a481b300043d3801b0101034600d815c815b000405640c5909a4272056c8f9080e23c2052c28b04920b9c16e408b803616f202cc01b1e05010e000857d1fb9000e0008002808300041f880231eb245bc3a284871efe434c0c8822100ce034c06880a5008202b425b90091ea9006e000808b003602cc74780430b0e1e9c48483f101c5010e000801b01663a3c02c80230086239a02cc00100460162021c00100a60dec045801b01663a3c0f480d907aa02ec480401b8002014c011808b018a0ee414b857107e603741f8801b11f20654821836702220ddc4028043048e23bc3d8819b253a3cc43d3816b0d561cea06ec00106f60ff43c4878d0f163a743f4870101ba0654581890b0112250a06ec0010b0e163c3d3823109c60cb406e40c5800223dc1bd912b032a24243c4895d22923a745818940811700040118053020a02cc1dc808b11ee246c8cc83d700f2161c106408b8002014c04583ef020a02cc01180c501ea0492093c58b021103d600085b701ea05ac1eb83b922f249bc47c894310320e7c4a54125800223a40db812e821308c407b84e30212349a08dc0011211022e0458052820b000402983f301160fbc082811b123603140978175094223f48968912818b0004062411b820a014c045800107ae0dec01185710c024d0c98a80790f0e1e2c2c585871d2e1c04118820d233a1b7c4a58751225a) (ReplayFast.packedGroup 6 0x6c50a403582f647ec40687e90caa19dc8db86930b0616c40bd870706e6282405e89ff23f6202c15688050f620d7c0298c9b035a42242d98a14805b021c118800d063a285a006c08700f601fc1bd803b002209c41378cba800f00341bd8007023e10640574007800e00b4006837b0e8a0ff43c587010e6e0fc427b82970352082c78185e502d6014c0e181c11442153c03a81390036042c6608261049a09541738c970c6a32b403c910b068a0332016c00d00330dec012400d8e8a285c2c180190bca003200cc745142e014c00c857713fe009e1f48ea7079207a477a805908fd009694091268033285c50486b302e601da008c06916c90036115803a800f15f42f28052800b008c2df40018086001c118802500360014000802d002200341ee86650cf21f8c3f28e971d561ebc74e8a11058e07fc1d9816b072e014c220818b012a1be48218a168023010c00380050002004405c896a8023004400383ef01ee010c1188025000200b401a80230b7e01440bd80190dd600c40138843142e0b8425985ab1cde02ec35240318102014a00cc02307de03dc1288c391cda033c24e8045050a014a008c00707de03dc02180050002197437f825112d6008c00c865502f60a2c17380a50b76004200cc00701ee08c400c8d1f004603dc26384bd00520a1405f829f0ac100a607b822f01b5006601180b5093a42a40294007800a000402182af000d00364b3803513e5001e4b585e5001900160fc8025000e00e4016801b000a08c403f806f02f100162f28004800f00941f78005024e1794118807f01d1001602981a9004a15f40b88005003600a2002c02502e200b40d481f918e6022c60b400180e600040078047000a15f40b880070032027c014c025005a07e4035808b00dd006600d8024800f00040078025008e00140b8857d00e607e40d08c73003601aa002c00f0a4601cc012802d0b6e006400281fd0e7e00c400387c326b90066007802507d600640338080803301cc291804309ee3a3c01886930b6215d401281e5003226340148499016200fa023c001001e009402383eb009d01be60685b9181501ae63485b918cd011e000800f0a4601cc0fc81a1000a01cc8a48100800f010c0ce89b0800b00940b88177000a26c2000c0070001010e00280248063009400289bc8003009400d852300e600b42db80010bca3a3c1188eb7137a00a41894001804a006c29181f90166000402385bd00e20fbc0844001804a00b40008c170b72303427b807e8003148c0518073004a07e401c804300de0fbc0b287db013a0004035812709960e6404183ef03ce16fc0d292950ade0c8437582cb0762179401881c48147009400d8073005a16dc0fc83ff03e245047f583b500961a9474d882d1a1a34ac6098d390b7200a403780a70002028c0d740078bca161c0f38006809f3d840718080807f0094027803f0e4a0e6c1c9921e8167009401685b70be5027e0128f2b1eb64c3c00786ab0cba15f4059406996ae16e45ac403b8462349c1188d130b7201a2012c02500761be402bc6a3031500ee012805703f2027c0bd8a210caa1a4c06382f105da00ec01c80c4818f331c7b98cca813f148c012404b8646132c2f2804b00d1009602b80c700e6034454182c313760f040128aeb208620343f4809f00a61794047409f8782410c40582ad0d26326c85680ca804b034402b8a83018e01cc4dd82c322922b0410c86951e8a20144058e970e6e032404f857d02e2032c870802503850346063807300ae07e41eb917901a2088c8a489c681a30eec94c878d0fd20f5c8bc80572332014c2f2808f002e195454740cb87821b8c69e880507364342063c05702f6285432a92fd07ae45e43c68a2101271fa47b0808e80af3a3c063896f006a28541dd92990f161c041eb917914420abc08982311406043404983770d2a015c36c40c79d1e031c50a83d706f64d0c27980530193179400b40c79d1e07e413d803913ee00ec062c6f9182d03062c78ffa816f16e40c540698462021c6834013998602dc66040078b7a0b4479482bf097a2d8c0038069002502d60438532811b040c04640978caa006c35f91c90cba025c14787e30b3a16642d887af09c2048c09740059d72001200bc017000900060008208816703ac00240af81aa0012056c00102dd028e00084fe81430874002409d8002162204bd1550009023e151800480670004019408b80021782043c4b1000901ee03d8004810b0004344407d800231c203cc001232901c63ce800480df000407d40658002493a02cc0012411014e000807880a33d24002404fa37e0012024c0012461010e0008680807f470c002403d9d82001201dc0df000900b60708004804b041c002401d80020bda00dc4f100090066014898d069e26f2008c08f0355002e27585bc80130fc401182af103e03dc0ae400784a601c408b400580b2014c1f9801b000e0014008808b0016140c98d8213012e2b84004400b8032002a009c001018d004604580050992004400982bf0dae07c400087a700a6001c1f9801b023600741f786ef05ee069c3328900803b000400d811b01021e9a009c3ad01ee08c45884011803616fa005c00b22a200b2005c0bf029e0fbc117400580020044003800b0166006c00280ed003a02fc07284c70caa004a00ec001003a004400380b30caa))) (q (q (ReplayFast.packedGroup 5 0x162c006400b801e004400580030352068437c805e801f004400580030706003c141401180061be400881a9002e015c0b140178a46000a008c0030a4600442bc801700ce14c4029809900060f0c1c491ed00ce144406d805500b90046008818a802f01ec03f800b179900463518003078606a490c8011002e47b44488f04802f06a490c800307860df478281e922720f8c7ed80ab056d00462c5813700170034005816d001f1be4001400b8002002c008800d0122026c0a18003001e005c00c821f18a20004001800b001e0034048809b0286005c00c85230022061200cc3c300da0e2445183a90df207ba00bc0030a46004400781a9002e058c05483c306020cec37c83e504c6103200bc011000606a41c4852302c50046006858f000d003e001800f001a1be40b6400f801a000c0608003001e04cc1ef86a507860044972837d0df2095c20640118006003c35283c3026619fc00583571e7e0d548d0400fa68e000a006c0b90005002e00192cf03521be49a380070abe002c7ab806680171a8c00640079ff6000e0018f61000e0fc40d4807f00f603dc005800d0462021c5e18bb70b722f5a006c3f101ee02b48b380db08a20d8c8af400b802e000a003c0031ec2000400389d5000601fc11891491d1e28fc81c8a2c800f003427b80030d520032001c001000604bc003800b13a212844ea400b8002000c09780190002000c003821f0d4a04bc2c18a3f0b6215dc1bc813d001e08c427b858b01423962003c001000604bc0058007004a2752003ce8f000d002e000800700060dec57940078002000c097800702f606dc4ea400787960a940038001000604bc2c181a903ea3c0c2de800b099201ec008808502ad001e1e58007005a08547f581f5027200dc0308063006a0bfc00e929d17de09c4375802e806b00040588003025e160c01a800f0bca012c043803b1a1232b4035810f09ce0a6201bc3cb03ea02c47f58139000e0004001812f0b0600d400785e5006e08ec01d40358002000c09780350d2606fc69e8a2c806b0004001812f072e09da016c0070b8100761cf801c800f13dc05b4003805a001c0d4803509d616f4001803f07e23dfc04484870082120c1c88337019a07c42628045094e336c35280430ce637ea022c6a519be0bec021c655070d00d601681a9006a00fc2de8151103e055a01fc00300cd00d601681a91e0613dc0448041105d00b6003817b005a00d41bd83fd0f121e3474e87e9007e19540ca842d0cee19ec437868d0d22197430684f707e2457c510865f0f9a3c9421481e9041634246738153224500fe003817b003600d41bd8195144100d60038a17006a) (ReplayFast.packedGroup 4 0x163c00740118002000c07f80070b7a162c029858f00161aac08a80891efe0104352927122ea3d4c241854b0cb60b4c32a8e00801f03fc001896b001e101c4b4400f800625c2005c5bd01fe0004007800b003615c41f886f71fa60124009400f8002000c08a800b0036001c2de858f0b160fc47bf8fd3090e0034352854b1a1900360008115004e068c77380648017000400181150056001c2de858f0b16014c35989b5008225ba002c1e90003000c07f8001000a25f403989d4800b0014747800300020014039803313020eec4ba8655012e25ec1e9837107ee49e43c68093025d0016001800112c6008c002800b07de00343f287ed1d3a1c44893812f0b7a000c00089d912c6008c27b8031022604844e885df13a50036000800b07de276400d800d001e13dc04782310caa19e40bd865d1dfd003e0018001022a258a006c0030002258c15780030002002c1f789d90036258c011808f046200c407b864d0cf20a140908083052619744e9834304a20f4c1b880c3067249e421c812e8017000c00089d912c6008c4e7807d00163c0c08e400b8006000400d89630fc61f943d78e9d0af63acc89389d102aa04ba002c003000200144b140078b7a001c2b8803a800f000c0008023021e013411b915f130200e401e89768007000c04680070016)) (q (ReplayFast.packedGroup 2 0x400184f707e2207c0c580f7003e16e4056815c8007000c00080ff000e045400585bd0b1e162c0078e8f07e23dfc7e98487001a152c93880ff00061a9402d8d0d19be006c45f400f8002003c7858001000a002c35c86bd000e16f42c580d30b1e054c0c881ed0b5e12dc00a818e801f045400880070b7a) (ReplayFast.packedGroup 0 0x1c0028001000613dc1f892eb005212ec0a380f70046002401087d0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27760 : (runProg 6 (evenMask 217) (s27760,get4 s27760 0) p27760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h62 h64 h80 h84 h102 h103 h112 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R Z5117 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1641,Z7060,Z1641,Z1641⟩,⟨(R u113 Z2553 113),Z7724,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4198,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1044 29),Z5454,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z7345,Z1840,Z1840⟩,⟨(R u113 Z2927 113),(R Z7847 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4754 u14 14),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3322⟩,⟨⟨Z541,(R Z4929 u103 103),Z541,Z541⟩,⟨Z1442,(R Z6825 u24 24),Z1442,Z1442⟩,⟨Z2257,(R Z7647 u24 24),Z2257,Z2257⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3998,Z35,Z35⟩,⟨Z901,(R (R Z5165 u14 14) u103 103),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7112 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7747 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4331,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1118 u24 24),Z5522,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1861,(R (R Z7409 u16 16) u80 80),Z1861,Z1861⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z401 u80 80),Z4799,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1336,(R Z6454 u24 24),Z1336,Z1336⟩,⟨Z2160,(R (R Z7475 u16 16) u80 80),Z2160,Z2160⟩,Z3385⟩,⟨⟨Z561,Z4972,Z561,Z561⟩,⟨(R u93 Z1484 93),Z6845,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z7663 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u20 20),Z5237,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1765,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1765,Z1765⟩,⟨(R Z2705 u61 61),Z7776,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u102 Z283 102),Z4469,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,(R Z5600 u103 103),Z1167,Z1167⟩,⟨(R u102 Z1956 102),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3049 u124 124)⟩,⟨⟨Z486,(R Z4830 u103 103),Z486,Z486⟩,⟨Z1358,Z6743,Z1358,Z1358⟩,⟨Z2189,(R Z7505 u24 24),Z2189,Z2189⟩,Z3464⟩,⟨⟨(R Z588 u16 16),(R Z5013 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6862 u64 64),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R (R Z7686 u24 24) u64 64),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4149 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),(R Z5286 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1824,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1824,Z1824⟩,⟨(R u56 Z2791 56),Z7806,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z309,(R Z4626 u103 103),Z309,Z309⟩,⟨Z1198,(R Z5681 u103 103),Z1198,Z1198⟩,⟨Z1998,(R (R Z7442 u16 16) u80 80),Z1998,Z1998⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z507,Z4883,Z507,Z507⟩,⟨Z1410,(R (R Z6790 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2229,Z7607,Z2229,Z2229⟩,Z3527⟩,⟨⟨(R Z616 u80 80),(R Z5089 u14 14),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z7706,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z5127 u14 14),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1650,(R (R Z7073 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z7735,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z4210,Z172,Z172⟩,⟨Z1065,(R Z5465 u103 103),Z1065,Z1065⟩,⟨Z1848,Z7362,Z1848,Z1848⟩,(R Z2942 u125 125)⟩,⟨⟨Z357,(R (R Z4760 u14 14) u103 103),Z357,Z357⟩,⟨(R u93 Z1299 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3331⟩,⟨⟨Z545,Z4953,Z545,Z545⟩,⟨(R u84 Z1450 84),Z6829,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2272,(R (R Z7651 u24 24) u64 64),Z2272,Z2272⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,Z5209,Z908,Z908⟩,⟨(R Z1733 u38 38),Z7129,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2614 113),Z7751,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4343,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,(R Z5534 u103 103),Z1128,Z1128⟩,⟨Z1865,(R (R Z7413 u16 16) u80 80),Z1865,Z1865⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R Z405 u80 80),Z4803,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1345,Z6578,Z1345,Z1345⟩,⟨Z2166,(R (R Z7479 u16 16) u80 80),Z2166,Z2166⟩,Z3395⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨(R u93 Z1489 93),Z6849,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z7667 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3654⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,⟨(R u84 Z968 84),Z5247,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1811,(R (R Z7194 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u113 Z2720 113),Z7784,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨(R Z1173 u24 24),Z5610,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1963 102),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u60 Z3060 60)⟩,⟨⟨Z495,Z4839,Z495,Z495⟩,⟨Z1369,Z6771,Z1369,Z1369⟩,⟨Z2209,Z7547,Z2209,Z2209⟩,Z3489⟩,⟨⟨Z594,(R Z5030 u103 103),Z594,Z594⟩,⟨(R u93 Z1531 93),Z6866,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z7691,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4157 u14 14) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1031 84),Z5421,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1828,(R (R Z7300 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u127 Z2831 127),(R Z7816 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z323,Z4734,Z323,Z323⟩,⟨Z1229,Z5711,Z1229,Z1229⟩,⟨Z2002,(R (R Z7446 u16 16) u80 80),Z2002,Z2002⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z511,(R Z4909 u14 14),Z511,Z511⟩,⟨Z1414,(R Z6805 u64 64),Z1414,Z1414⟩,⟨(R Z2236 u111 111),Z7618,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5094 u14 14) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z7710,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5132 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1656 u80 80),(R (R Z7078 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2579 49),Z7739,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4227,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1082 93),(R Z5482 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1852,Z1852⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4770,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1316,(R (R Z6326 u16 16) u80 80),Z1316,Z1316⟩,⟨Z2136,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2136,Z2136⟩,Z3339⟩,⟨⟨Z550,(R Z4958 u103 103),Z550,Z550⟩,⟨(R Z1462 u124 124),Z6833,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u112 Z2281 112),(R Z7655 u24 24),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5215,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1737 u38 38),Z7152,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2628,(R Z7767 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z247,(R Z4390 u103 103),Z247,Z247⟩,⟨Z1139,Z5544,Z1139,Z1139⟩,⟨Z1869,(R (R Z7417 u16 16) u80 80),Z1869,Z1869⟩,(R u60 Z3007 60)⟩,⟨⟨(R u65 Z441 65),Z4813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6630,Z1349,Z1349⟩,⟨Z2177,(R (R Z7483 u16 16) u80 80),Z2177,Z2177⟩,Z3422⟩,⟨⟨Z573,Z4991,Z573,Z573⟩,⟨(R u93 Z1496 93),Z6854,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7671 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4122 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z5258,Z988,Z988⟩,⟨Z1815,(R (R Z7199 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u56 Z2738 56),(R Z7795 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4523 u103 103),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1183,Z5632,Z1183,Z1183⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7434 u16 16) u80 80),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u60 Z3067 60)⟩,⟨⟨Z499,(R Z4851 u103 103),Z499,Z499⟩,⟨Z1390,(R (R Z6782 u16 16) u80 80),Z1390,Z1390⟩,⟨Z2213,(R Z7569 u24 24),Z2213,Z2213⟩,Z3496⟩,⟨⟨Z601,(R Z5060 u14 14),Z601,Z601⟩,⟨Z1553,Z6870,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z7697,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1035 84),Z5432,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1832,(R (R Z7305 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u56 Z2846 56),Z7821,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z332,Z4739,Z332,Z332⟩,⟨(R u84 Z1238 84),(R Z5761 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2040 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z519,(R Z4914 u14 14),Z519,Z519⟩,⟨(R u60 Z1420 60),Z6813,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,(R Z7636 u24 24),Z2242,Z2242⟩,Z3543⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5103 u14 14),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6947 u24 24),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2529 49),Z7715,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3979 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5142 u14 14),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7108 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z7743,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4322,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1102,(R Z5513 u103 103),Z1102,Z1102⟩,⟨Z1856,(R (R Z7404 u16 16) u80 80),Z1856,Z1856⟩,(R u60 Z2962 60)⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨Z1328,(R (R Z6341 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2156,(R (R Z7471 u16 16) u80 80),Z2156,Z2156⟩,Z3357⟩,⟨⟨Z556,Z4967,Z556,Z556⟩,⟨(R u29 Z1473 29),Z6841,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),(R (R Z7659 u24 24) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4051 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5225,Z934,Z934⟩,⟨(R u102 Z1755 102),Z7159,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u84 Z2664 84),Z7772,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z276,Z4430,Z276,Z276⟩,⟨Z1145,Z5566,Z1145,Z1145⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z459,Z4819,Z459,Z459⟩,⟨Z1354,Z6726,Z1354,Z1354⟩,⟨(R Z2184 u110 110),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3437⟩,⟨⟨Z580,Z5002,Z580,Z580⟩,⟨(R u29 Z1502 29),Z6858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u112 Z2478 112),(R Z7678 u24 24),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4138 u14 14),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),(R Z5269 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1820,(R Z7231 u24 24),Z1820,Z1820⟩,⟨(R u102 Z2779 102),Z7800,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z300,(R Z4559 u103 103),Z300,Z300⟩,⟨Z1193,Z5657,Z1193,Z1193⟩,⟨Z1983,(R (R Z7438 u16 16) u80 80),Z1983,Z1983⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z503,Z4861,Z503,Z503⟩,⟨Z1406,(R (R Z6786 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2219,Z7580,Z2219,Z2219⟩,Z3503⟩,⟨⟨Z611,(R (R Z5065 u14 14) u103 103),Z611,Z611⟩,⟨(R u29 Z1564 29),Z6874,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z7702,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩⟩,⟨⟨⟨Z152,(R Z4166 u14 14),Z152,Z152⟩,⟨(R u84 Z1039 84),Z5437,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1836,(R Z7336 u24 24),Z1836,Z1836⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7834,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z347,Z4744,Z347,Z347⟩,⟨Z1254,Z6002,Z1254,Z1254⟩,⟨(R u102 Z2069 102),(R (R Z7454 u16 16) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨Z532,Z4924,Z532,Z532⟩,⟨(R u60 Z1429 60),(R Z6821 u24 24),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2250 60),(R Z7643 u24 24),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3574⟩,⟨⟨Z724,(R Z5108 u14 14),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6975 u24 24),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z7719,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z750,(R (R Z5119 u14 14) u103 103),Z750,Z750⟩,⟨Z1643,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1643,Z1643⟩,⟨(R u113 Z2554 113),Z7730,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4202,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1050 29),(R Z5456 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1845,Z7346,Z1845,Z1845⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z352 u103 103),(R Z4755 u14 14),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3325⟩,⟨⟨Z542,Z4930,Z542,Z542⟩,⟨(R u84 Z1444 84),(R Z6826 u24 24),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2258 60),(R Z7648 u24 24),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3999,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z905 u20 20),(R (R Z5166 u14 14) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7115 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z7748,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,(R Z4338 u103 103),Z189,Z189⟩,⟨(R Z1119 u24 24),(R Z5524 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1862,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1862,Z1862⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z402,Z4800,Z402,Z402⟩,⟨Z1337,Z6522,Z1337,Z1337⟩,⟨Z2162,(R (R Z7476 u16 16) u80 80),Z2162,Z2162⟩,Z3392⟩,⟨⟨Z562,Z4973,Z562,Z562⟩,⟨(R u93 Z1485 93),Z6846,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z7664 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z960 u20 20),(R Z5239 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1770,(R (R Z7191 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u113 Z2708 113),Z7779,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z4471,Z284,Z284⟩,⟨(R Z1169 u24 24),Z5601,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1957 102),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u60 Z3054 60)⟩,⟨⟨Z489,Z4831,Z489,Z489⟩,⟨Z1359,(R Z6747 u64 64),Z1359,Z1359⟩,⟨Z2197,(R Z7509 u24 24),Z2197,Z2197⟩,Z3465⟩,⟨⟨(R Z590 u16 16),Z5014,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1527 93),Z6863,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u112 (R (R Z2487 u80 80) u110 110) 112),Z7688,(R u112 (R (R Z2487 u80 80) u110 110) 112),(R u112 (R (R Z2487 u80 80) u110 110) 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u14 14),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),Z5292,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1825,(R (R Z7296 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u56 Z2793 56),Z7809,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z310,(R Z4627 u103 103),Z310,Z310⟩,⟨Z1199,Z5687,Z1199,Z1199⟩,⟨Z1999,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1999,Z1999⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z508,(R Z4904 u14 14),Z508,Z508⟩,⟨Z1411,(R (R Z6791 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2230,Z7609,Z2230,Z2230⟩,Z3528⟩,⟨⟨(R Z617 u80 80),(R Z5090 u14 14),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z7707,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z5128 u14 14),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1653 u80 80),(R (R Z7074 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),Z7736,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4211,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1070 93),Z5466,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z7375,Z1849,Z1849⟩,Z2946⟩,⟨⟨Z360,(R Z4761 u14 14),Z360,Z360⟩,⟨Z1304,(R (R Z6314 u16 16) u80 80),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3333⟩,⟨⟨Z546,Z4954,Z546,Z546⟩,⟨Z1451,Z6830,Z1451,Z1451⟩,⟨(R u112 Z2273 112),(R Z7652 u24 24),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4011,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z5210,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1734 u38 38),Z7147,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2615 113),(R Z7753 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4346,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5535,Z1133,Z1133⟩,⟨Z1866,(R (R Z7414 u16 16) u80 80),Z1866,Z1866⟩,Z2999⟩,⟨⟨(R u1 Z408 1),(R Z4805 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,Z6589,Z1346,Z1346⟩,⟨Z2170,(R (R Z7480 u16 16) u80 80),Z2170,Z2170⟩,Z3397⟩,⟨⟨Z567,(R Z4983 u103 103),Z567,Z567⟩,⟨(R u93 Z1490 93),Z6850,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z7668 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3656⟩⟩,⟨⟨⟨Z88,(R Z4091 u103 103),Z88,Z88⟩,⟨(R u84 Z969 84),Z5248,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1812 u103 103),(R (R Z7195 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2731 u125 125),Z7785,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u102 Z288 102),Z4515,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1177,Z5611,Z1177,Z1177⟩,⟨(R u102 Z1966 102),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u60 Z3061 60)⟩,⟨⟨Z496,Z4842,Z496,Z496⟩,⟨Z1380,(R Z6778 u64 64),Z1380,Z1380⟩,⟨Z2210,(R Z7551 u64 64),Z2210,Z2210⟩,Z3491⟩,⟨⟨Z595,Z5036,Z595,Z595⟩,⟨(R u93 Z1532 93),Z6867,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4158 u14 14) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1032 84),(R Z5423 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1829,(R (R Z7301 u16 16) u80 80),Z1829,Z1829⟩,⟨(R (R Z2836 u103 103) u120 120),Z7818,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z328,Z4736,Z328,Z328⟩,⟨Z1230,(R Z5725 u103 103),Z1230,Z1230⟩,⟨Z2030,(R (R Z7447 u16 16) u80 80),Z2030,Z2030⟩,(R u127 Z3242 127)⟩,⟨⟨Z512,(R Z4910 u14 14),Z512,Z512⟩,⟨Z1416,(R Z6806 u24 24),Z1416,Z1416⟩,⟨(R Z2237 u111 111),(R Z7633 u24 24),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3538⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5095 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6939 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2525 49),(R Z7711 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3903 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5138 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1657 u80 80),(R (R Z7079 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2587 49),(R Z7740 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z4231,Z178,Z178⟩,⟨(R u93 Z1083 93),Z5488,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z7400 u16 16) u80 80),Z1853,Z1853⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4771,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1321,(R (R Z6330 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2150,(R (R Z7468 u16 16) u80 80),Z2150,Z2150⟩,Z3341⟩,⟨⟨Z551,Z4959,Z551,Z551⟩,⟨(R u29 Z1468 29),(R Z6838 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2283,(R Z7656 u24 24),Z2283,Z2283⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z5216,Z926,Z926⟩,⟨(R u102 Z1749 102),Z7154,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7769,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4398,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1142,Z5545,Z1142,Z1142⟩,⟨Z1870,(R (R Z7418 u16 16) u80 80),Z1870,Z1870⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z446 65),Z4814,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z6642,Z1351,Z1351⟩,⟨Z2178,(R (R Z7484 u16 16) u80 80),Z2178,Z2178⟩,Z3427⟩,⟨⟨Z574,Z4992,Z574,Z574⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6855 u64 64),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2393 45),(R Z7673 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4123 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),(R Z5260 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1817 u103 103),(R (R Z7200 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7797,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u102 Z292 102),Z4527,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1184,Z5653,Z1184,Z1184⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z7435 u16 16) u80 80),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u60 Z3068 60)⟩,⟨⟨Z500,Z4852,Z500,Z500⟩,⟨Z1393,(R (R Z6783 u16 16) u80 80),Z1393,Z1393⟩,⟨Z2214,(R Z7570 u24 24),Z2214,Z2214⟩,Z3498⟩,⟨⟨Z605,(R Z5061 u14 14),Z605,Z605⟩,⟨(R u29 Z1554 29),Z6871,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z7698,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4163 u14 14),Z139,Z139⟩,⟨(R u84 Z1036 84),Z5433,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1833,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1833,Z1833⟩,⟨(R u56 Z2852 56),Z7824,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z334,Z4740,Z334,Z334⟩,⟨(R u84 Z1239 84),(R Z5762 u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u56 Z2049 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z522,(R Z4915 u14 14),Z522,Z522⟩,⟨(R u60 Z1423 60),(R Z6817 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2244,(R Z7638 u24 24),Z2244,Z2244⟩,Z3564⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z5104 u14 14),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1606,(R Z6971 u24 24),Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z7716,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3982,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5149 u14 14) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7109 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z7744,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4326,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1113,Z5514,Z1113,Z1113⟩,⟨Z1858,(R (R Z7405 u16 16) u80 80),Z1858,Z1858⟩,(R u62 Z2965 62)⟩,⟨⟨Z389,(R Z4776 u103 103),Z389,Z389⟩,⟨Z1329,(R (R Z6342 u16 16) u80 80),Z1329,Z1329⟩,⟨Z2157,(R (R Z7472 u16 16) u80 80),Z2157,Z2157⟩,Z3359⟩,⟨⟨Z557,Z4968,Z557,Z557⟩,⟨(R u29 Z1474 29),Z6842,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),(R Z7660 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5228,Z936,Z936⟩,⟨(R u102 Z1756 102),(R Z7166 u64 64),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u84 Z2670 84),Z7773,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u102 Z277 102),Z4431,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1146,Z5587,Z1146,Z1146⟩,⟨(R u102 Z1951 102),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z3042 127)⟩,⟨⟨Z469,Z4820,Z469,Z469⟩,⟨Z1355,(R (R Z6733 u16 16) u80 80),Z1355,Z1355⟩,⟨(R Z2185 u110 110),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3460⟩,⟨⟨Z581,(R Z5004 u103 103),Z581,Z581⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6859,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z7679 u24 24),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4142 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),Z5270,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,Z7245,Z1821,Z1821⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7802 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z304,(R Z4560 u103 103),Z304,Z304⟩,⟨Z1195,(R Z5664 u103 103),Z1195,Z1195⟩,⟨Z1984,(R (R Z7439 u16 16) u80 80),Z1984,Z1984⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z504,Z4862,Z504,Z504⟩,⟨Z1407,(R (R Z6787 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2223,Z7589,Z2223,Z2223⟩,Z3505⟩,⟨⟨(R Z612 u80 80),(R Z5066 u14 14),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),(R Z6877 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z7703,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3773⟩⟩,⟨⟨⟨Z159,(R Z4167 u14 14),Z159,Z159⟩,⟨(R u84 Z1040 84),Z5443,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,(R Z7340 u24 24),Z1837,Z1837⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7836 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),Z4745,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),Z6006,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z7455 u16 16) u80 80),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3318⟩,⟨⟨Z533,Z4925,Z533,Z533⟩,⟨(R u60 Z1432 60),(R Z6822 u24 24),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2251,(R Z7644 u24 24),Z2251,Z2251⟩,Z3575⟩,⟨⟨(R Z745 u16 16),(R Z5109 u14 14),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6979 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z7720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z767,(R Z5120 u14 14),Z767,Z767⟩,⟨Z1645,(R (R Z7071 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2555 113),Z7733,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4203,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1051 29),Z5457,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1846,Z7351,Z1846,Z1846⟩,(R u113 Z2933 113)⟩,⟨⟨Z353,(R Z4757 u14 14),Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3326⟩,⟨⟨Z543,Z4931,Z543,Z543⟩,⟨Z1445,(R Z6827 u24 24),Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R Z7649 u24 24),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R Z5172 u14 14),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7117 u24 24) u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7749,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4339 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1121 u24 24),Z5526,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1863,Z1863⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R Z403 u80 80),Z4801,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1341,Z6558,Z1341,Z1341⟩,⟨Z2164,(R (R Z7477 u16 16) u80 80),Z2164,Z2164⟩,Z3393⟩,⟨⟨Z563,Z4979,Z563,Z563⟩,⟨(R u93 Z1486 93),(R Z6847 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),(R Z7665 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z962,Z5240,Z962,Z962⟩,⟨Z1788,(R (R Z7192 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u113 Z2713 113),Z7782,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4474,Z285,Z285⟩,⟨(R Z1171 u24 24),Z5602,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 Z1960 102),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u60 Z3055 60)⟩,⟨⟨Z491,Z4832,Z491,Z491⟩,⟨Z1360,(R (R Z6749 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2198,Z7526,Z2198,Z2198⟩,Z3467⟩,⟨⟨(R Z591 u16 16),Z5015,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1528 93),Z6864,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z7689,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4151 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),Z5418,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1826,(R (R Z7298 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u56 Z2797 56),Z7813,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z314,Z4651,Z314,Z314⟩,⟨Z1200,(R Z5709 u103 103),Z1200,Z1200⟩,⟨Z2000,(R (R Z7444 u16 16) u80 80),Z2000,Z2000⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z509,(R Z4906 u14 14),Z509,Z509⟩,⟨Z1412,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1412,Z1412⟩,⟨Z2231,Z7610,Z2231,Z2231⟩,Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5091 u14 14),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6936 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2521 113),Z7708,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z5130 u14 14) u103 103),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1654,(R (R Z7075 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u49 Z2576 49),Z7737,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z174,Z4215,Z174,Z174⟩,⟨(R u93 Z1076 93),Z5467,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,(R Z7382 u64 64),Z1850,Z1850⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z366,(R Z4762 u14 14),Z366,Z366⟩,⟨Z1307,(R (R Z6318 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3335⟩,⟨⟨Z547,Z4955,Z547,Z547⟩,⟨(R u84 Z1453 84),Z6831,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u112 Z2275 112),(R Z7653 u24 24),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),Z5211,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1735 u38 38),Z7148,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),Z7754,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4374,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1136,Z5536,Z1136,Z1136⟩,⟨Z1867,(R (R Z7415 u16 16) u80 80),Z1867,Z1867⟩,(R u60 Z3002 60)⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z6590,Z1347,Z1347⟩,⟨Z2171,(R (R Z7481 u16 16) u80 80),Z2171,Z2171⟩,Z3399⟩,⟨⟨Z568,Z4984,Z568,Z568⟩,⟨(R u93 Z1491 93),Z6852,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z7669 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z970 84),Z5251,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1813 u103 103),(R (R Z7196 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,(R Z7786 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z289 102),Z4516,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1180,(R Z5625 u103 103),Z1180,Z1180⟩,⟨(R u102 Z1969 102),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u60 Z3062 60)⟩,⟨⟨Z497,Z4843,Z497,Z497⟩,⟨Z1382,(R (R Z6780 u16 16) u80 80),Z1382,Z1382⟩,⟨Z2211,Z7552,Z2211,Z2211⟩,Z3493⟩,⟨⟨Z599,(R Z5058 u14 14),Z599,Z599⟩,⟨(R u93 Z1534 93),(R Z6868 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z7694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4159 u14 14) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1033 84),Z5424,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1830,(R (R Z7302 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u56 Z2841 56),Z7819,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z329,Z4737,Z329,Z329⟩,⟨(R u84 Z1232 84),(R Z5726 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2036 56),(R (R Z7448 u16 16) u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3244 127)⟩,⟨⟨Z517,(R Z4911 u14 14),Z517,Z517⟩,⟨(R u60 Z1417 60),Z6810,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u111 111),(R Z7634 u24 24),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5096 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z7712,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3974,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5140 u14 14) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1658 u80 80),(R (R Z7080 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2588 49),Z7741,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4318,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1091,Z5510,Z1091,Z1091⟩,⟨Z1854,(R (R Z7402 u16 16) u80 80),Z1854,Z1854⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z382,Z4772,Z382,Z382⟩,⟨Z1322,(R (R Z6334 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2151,(R (R Z7469 u16 16) u80 80),Z2151,Z2151⟩,Z3351⟩,⟨⟨Z554,Z4960,Z554,Z554⟩,⟨(R u29 Z1469 29),Z6839,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u112 Z2286 112),(R Z7657 u24 24),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z5222,Z927,Z927⟩,⟨(R u102 Z1750 102),(R Z7157 u64 64),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7770,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4426,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1143,(R Z5559 u103 103),Z1143,Z1143⟩,⟨Z1871,(R (R Z7420 u16 16) u80 80),Z1871,Z1871⟩,(R Z3025 u63 63)⟩,⟨⟨(R u65 Z447 65),Z4815,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,(R Z6650 u64 64),Z1352,Z1352⟩,⟨Z2182,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3433⟩,⟨⟨Z575,(R Z4994 u103 103),Z575,Z575⟩,⟨Z1500,Z6856,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z7674 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4130 u14 14),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),Z5261,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1818,Z1818⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7798,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u102 Z293 102),Z4531,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1187,(R Z5655 u103 103),Z1187,Z1187⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7436 u16 16) u80 80),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u60 Z3072 60)⟩,⟨⟨Z501,Z4853,Z501,Z501⟩,⟨Z1396,(R (R Z6784 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2217,(R Z7571 u24 24),Z2217,Z2217⟩,Z3500⟩,⟨⟨Z606,(R Z5062 u14 14),Z606,Z606⟩,⟨(R u29 Z1555 29),Z6872,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z7699,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4164 u14 14),Z141,Z141⟩,⟨(R u84 Z1037 84),(R Z5435 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1834,(R Z7334 u24 24),Z1834,Z1834⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7830,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z340,Z4741,Z340,Z340⟩,⟨(R u84 Z1244 84),(R Z5817 u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z528,Z4922,Z528,Z528⟩,⟨Z1425,(R Z6819 u24 24),Z1425,Z1425⟩,⟨(R u60 Z2245 60),(R Z7640 u24 24),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3566⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z5105 u14 14),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6972 u24 24),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2531 49),(R Z7717 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z5150 u14 14),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7110 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z7745,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4327,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,Z5515,Z1114,Z1114⟩,⟨Z1859,(R (R Z7406 u16 16) u80 80),Z1859,Z1859⟩,Z2982⟩,⟨⟨Z395,Z4777,Z395,Z395⟩,⟨Z1330,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1330,Z1330⟩,⟨Z2158,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2158,Z2158⟩,Z3372⟩,⟨⟨Z559,Z4969,Z559,Z559⟩,⟨(R u29 Z1477 29),Z6843,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),(R Z7661 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u20 20),Z5229,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1757 102),(R Z7171 u64 64),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7774,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z281,Z4442,Z281,Z281⟩,⟨Z1147,Z5588,Z1147,Z1147⟩,⟨(R u102 Z1953 102),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u127 Z3043 127)⟩,⟨⟨Z475,Z4827,Z475,Z475⟩,⟨Z1356,(R Z6736 u24 24),Z1356,Z1356⟩,⟨(R Z2187 u110 110),(R Z7501 u24 24),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3462⟩,⟨⟨Z585,Z5005,Z585,Z585⟩,⟨(R u29 Z1505 29),Z6860,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (R Z7681 u24 24) u64 64),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4146 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),Z5271,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,Z7278,Z1822,Z1822⟩,⟨Z2787,Z7803,Z2787,Z2787⟩⟩,⟨⟨Z305,Z4563,Z305,Z305⟩,⟨Z1196,Z5665,Z1196,Z1196⟩,⟨Z1987,(R (R Z7440 u16 16) u80 80),Z1987,Z1987⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z505,(R Z4876 u103 103),Z505,Z505⟩,⟨Z1408,(R (R Z6788 u16 16) u80 80),Z1408,Z1408⟩,⟨Z2224,Z7597,Z2224,Z2224⟩,Z3506⟩,⟨⟨(R Z613 u80 80),(R Z5067 u14 14),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),(R Z6880 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z7704 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3774⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4194,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1041 84),Z5444,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1838,(R Z7341 u24 24),Z1838,Z1838⟩,⟨(R u49 Z2895 49),Z7840,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4751 u14 14),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u112 Z2074 112),(R (R Z7456 u16 16) u80 80),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3319⟩,⟨⟨Z536,Z4926,Z536,Z536⟩,⟨Z1440,(R Z6823 u24 24),Z1440,Z1440⟩,⟨(R u60 Z2252 60),(R Z7645 u24 24),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3579⟩,⟨⟨(R Z746 u16 16),(R Z5115 u14 14),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7022,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z7721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),(R Z5121 u14 14),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1647,(R (R Z7072 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u113 Z2556 113),Z7734,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4209,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1056 29),Z5458,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z7354,Z1847,Z1847⟩,(R u113 Z2934 113)⟩,⟨⟨Z354,(R Z4758 u14 14),Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z6305 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3328⟩,⟨⟨Z544,Z4952,Z544,Z544⟩,⟨(R u84 Z1447 84),(R (R Z6828 u24 24) u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u112 Z2269 112),(R Z7650 u24 24),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z5208,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,Z7120,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z7750,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4342,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,Z5532,Z1125,Z1125⟩,⟨Z1864,(R (R Z7412 u16 16) u80 80),Z1864,Z1864⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z404 u80 80),Z4802,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,Z6574,Z1342,Z1342⟩,⟨Z2165,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2165,Z2165⟩,Z3394⟩,⟨⟨Z564,Z4980,Z564,Z564⟩,⟨(R u93 Z1487 93),Z6848,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7666 u24 24) u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z967 84),Z5241,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1789,(R (R Z7193 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2719 113),Z7783,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4513,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1172 u24 24),(R Z5609 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1962 102),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u60 Z3056 60)⟩,⟨⟨Z492,Z4838,Z492,Z492⟩,⟨Z1368,(R (R Z6764 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2199,Z7534,Z2199,Z2199⟩,Z3488⟩,⟨⟨Z593,(R Z5029 u103 103),Z593,Z593⟩,⟨(R u93 Z1529 93),Z6865,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z7690,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4152 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1030 84),Z5420,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1827,(R (R Z7299 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u127 Z2828 127),(R Z7814 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z320,(R Z4733 u14 14),Z320,Z320⟩,⟨(R u84 Z1228 84),Z5710,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2001,(R (R Z7445 u16 16) u80 80),Z2001,Z2001⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z510,(R Z4907 u14 14),Z510,Z510⟩,⟨Z1413,Z6799,Z1413,Z1413⟩,⟨Z2235,(R Z7611 u64 64),Z2235,Z2235⟩,Z3534⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5092 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7709,Z2522,Z2522⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z830,(R Z5131 u14 14),Z830,Z830⟩,⟨(R Z1655 u80 80),(R (R Z7076 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z7738,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4222 u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1077 93),(R Z5481 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z7383,Z1851,Z1851⟩,(R u60 Z2950 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4769,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1315,(R (R Z6322 u16 16) u80 80),Z1315,Z1315⟩,⟨Z2133,(R (R Z7466 u16 16) u80 80),Z2133,Z2133⟩,Z3337⟩,⟨⟨Z548,Z4956,Z548,Z548⟩,⟨(R u84 Z1456 84),Z6832,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u112 Z2279 112),(R Z7654 u24 24),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),Z5212,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1736,(R Z7151 u64 64),Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z7760,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4378,Z244,Z244⟩,⟨Z1137,(R Z5543 u103 103),Z1137,Z1137⟩,⟨Z1868,(R (R Z7416 u16 16) u80 80),Z1868,Z1868⟩,(R u60 Z3003 60)⟩,⟨⟨(R u65 Z440 65),Z4807,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R Z6626 u64 64),Z1348,Z1348⟩,⟨Z2176,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2176,Z2176⟩,Z3417⟩,⟨⟨Z569,Z4985,Z569,Z569⟩,⟨(R u93 Z1493 93),Z6853,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z7670 u24 24),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z5252,Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R Z7197 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7788,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z290,(R Z4522 u103 103),Z290,Z290⟩,⟨Z1181,(R Z5626 u103 103),Z1181,Z1181⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u60 Z3066 60)⟩,⟨⟨Z498,Z4849,Z498,Z498⟩,⟨Z1383,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1383,Z1383⟩,⟨Z2212,(R Z7568 u24 24),Z2212,Z2212⟩,Z3495⟩,⟨⟨Z600,(R Z5059 u14 14),Z600,Z600⟩,⟨(R Z1552 u126 126),Z6869,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2508 113),(R Z7696 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4161 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1034 84),Z5425,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1831,(R (R Z7303 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u56 Z2843 56),Z7820,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z331,Z4738,Z331,Z331⟩,⟨(R u84 Z1233 84),Z5732,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2037,(R (R Z7449 u16 16) u80 80),Z2037,Z2037⟩,(R u127 Z3246 127)⟩,⟨⟨Z518,(R (R Z4913 u14 14) u103 103),Z518,Z518⟩,⟨Z1419,Z6811,Z1419,Z1419⟩,⟨(R Z2240 u111 111),(R Z7635 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3542⟩,⟨⟨Z714,(R Z5102 u14 14),Z714,Z714⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6944 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2528 49),Z7713,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3978 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5141 u14 14),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z7742,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z4319,Z180,Z180⟩,⟨Z1095,Z5511,Z1095,Z1095⟩,⟨Z1855,(R (R Z7403 u16 16) u80 80),Z1855,Z1855⟩,(R u60 Z2961 60)⟩,⟨⟨Z385,Z4773,Z385,Z385⟩,⟨Z1327,(R (R Z6338 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2152,(R (R Z7470 u16 16) u80 80),Z2152,Z2152⟩,Z3352⟩,⟨⟨Z555,Z4966,Z555,Z555⟩,⟨(R u29 Z1470 29),Z6840,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2292 u124 124),(R Z7658 u24 24),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4050 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z5224,Z929,Z929⟩,⟨(R u102 Z1751 102),Z7158,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7771,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z275,Z4427,Z275,Z275⟩,⟨Z1144,(R Z5560 u103 103),Z1144,Z1144⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z455,Z4816,Z455,Z455⟩,⟨Z1353,(R Z6719 u24 24),Z1353,Z1353⟩,⟨(R Z2183 u110 110),(R (R Z7486 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3434⟩,⟨⟨Z579,Z4995,Z579,Z579⟩,⟨(R u29 Z1501 29),Z6857,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7675 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4134 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),Z5262,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1819,(R Z7215 u24 24),Z1819,Z1819⟩,⟨(R u102 Z2770 102),Z7799,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z294,(R Z4557 u103 103),Z294,Z294⟩,⟨Z1190,Z5656,Z1190,Z1190⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7437 u16 16) u80 80),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z502,(R Z4860 u103 103),Z502,Z502⟩,⟨Z1402,(R (R Z6785 u16 16) u80 80),Z1402,Z1402⟩,⟨Z2218,(R Z7575 u24 24),Z2218,Z2218⟩,Z3501⟩,⟨⟨Z607,(R Z5063 u14 14),Z607,Z607⟩,⟨(R u29 Z1556 29),(R Z6873 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z7700,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩⟩,⟨⟨⟨Z146,(R Z4165 u14 14),Z146,Z146⟩,⟨(R u84 Z1038 84),Z5436,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1835,(R Z7335 u24 24),Z1835,Z1835⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7831 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z343,(R Z4743 u103 103),Z343,Z343⟩,⟨(R Z1251 u120 120),Z5994,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R (R Z7453 u16 16) u80 80),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z531,Z4923,Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z6820 u24 24),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2246,(R (R Z7642 u24 24) u64 64),Z2246,Z2246⟩,Z3572⟩,⟨⟨(R Z722 u110 110),(R (R Z5107 u14 14) u103 103),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6973 u24 24),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z7718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z900,(R Z5151 u14 14),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7111 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z7746,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4330,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1117 u24 24),Z5521,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R (R Z7407 u16 16) u80 80),Z1860,Z1860⟩,Z2992⟩,⟨⟨Z398,Z4778,Z398,Z398⟩,⟨Z1333,(R Z6450 u24 24),Z1333,Z1333⟩,⟨Z2159,(R (R Z7474 u16 16) u80 80),Z2159,Z2159⟩,Z3375⟩,⟨⟨Z560,(R Z4971 u103 103),Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z6844,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2301 45),(R Z7662 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z958 u20 20),Z5236,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R (R Z7173 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u49 Z2682 49),(R Z7775 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4443,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1148,Z5598,Z1148,Z1148⟩,⟨(R u102 Z1954 102),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u127 Z3044 127)⟩,⟨⟨Z483,Z4828,Z483,Z483⟩,⟨Z1357,Z6741,Z1357,Z1357⟩,⟨(R Z2188 u110 110),(R Z7503 u24 24),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3463⟩,⟨⟨(R Z586 u16 16),Z5006,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6861,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z7685 u24 24),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4147 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R Z5285 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,(R (R Z7294 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u56 Z2790 56),Z7805,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z308,(R Z4623 u103 103),Z308,Z308⟩,⟨Z1197,Z5666,Z1197,Z1197⟩,⟨Z1996,(R (R Z7441 u16 16) u80 80),Z1996,Z1996⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z506,(R Z4877 u103 103),Z506,Z506⟩,⟨Z1409,(R (R Z6789 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2225,Z7605,Z2225,Z2225⟩,Z3517⟩,⟨⟨(R Z614 u80 80),(R Z5088 u14 14),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6882 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z7705,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3806⟩⟩,⟨⟨⟨Z163,Z4195,Z163,Z163⟩,⟨Z1042,Z5447,Z1042,Z1042⟩,⟨Z1839,Z7344,Z1839,Z1839⟩,⟨(R u113 Z2921 113),(R Z7841 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4753 u14 14),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1281 93),(R Z6166 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R (R Z7458 u16 16) u80 80),Z2083,Z2083⟩,Z3320⟩,⟨⟨Z539,Z4927,Z539,Z539⟩,⟨(R u84 Z1441 84),(R Z6824 u24 24),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2256 60),(R Z7646 u24 24),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3589⟩,⟨⟨(R Z747 u16 16),(R Z5116 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7053 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2552 113),Z7723,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27760 ok27760)
