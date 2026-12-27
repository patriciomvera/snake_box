import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 774704902915325980) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 12214452278) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 91269531746326) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432581) (lf 89620667285532) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 15033303136) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 135255500439656) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 917539) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 8265006128515753967656) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 14496522328) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662549) (lf 8781623070961850581072) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447000599) (lf 6346382606463792283672) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 11543642156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 7674737322161552801800) (lf 5973401685) (lf 5973401685)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3539287) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 7822239228152575868956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 963875879145553984) (lf 1548443) (lf 1548443)) (node (lf 141302345490641) (lf 9076870023447705403414) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624270987) (lf 783720904101576748) (lf 13624270987) (lf 13624270987)) (node (lf 7046897705) (lf 105563719991326) (lf 7046897705) (lf 7046897705)) (node (lf 126458200121478) (lf 698139315498287116) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638249700) (lf 8707755005684329529380) (lf 15638249700) (lf 15638249700))) (node (node (lf 114358941237384) (lf 711647910793822224) (lf 114358941237384) (lf 114358941237384)) (node (lf 3154452497) (lf 8265105207707556298792) (lf 3154452497) (lf 3154452497)) (node (lf 12544308438262711230546) (lf 1044925283906158628) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7986913385) (lf 9076897081329353392216) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532435) (lf 7895981166252251250712) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 954858784151928878) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 8781695088973470040072) (lf 5973286937) (lf 5973286937)) (lf 3359007))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 963856087936237596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559213) (lf 7516831816) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 130853024677926) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 12080021539) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 10403037198) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 7969930289725995352120) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 783705507516235792) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1071965573368102982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140753864851676)) (node (node (lf 31337759301641) (lf 105563317338136) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 819754093462863924) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 82472901722126) (lf 778267) (lf 778267)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 6346436652957855711262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 14362001484) (lf 12953575607) (lf 12953575607)) (node (lf 1908965) (lf 118761215164496) (lf 1908965) (lf 1908965))) (node (node (lf 43432789794823) (lf 589891) (lf 43432789794823) (lf 43432789794823)) (node (lf 95119232770189) (lf 783718701655769128) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 738675561106538518) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211049) (lf 8781587036667273412678) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136316053) (lf 79172353982480) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 94565516771372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 101164197019656) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953443865) (lf 12080234548) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 1153035863346249742) (lf 6510321741) (lf 6510321741)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606860) (lf 6715398554930970476572) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 117659958689846) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 118757322850326) (lf 14967038111) (lf 14967038111))) (node (node (lf 6198790635083801870468) (lf 783715955963707422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 810734799445983262) (lf 57727112241189) (lf 57727112241189)) (node (lf 1736836) (lf 10402988040) (lf 1736836) (lf 1736836)) (node (lf 16577847527) (lf 134156391448686) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 6641512492847125954576) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 92366493515816) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712272) (lf 15972810779) (lf 1712272) (lf 1712272)) (node (lf 134705544077493) (lf 8781695128555888640080) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 819750794927980590) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 9076689871766028861448) (lf 5973401673) (lf 5973401673)) (lf 3277079))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 864776895462899740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 8265096213702441074752) (lf 1466539) (lf 1466539)) (node (lf 9445746397716005191888) (lf 108862657576996) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 24740957888523) (lf 11543085091) (lf 24740957888523) (lf 24740957888523)) (node (lf 92919941079177) (lf 86866653708318) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453641) (lf 747682759690207244) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638233256) (lf 8560118003799113007142) (lf 15638233256) (lf 15638233256))) (node (node (lf 12013707411) (lf 6346436645261274316816) (lf 12013707411) (lf 12013707411)) (node (lf 7583686673) (lf 123156577386536) (lf 7583686673) (lf 7583686673)) (node (lf 12544308438262711230484) (lf 1107975678689460260) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986815033) (lf 1153051262549065832) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 95667712540696) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 95665028448302) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 78074720927756) (lf 123709622493337) (lf 123709622493337)) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 95119098552453) (lf 963856087936253980) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058205) (lf 14362001480) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 114361557975096) (lf 1990891) (lf 1990891))) (node (node (lf 702640716170477700) (lf 864791194952532022) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15772000427) (lf 123155906297886) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688531386380) (lf 972862741193359374) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856897103) (lf 1153035866164822072) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46732801187861) (lf 7822230214356251344912) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 819749695282135084) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 1071984265065775208) (lf 65426915254295) (lf 65426915254295)) (lf 134156258083004)) (node (node (lf 48929945329673) (lf 1008889885857775640) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558569) (lf 100067638165556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 114358739402766) (lf 1827037) (lf 1827037)) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059377319) (lf 8264898036627138740254) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 14227767374) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 134154378182736) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 1335372) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739076749) (lf 810740297138339880) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 972862741730230294) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 8707836089169320017990) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283269) (lf 1008885487811264528) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 963864884029259820) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 127552476479496) (lf 135804250415255) (lf 135804250415255)) (lf 3260681)) (node (node (lf 119309428007049) (lf 711654508132024348) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719541) (lf 12080513076) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 82473304375316) (lf 6241755165) (lf 6241755165)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 7895990175650529263644) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516139) (lf 963875879145504832) (lf 516139) (lf 516139)) (node (lf 12986944728738600517712) (lf 6789140491931134230550) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756688309946753158) (lf 10603749406) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57727112241161) (lf 819742001116659742) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 828747552714588168) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 17181868148) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957257) (lf 7895891089861657165840) (lf 5435957257) (lf 5435957257)) (node (lf 1071961176664260750) (lf 954855485617061928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 16510050422) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8781713142954398154832) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 6641584554839210524696) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 864786791067549742) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 8781587002582412951560) (lf 6510288981) (lf 6510288981)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 8265006121918684200988) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 117660629778496) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909264) (lf 129753378816036) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 42334217707533) (lf 864786796906020910) (lf 42334217707533) (lf 42334217707533)) (node (lf 128105521160357) (lf 954849988058923038) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 1044920335097200652) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 8560262118987189125158) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 4362444817) (lf 8264925065921484406828) (lf 4362444817) (lf 4362444817)) (node (lf 14295916693) (lf 1071947981182058534) (lf 14295916693) (lf 14295916693)) (node (lf 7852466233) (lf 1153055660595642472) (lf 7852466233) (lf 7852466233))) (node (node (lf 7896026205551489900690) (lf 7084369463003828371480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 116559910174766) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687640) (lf 129751768203276) (lf 123159866687640) (lf 123159866687640)) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 125905692565637) (lf 8265096193911231774748) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548445) (lf 123151745400908) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 17181376568) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 963875879145439267) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1098963530759962638) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040935654) (lf 8781695115361749106744) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108257235091) (lf 864770298124697616) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 819749697698054188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 140753461534830) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 10330573028832560988180) (lf 83570400542744) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 98961147363380) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 17181032462) (lf 1827027) (lf 1827027)) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 783715955561054232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 774706002426953758) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 917582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 129756868477016) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 1335374) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763674252) (lf 819747496393097256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434513) (lf 11141341222) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 1153040265150922822) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230218758660702340) (lf 1008885487811280912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 7896161321232462676012) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 17180983304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457291)) (node (node (lf 972878684850667656) (lf 86871887822876) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810645) (lf 114359142055956) (lf 1810645) (lf 1810645)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 810733699665920028) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 1008911876090331200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457315920) (lf 7969930271034297679894) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 819747502097350696) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 7822284265248361283614) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 1071941932593037320) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161865) (lf 8560036937906308562980) (lf 7584161865) (lf 7584161865))) (node (node (lf 114908697059465) (lf 702640711807500304) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362461229) (lf 7896161319033439420456) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 9003056061838852423768) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834823) (lf 8264898033328603856920) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 8707836055084459556872) (lf 5973385241) (lf 5973385241)) (lf 3391773))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 1466531) (lf 85769423749148) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 5235114056) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 95668451278894) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936279962468516) (lf 10603839518) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532535098593321030) (lf 1107970729880502284) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129722712141) (lf 1153052357631524902) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 29138736029715) (lf 774698308261478416) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583834153) (lf 810742496027377708) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771093) (lf 891813891691561016) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693417238545760312) (lf 1153056760912593012) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 7305649320498383061004) (lf 761931) (lf 761931)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 117658213859356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592287) (lf 1008922871206674508) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 129755660517446) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 12885450816) (lf 43432789811215) (lf 43432789811215)) (node (lf 3020201997) (lf 94569274638376) (lf 3020201997) (lf 3020201997)) (node (lf 100948774286038799349235726) (lf 891797948303196180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040902830) (lf 9076897063737167347768) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339658901) (lf 105562780467216) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 8265006130714777223212) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 82472499068936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293443)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 98961281613876) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 7969885230639977381902) (lf 1728667) (lf 1728667)) (lf 3391803))) (node (node (node (lf 79791760605869320014209028) (lf 10939990040) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6715398561535624495238) (lf 7084333437505344225310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 14227996756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 17181638744) (lf 7449927751) (lf 7449927751))) (node (node (lf 783705509597364358) (lf 14228414548) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154436111) (lf 864783492264230952) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395921) (lf 13288824902) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1153049061244076102) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140563) (lf 1008885488885170192) (lf 17044108140563) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 963864885774172204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 7969741112153366380552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 221195) (lf 756690506821730332) (lf 221195) (lf 221195)) (node (lf 101716973658265) (lf 12214435894) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510338135) (lf 17181081620) (lf 6510338135) (lf 6510338135)) (lf 3490121))))) (node (node (node (node (node (lf 548871) (lf 3539277) (lf 548871) (lf 548871)) (node (lf 1286173) (lf 7822194192156302082076) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 8265096208204882935862) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6375989279) (lf 101165136543766) (lf 6375989279) (lf 6375989279))) (node (node (lf 92918464454789) (lf 89620667564060) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 783713204097630238) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 698134917183275016) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 17181769832) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 1335408) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 864783494948585512) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 15570526312) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662517) (lf 9002983999846767853648) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832446984211) (lf 7084252369413516525592) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 7084360467899201519662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603545) (lf 7969885227341442498568) (lf 48934106603545) (lf 48934106603545)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 7896026204447548293148) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 1008911876090347584) (lf 1564851) (lf 1564851)) (node (lf 123709890961617) (lf 1153052356557783062) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 783720897659125804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766601) (lf 86866519457822) (lf 7046766601) (lf 7046766601)) (node (lf 126458200121478) (lf 698140415009931276) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108541542568) (lf 8560262117887677497380) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114358941221000) (lf 711647911062257680) (lf 114358941221000) (lf 114358941221000)) (node (lf 7583686697) (lf 963862686750916648) (lf 7583686697) (lf 7583686697)) (node (lf 12544200349672429731860) (lf 1062939682415673380) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986913369) (lf 1153055659521900632) (lf 7986913369) (lf 7986913369))) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 11677564974) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 9076842994153359736840) (lf 123709622509781) (lf 123709622509781)) (lf 3408159))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 1008892084881031196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 639048) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 135251071254566) (lf 1925351) (lf 1925351))) (node (node (lf 95118293082253) (lf 12080930868) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485291) (lf 963857189192777758) (lf 3154485291) (lf 3154485291)) (node (lf 15705137290) (lf 738675560569667598) (lf 15705137290) (lf 15705137290)) (node (lf 130307833233580) (lf 8560226100085774745656) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29138736029701) (lf 95667175669776) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691421747) (lf 810742498443296812) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1098987171132375110) (lf 1761367) (lf 1761367)) (lf 140753864851644)) (node (node (lf 48929945346057) (lf 83570400493592) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813353) (lf 7822239241346715402292) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 7969669057857863204878) (lf 680011) (lf 680011)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 6420223629252828135454) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 123152819290188) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 127557308317776) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 116553870311491) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125925) (lf 95668786282536) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434573) (lf 747682760361295894) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211025) (lf 9076734941847163109446) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516339626117) (lf 9664266256) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593222676) (lf 11543314476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 108860778528776) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 119309428007063) (lf 10201464856) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543145) (lf 116560312827956) (lf 4362543145) (lf 4362543145)) (node (lf 6510321693) (lf 8560262105793049591822) (lf 6510321693) (lf 6510321693)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 7084333436405832597532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499739) (lf 123157516910646) (lf 499739) (lf 499739)) (node (lf 123160269340830) (lf 127553416003606) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 684626317392527492) (lf 819744752982736926) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825541159) (lf 810734799580200990) (lf 3825541159) (lf 3825541159)) (node (lf 1867908) (lf 9127813128) (lf 1867908) (lf 1867908)) (node (lf 16040911047) (lf 135255903092846) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957263) (lf 6715299469142098378768) (lf 5435957263) (lf 5435957263)) (node (lf 855780147877691534) (lf 11274879016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034097808) (lf 15973179502) (lf 15034097808) (lf 15034097808)) (node (lf 1103514964915290292) (lf 9003056057440805912656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517546404981246148614) (lf 6641539518842936737816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 1153030365385375752) (lf 48934106505241) (lf 48934106505241)) (lf 3293463))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 999903581552459918) (lf 864776895597117468) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 954868681635692608) (lf 1466523) (lf 1466523)) (node (lf 1013431976714764496) (lf 114360215797796) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143932939) (lf 11544059948) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716168335497) (lf 954849988058906654) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 828747552983023628) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 8560181054193896308774) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 6420223621556246741008) (lf 14161191059) (lf 14161191059)) (node (lf 4362444841) (lf 11275206696) (lf 4362444841) (lf 4362444841)) (node (lf 14564368595) (lf 140748495478820) (lf 14564368595) (lf 14564368595)) (node (lf 7986683961) (lf 9076870068527682142312) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782145159) (lf 6715425574329711493144) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 11677581358) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 90169349013516) (lf 123159866687700) (lf 123159866687700)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 85769423798300) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548469) (lf 15033172040) (lf 1548469) (lf 1548469)) (node (lf 1925283) (lf 118759604551736) (lf 1925283) (lf 1925283))) (node (node (lf 774698310208405636) (lf 963870381587324982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452171) (lf 10604118046) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1044920335231418382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 8560262128882793775160) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83418980840614172431630340) (lf 98965710602256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388627) (lf 819749695416352812) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 140753058619496) (lf 65426781003847) (lf 65426781003847)) (lf 17248821441)) (node (node (lf 48932092846101) (lf 83570400526360) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558553) (lf 864790089333997620) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 118756785979406) (lf 1810643) (lf 1810643)) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218610196615) (lf 756691606333358110) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819226783) (lf 14362001486) (lf 12819226783) (lf 12819226783)) (node (lf 2007269) (lf 135253889826896) (lf 2007269) (lf 2007269))) (node (node (lf 87420906365063) (lf 622659) (lf 87420906365063) (lf 87420906365063)) (node (lf 846771849111306380) (lf 7822230227550390878248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523123217) (lf 1071941933532561430) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488510992464) (lf 8781623065464292442182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641530511650192507012) (lf 79172354015248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 11543347244) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 130851011411976) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 7822131141761518780444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974313) (lf 864791188845625398) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305045) (lf 91269397528596) (lf 15101305045) (lf 15101305045)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 8264925057125391384604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516123) (lf 12885491776) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 6789149499130388987926) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756688309946753156) (lf 774711505823563816) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3825541157) (lf 100066161770526) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 891797947497889800) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 17181884534) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389073414974177288) (lf 684626315713904656) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071961176664227982) (lf 1008898681950814248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 16509788278) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 1153056758496673872) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301511) (lf 7084306412609045069848) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 7822284274044454305838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 9076734907762302648328) (lf 53332287332377) (lf 53332287332377)) (lf 3424537))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 1351843) (lf 864776897878818844) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 1008911877164236864) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214430691536) (lf 130852890460196) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957888517) (lf 95662612267043) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447385737) (lf 963857187447881758) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 1062934733606715404) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 8781623047872106397734) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 6420241635954756255760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834157) (lf 783720900679024684) (lf 7583834157) (lf 7583834157)) (node (lf 134705007239381) (lf 1098969578946330662) (lf 134705007239381) (lf 134705007239381)) (node (lf 7047159865) (lf 1153056760107286632) (lf 7047159865) (lf 7047159865))) (node (node (lf 7896026202252887867526) (lf 8264961083723387158552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 963865985285799982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866671256) (lf 135249326424076) (lf 123159866671256) (lf 123159866671256)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 954848890426392604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 7516831820) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 114362497499206) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 963875879145463872) (lf 1171471) (lf 1171471)) (node (lf 3020251173) (lf 7895981175048344272936) (lf 3020251173) (lf 3020251173)) (node (lf 61028331806735) (lf 1107970730014720014) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 9003056044246666379320) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 864770298393133072) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 76974940848136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3219847)) (node (node (lf 84628054252196339615170568) (lf 10201186328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 954862082686779444) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 7969741115451901263886) (lf 1827019) (lf 1827019)) (lf 3506487))) (node (node (node (lf 79791760605864921497911300) (lf 83567716098072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774343) (lf 774706002561171486) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197744825) (lf 117661971955796) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 130856380121176) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 639043) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 8264961092519480180776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 11141079078) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8707908146763358076998) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 9664315408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025317) (lf 8265096202707324796972) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 7969732104954111623176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522827)) (node (node (lf 972878684850651272) (lf 6420223628153316507676) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 12214403126) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832803997) (lf 118757188632596) (lf 14832803997) (lf 14832803997)) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 7896017197248293535772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 105560633081920) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 8560262110191096102934) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 92369916395560) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999397) (lf 7896071241543333707806) (lf 57728185999397) (lf 57728185999397)) (node (lf 15436792007) (lf 1098963530357309448) (lf 15436792007) (lf 15436792007)) (node (lf 7584161833) (lf 8560118002699601379364) (lf 7584161833) (lf 7584161833))) (node (node (lf 114908697043081) (lf 7822122127965194256400) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154485265) (lf 8265096200508301541416) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 828752501791981604) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 9076843038133824847960) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879239) (lf 92369177608216) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957927) (lf 95662746697774) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 9076770936559321677832) (lf 6510288969) (lf 6510288969)) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 10469572636) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 7516815432) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743115) (lf 11678277678) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044928033423917192) (lf 7896161313535881281566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 140747891376140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 7969885253729721565240) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004465171) (lf 94567664025616) (lf 29139004465171) (lf 29139004465171)) (node (lf 7583637521) (lf 810742496161595436) (lf 7583637521) (lf 7583637521)) (node (lf 16443482325) (lf 1098979474550980664) (lf 16443482325) (lf 16443482325)) (lf 1007731)) (node (node (lf 13745439023113) (lf 7896071238244798824472) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 11677859886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 8707691942095406694412) (lf 778323) (lf 778323)) (lf 3178801))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1008892085954936860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 14227767372) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 130855172161606) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 5235081283) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315234853) (lf 7084333443002902364200) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929465358) (lf 1044920335634071572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 1153056756886061112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 79169938063376) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 864785693971841068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215052822) (lf 7969669054559328321544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326211)) (node (node (lf 101715094462613) (lf 963853890657894424) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638497305) (lf 98963563315252) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 8560181040999756775438) (lf 1663131) (lf 1663131)) (lf 3440955))) (node (node (node (lf 84122371432583) (lf 10201096216) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 783713201815928862) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922748) (lf 1008923971792142422) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 129757942218856) (lf 7449927719) (lf 7449927719))) (node (node (lf 783713206245908618) (lf 14227767363) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7449468967) (lf 864783492532666408) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 13288562758) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679221) (lf 8781713137456840015942) (lf 7852679221) (lf 7852679221))) (node (node (lf 17044108140551) (lf 123154966773776) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 7674674271766769500168) (lf 1777753) (lf 1777753)) (lf 3375377)) (node (node (lf 1286299) (lf 92369446043676) (lf 1286299) (lf 1286299)) (node (lf 106115288604825) (lf 954863182198456374) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338127) (lf 7674674278363839266836) (lf 6510338127) (lf 6510338127)) (lf 3375437))))) (node (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 10478164980977407000588) (lf 7895981168451274506268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845361676440) (lf 116560447045686) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101321431) (lf 108861718052886) (lf 15101321431) (lf 15101321431))) (node (node (lf 92919001325701) (lf 10940022812) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751782949) (lf 95668115193886) (lf 2751782949) (lf 2751782949)) (node (lf 680003) (lf 698136016694919176) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 135255768875116) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973581) (lf 917571) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971431) (lf 105564391079976) (lf 131403384971431) (lf 131403384971431)) (node (lf 1835217) (lf 15570264168) (lf 1835217) (lf 1835217)) (node (lf 16443547829) (lf 1153040265822011472) (lf 16443547829) (lf 16443547829))) (node (node (lf 30238650327047) (lf 702645109854011416) (lf 30238650327047) (lf 30238650327047)) (node (lf 1499191) (lf 810743595539005486) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 8560181037701221892104) (lf 6510288983) (lf 6510288983)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 8264961085922410414108) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 105560633098304) (lf 1564843) (lf 1564843)) (node (lf 141302345474257) (lf 91270471270436) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 864785697394393132) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 86866653675550) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 10403020812) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542568) (lf 8781695104366632828964) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 7822131135164449013776) (lf 1543675923) (lf 1543675923)) (node (lf 4362461201) (lf 117659019165736) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726248130400632852) (lf 1071946881670430756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 1153056759033544792) (lf 7986913337) (lf 7986913337))) (node (node (lf 100615985488007) (lf 783709902878392344) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 963865983540903982) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441764505) (lf 1153049057083326472) (lf 119311441764505) (lf 119311441764505)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 85769423781916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581245) (lf 116555749425224) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 17181229094) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 117658348077086) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285802504266) (lf 747682759824424974) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1957999) (lf 8781587028970692018232) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 7084360451406527102992) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 98967589650476) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 1107994370387132486) (lf 65426915254343) (lf 65426915254343)) (lf 140753864720572)) (node (node (lf 48932092846103) (lf 10201137176) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 7896026217641687826484) (lf 31339772813337) (lf 31339772813337)) (node (lf 679963) (lf 91268994875406) (lf 679963) (lf 679963)) (lf 3391797))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 756691604051656734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 15033172044) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 129756331606096) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 123151745384515) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130303739125901) (lf 7084360464600666636328) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 828744803063103510) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194665) (lf 1153035867104346182) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525670533) (lf 79170072313872) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740197) (lf 94563235102764) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 114358336749576) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 101715094446217) (lf 6420178592157042720796) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 117659824472116) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 8781623034677966864398) (lf 6241820749) (lf 6241820749)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 783712102170083356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1007677) (lf 12214730806) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 135249997512726) (lf 1843297) (lf 1843297))) (node (node (lf 756683911430455428) (lf 86866250981406) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782921) (lf 810734801861902366) (lf 2751782921) (lf 2751782921)) (node (lf 15302557828) (lf 738675560167014408) (lf 15302557828) (lf 15302557828)) (node (lf 16040911015) (lf 17181818990) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 684626313029550096) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664260774) (lf 1008898681950797864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15034097808) (lf 15972917358) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 9076843033735778336848) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301523) (lf 7822131139562495524888) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258023) (lf 8264961095818015064110) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 7969930263337716285448) (lf 5973401625) (lf 5973401625)) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 7822284264148849655836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 118758262374436) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 24740957921293) (lf 11543273516) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160359) (lf 86868935409694) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 891797947766325260) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 9076689888258703278118) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 7084306408210998558736) (lf 12013723795) (lf 12013723795)) (node (lf 3020234769) (lf 6641611587432091074604) (lf 3020234769) (lf 3020234769)) (node (lf 134704738771155) (lf 891803996086911014) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852597337) (lf 1153052362060709992) (lf 7852597337) (lf 7852597337))) (node (node (lf 6715326495144419672198) (lf 7084360455804573614104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 8265096203806836424750) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638552) (lf 114358605185036) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 10469621788) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 917576) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 127555697705016) (lf 1990819) (lf 1990819))) (node (node (lf 774704907479523466) (lf 12215148598) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15772016811) (lf 6420241649148895789096) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285802504204) (lf 1071941932995690510) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13503521126143666995246) (lf 9002983986652628320312) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 819734302119346192) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308953267) (lf 7896026213243641315372) (lf 16308953267) (lf 16308953267)) (node (lf 47834326425623) (lf 1099009161364930670) (lf 47834326425623) (lf 47834326425623)) (lf 17248813248)) (node (node (lf 48932092846089) (lf 10201169944) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 864790089602433076) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 10939924496) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338443943) (lf 92369580261406) (lf 127005338443943) (lf 127005338443943)) (node (lf 864796144030826654) (lf 123152819290190) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547813) (lf 17181573200) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 116553870327875) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674276) (lf 810740299420041256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192783) (lf 1107970730551590934) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 9002983994349209714758) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822122132367603810436) (lf 9664299024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 94565516820524) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 134149546344456) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 972861642219094152) (lf 8264852999531353325596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974297) (lf 864791189114060854) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843421) (lf 101165002326036) (lf 1843421) (lf 1843421)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 783712104586002460) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1007679) (lf 105558351380544) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 9076626829067826954262) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 783718697226534947) (lf 1006739467) (lf 1006739467)) (node (lf 2751766537) (lf 864777994706092062) (lf 2751766537) (lf 2751766537)) (node (lf 98531217785703672605851654) (lf 972862740790706184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 6789149506826970382372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 83572547584016) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 92366493564968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 2097307) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 8707908156658962727000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985504407) (lf 7822176175558769311768) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1153035862943596552) (lf 5973385289) (lf 5973385289)) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 105563585773596) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 123158187999296) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 135250937036836) (lf 843843) (lf 843843))) (node (node (lf 42334217805837) (lf 95668450983982) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160329) (lf 1008893184392675358) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 1071941932861472780) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071986469458493610) (lf 9076770953051996094502) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1220629) (lf 7084324422609508073488) (lf 1220629) (lf 1220629)) (node (lf 7583670289) (lf 95669054717996) (lf 7583670289) (lf 7583670289)) (node (lf 16443449557) (lf 1107976778201088038) (lf 16443449557) (lf 16443449557)) (node (lf 1693418338862694456) (lf 1153052362329145452) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 17181016076) (lf 778333) (lf 778333)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3309943) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 116558702215196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 639052) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 118760544075846) (lf 7852597349) (lf 7852597349))) (node (node (lf 43431850270731) (lf 105564055928896) (lf 43431850270731) (lf 43431850270731)) (node (lf 24741897609229) (lf 8264916056523206393896) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 10403086356) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 9076843020541638803512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 7822284257551779889168) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 864785691555921964) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 78074452492296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227907)) (node (node (lf 10330573028832560988168) (lf 7896161310237346398232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 98963563282484) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826971) (lf 1153012773601722382) (lf 1826971) (lf 1826971)) (lf 3522871))) (node (node (node (lf 79791760605869319544422404) (lf 963853888912908312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059360903) (lf 774706004842872862) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 1008922872280514644) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 134154915053656) (lf 7047274567) (lf 7047274567))) (node (node (lf 6420178585566483398790) (lf 963886874261880899) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763625100) (lf 819747498674798632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 12349300792) (lf 62127843418185) (lf 62127843418185)) (node (lf 16309182643) (lf 8781695123058330501190) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309060) (lf 116557896908816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025301) (lf 954857686519414828) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 8560027915313891016712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 237595) (lf 7084306414808068325404) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 100060793241654) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810589) (lf 127553281785876) (lf 1810589) (lf 1810589)) (lf 3408201)))) (node (node (node (node (lf 729663413244969092) (lf 3424599) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10551960982613777399830) (lf 98966515908636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 12885524544) (lf 1548467) (lf 1548467)) (node (lf 123710025179345) (lf 9076770944255903072278) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 11275624488) (lf 13624254603) (lf 13624254603)) (node (lf 57727112224777) (lf 8265006123018195828766) (lf 57727112224777) (lf 57727112224777)) (node (lf 14362927238) (lf 140747891343368) (lf 14362927238) (lf 14362927238)) (node (lf 7047028777) (lf 8707691955289546227748) (lf 7047028777) (lf 7047028777))) (node (node (lf 79724123619464) (lf 702640714223419408) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686701) (lf 954855487496159272) (lf 7583686701) (lf 7583686701)) (node (lf 1089988771796639890) (lf 891802896575283236) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805928128694) (lf 1153049062452035672) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782161559) (lf 774702704026288152) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 963865983540854830) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 1153040260990173192) (lf 53332287234073) (lf 53332287234073)) (lf 3473693))) (node (node (node (lf 1220741) (lf 3342691) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 85767142080540) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 622664) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 118758396592166) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049483) (lf 11677491246) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279962468488) (lf 8265096195010743402526) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 698139315632504846) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 9076689898154307928120) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46731190509587) (lf 7084333429808762830864) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583834129) (lf 7822230229749414133804) (lf 7583834129) (lf 7583834129)) (node (lf 14832803989) (lf 972886381565771846) (lf 14832803989) (lf 14832803989)) (lf 17248985325)) (node (node (lf 31337759301653) (lf 8265006119719660945432) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 8707754992490189996044) (lf 778315) (lf 778315)) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 1008923970718318668) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 135253218738246) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 117653516124227) (lf 25840603750411) (lf 25840603750411)) (node (lf 7315234829) (lf 7895990182247599030312) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 10403102742) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 7969930297422576746566) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190661) (lf 79170072281104) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 119307280507029) (lf 117657945423896) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825639465) (lf 12080218164) (lf 3825639465) (lf 3825639465)) (node (lf 999920077649821850) (lf 7969930266636251168782) (lf 999920077649821850) (lf 999920077649821850)) (lf 3473723))) (node (node (node (lf 92918464454791) (lf 734173611149213724) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 7822203200455068467230) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 123159664394326) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 130857453863016) (lf 7986798663) (lf 7986798663))) (node (node (lf 783713206245908614) (lf 14362001475) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449468943) (lf 7822284270745919422504) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192777) (lf 13959913552) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 9076870049835984470086) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650343447) (lf 9664593936) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 1008900882047959084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 7969822176946659196936) (lf 53332287348821) (lf 53332287348821)) (lf 3408145)) (node (node (lf 1302683) (lf 6715389547731715719196) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 963870381587415094) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338079) (lf 8781623037976501747732) (lf 6510338079) (lf 6510338079)) (lf 3391821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 94568469331996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 8265105215404137693238) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 114359276273686) (lf 15101321375) (lf 15101321375))) (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 810734799177547806) (lf 22542605918217) (lf 22542605918217)) (node (lf 1867988) (lf 698139315229851656) (lf 1867988) (lf 1867988)) (node (lf 15638257831) (lf 17181802604) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 5756068777307456864272) (lf 1140973577) (lf 1140973577)) (node (lf 131404458746023) (lf 963862685005971496) (lf 131404458746023) (lf 131404458746023)) (node (lf 15034097808) (lf 15838961772) (lf 15034097808) (lf 15034097808)) (node (lf 16443416757) (lf 8707908152260916215888) (lf 16443416757) (lf 16443416757))) (node (node (lf 47830836371463) (lf 702645112269930520) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 8707754990291166740488) (lf 53332287348761) (lf 53332287348761)) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 100066027552796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 12885540928) (lf 1564827) (lf 1564827)) (node (lf 141302345441489) (lf 101166076067876) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 42332338626571) (lf 94568939651116) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716168335525) (lf 10603790366) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 738675560435449868) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638249640) (lf 7969822193439333613606) (lf 15638249640) (lf 15638249640))) (node (node (lf 10134659219) (lf 86871082516496) (lf 10134659219) (lf 10134659219)) (node (lf 7583834159) (lf 1008898683024703528) (lf 7583834159) (lf 7583834159)) (node (lf 12544308436063486623764) (lf 1098968479434702884) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986815065) (lf 8781713156148537688168) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 7822203197156533583896) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 9076870015751124008968) (lf 123709622509721) (lf 123709622509721)) (lf 3473695))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 99517413531813) (lf 10469605404) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 14227767368) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 108863999754296) (lf 1892515) (lf 1892515))) (node (node (lf 6346382602072256233604) (lf 864791188308672547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234443) (lf 1008893185466564638) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094493458444) (lf 891797947900542990) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856929871) (lf 9002947957855609290808) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46731190509573) (lf 810727102596153360) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170899) (lf 7084369473998944649260) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 140750776918086) (lf 48934106488855) (lf 48934106488855)) (lf 140753327849660)) (node (node (lf 31337759285257) (lf 83568118824984) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 8264961099116549947444) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 101164599672846) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 7822176178857304195102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 917580) (lf 12819292335) (lf 12819292335)) (node (lf 1941733) (lf 130855843250256) (lf 1941733) (lf 1941733))) (node (node (lf 87420906365067) (lf 10939662412) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884133) (lf 810740296735686696) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 891797948437413910) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 8560262136579375169606) (lf 7584194641) (lf 7584194641))) (node (node (lf 117110136348821) (lf 954842291477512208) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740181) (lf 954857684640301100) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 118756383326216) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 119309428007061) (lf 6641539521041959993372) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 123157382692916) (lf 3825541145) (lf 3825541145)) (node (lf 6241820701) (lf 1153052356020912142) (lf 6241820701) (lf 6241820701)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 7822203199355556839452) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516147) (lf 954868679756546112) (lf 516147) (lf 516147)) (node (lf 53332555800657) (lf 17181098006) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 756688309476966532) (lf 10940039198) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7046766631) (lf 98966650126366) (lf 7046766631) (lf 7046766631)) (node (lf 15302557828) (lf 747682759421771784) (lf 15302557828) (lf 15302557828)) (node (lf 16577781959) (lf 135256305746036) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 7822104113566684741648) (lf 5435957261) (lf 5435957261)) (node (lf 1071952929991475342) (lf 11274911784) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034097808) (lf 16509747227) (lf 15034097808) (lf 15034097808)) (node (lf 7986798679) (lf 1153049061915164752) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 86871619387416) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 100067235512366) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 8560226073697495678984) (lf 53332287332425) (lf 53332287332425)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7896071240443822080028) (lf 303139) (lf 303139)) (node (lf 855787295240175770) (lf 963875880890449984) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1153045214564942032) (lf 127554355527716) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42333143965709) (lf 819750800632234030) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402121) (lf 10603823134) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 972862741059141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 8560226090190170095654) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 756683907067609104) (lf 14161207443) (lf 14161207443)) (node (lf 7583670313) (lf 7084333445201925619756) (lf 7583670313) (lf 7583670313)) (node (lf 16443416787) (lf 1044926383417786406) (lf 16443416787) (lf 16443416787)) (node (lf 7852597305) (lf 9076897090125446414440) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 954858786031042606) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374647448) (lf 118756651761676) (lf 119311374647448) (lf 119311374647448)) (lf 3227941))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 7896161312436369653788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548461) (lf 116553870327884) (lf 1548461) (lf 1548461)) (node (lf 1089999768121016482) (lf 135252279214136) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 774704907278172292) (lf 12214362166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8633859947400709554314) (lf 6641602578033813061672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 1071934784895041550) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 9076770962947600744504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516071190675) (lf 100065222246416) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 65426781003799) (lf 1108016360619688046) (lf 65426781003799) (lf 65426781003799)) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 963853888912998424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 105565196386356) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 9664225296) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707719) (lf 6420241643651337650206) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 15033172046) (lf 1581121) (lf 1581121)) (node (lf 1876133) (lf 127557845188696) (lf 1876133) (lf 1876133))) (node (node (lf 96217938927759) (lf 117653516173379) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062944631225090188) (lf 98967321215016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 11007123492) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 9076770970644182138950) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309074) (lf 954842291477528592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 11543363628) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 135249057988616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391755)) (node (node (lf 972878684850667668) (lf 711654510547943452) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719529) (lf 8265006136212335362102) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101304989) (lf 108861583835156) (lf 15101304989) (lf 15101304989)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 95667980976156) (lf 1302559) (lf 1302559)) (node (lf 1007667) (lf 954868679756578880) (lf 1007667) (lf 1007667)) (node (lf 1585320401457348688) (lf 8560181045397803286550) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80396297311661228071944203) (lf 783718705078321192) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7046766629) (lf 864777994974527518) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 1044920334828765192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7969741127546529169444) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 6641530507245635469328) (lf 114908697059469) (lf 114908697059469)) (node (lf 3154485289) (lf 11274928168) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 2097275) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 8781695132953935151192) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171548823) (lf 7895963151853741735960) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 864786793483468846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48933972287513) (lf 8560262102494514708488) (lf 48933972287513) (lf 48933972287513)) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 85767007830044) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 12885819456) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 17181212708) (lf 942147) (lf 942147))) (node (node (lf 80999653353768227677749252) (lf 95662612439086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828755251310133384) (lf 86868935426078) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 1098963530625744908) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 9076870032243798425638) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496403) (lf 774698305577123856) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362412049) (lf 810742495758942252) (lf 4362412049) (lf 4362412049)) (node (lf 14564368533) (lf 140748629696550) (lf 14564368533) (lf 14564368533)) (node (lf 1693418338057388088) (lf 1153056760509939822) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7896026205551422750854) (lf 864774696573861912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1008901981559586862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 6789140486433576091660) (lf 761939) (lf 761939)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 963856089681149980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 963886874261880908) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 127556637229126) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009381) (lf 774711502401011752) (lf 4094009381) (lf 4094009381)) (node (lf 100949364644900102929465414) (lf 738675560972320788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040935598) (lf 1153049060304551992) (lf 16040935598) (lf 16040935598))) (node (node (lf 86321931657349) (lf 864770300809052176) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 7896071249239915102252) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 81372987424776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 10330573028832560971784) (lf 954846691403137048) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542169) (lf 12080185396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 7674737325460087685134) (lf 1728715) (lf 1728715)) (lf 3359035))) (node (node (node (lf 79791760605869320014209030) (lf 10200834072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 123159530176596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 135254426697816) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 1008922871206674499) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 12349038648) (lf 62128917192781) (lf 62128917192781)) (node (lf 1108019665060905138) (lf 9076843028238220197958) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 116559775957036) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 7674593206973476683784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244301)) (node (node (lf 253979) (lf 8264898035527627112476) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 963870381587398710) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 135249863294996) (lf 1826911) (lf 1826911)) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 7084369465202851627036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 954868679756595264) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 9076843001849941131286) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476787339) (lf 783720896249823267) (lf 11476787339) (lf 11476787339)) (node (lf 3825541129) (lf 864777997390446622) (lf 3825541129) (lf 3825541129)) (node (lf 15436669062) (lf 698136016963354636) (lf 15436669062) (lf 15436669062)) (node (lf 108807456308923179341512744) (lf 8560181053094384680996) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114358941237388) (lf 85771570872336) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362461225) (lf 116559507521576) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 972867689868099620) (lf 1744981) (lf 1744981)) (node (lf 135805122822326) (lf 9076870059731589120088) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488019) (lf 7822194189957278826520) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 11677532206) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 8707908112678497615880) (lf 6510288921) (lf 6510288921)) (lf 3522845))) (node (node (node (lf 1351813) (lf 3178857) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 954848888547278876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559221) (lf 116553870327880) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 127554489745446) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720901) (lf 963869282075697204) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962452104) (lf 954849989938020382) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 698140415144149006) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 1153030368606601272) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 783705504831881232) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124825265393434640) (lf 7896017206044386557996) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16443416725) (lf 1044943975603830854) (lf 16443416725) (lf 16443416725)) (lf 17248919773)) (node (node (lf 48929945346069) (lf 864774698855563288) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 819754093060210740) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 7969930265536739541004) (lf 1007711) (lf 1007711)) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 10469900316) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 117655261069388) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 17181491270) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 1335368) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926403915789) (lf 8264925063722461151272) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 10067337238) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 8560226107782356140102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 954842291477479440) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 94563235069996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 91268592222216) (lf 119311441748119) (lf 119311441748119)) (lf 3482023)) (node (node (lf 101715094462601) (lf 1008889886931681304) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 963869282075787316) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749)) (lf 3506491))) (node (node (node (lf 92919001325703) (lf 783715955829489692) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 7895990176750040891422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441906360) (lf 14362214486) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 134155988795496) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 15033172035) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 25841409253391) (lf 7896071247040891846696) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750363153) (lf 14496784472) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 8560262142076933308496) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836387863) (lf 5829873772398985314328) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 1153022668803866632) (lf 48934106603593) (lf 48934106603593)) (lf 3457297)) (node (node (lf 1269907) (lf 7084324429206577840156) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 100063074959414) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054863) (lf 9076870022348193775636) (lf 6376054863) (lf 6376054863)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p28678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a836c8450ed941ae8028070a0d31a14833c055093d214e3428061093d211e43388469097214c42547b38f660cfa832c01701fd40e6330853720711f5e43587d70831418e342829aa06b08c41469034a0c300bc045505f8dda1c6a7cfc2351f3d417629c85b2a0b717cc10747bb8d061a8a3d9c7bb0f65416620f830a8d4b1a9431f8718a0af11841d9841d08e901e634382af00f11e16432878486e30dd429c870a86cf0dc41b3842ea0ab04940c550538c8e0072828c39d085d413e17b80f8a09b00e4245504b8d0e1a9233ec0470cf94126378842e90af1f8442b5047846a09fa822c68500f3198435240778d5a1b0a000c077000201e27e6c3a904fd076e0ed8fcca0871a0436a50418d0e1a8281fc7990f4540f6166842ea0771bb438c5039807a123281bc2310cfe09923b7c76f012d40d617c82628cfb120433e8545092d158e2b1855f0bb915de17d82628aeb15d42e88576a06701847d8476b8cd614d47f843bb905a1daa1dcc3b908460eea818c02d022a1c7a817c65f0d491de64298778a05b003400481ac909b00240d74789909a1e22815c2b501210e0e02d849e86ff0e0c20e837ea05317ac302862a9f3f01847cf4e27832e18242b942a582b617cc2a0429b8cc21a820dac1b51bda072472541b5838e07346f941b1836a004c0d8429985360a9471782991c990a9614e82a51c4d0a6e6b48d6105363572748ce911c6e0d646fc502787ce0f8c4d65025a04a37cc72581bd1c1140968128ded038a37a2812c1cb037e380a811c12702d54086337825a9e1714c42ee43a58132031a115c4210836181c115439f874a0e7c217428188d211ac1404f0388ce0eca763c127035d3b0631d863d0da53146278850309f63142422c7e110890b7e7608f0b1dfe1cc47614243845e00a416f82429d833b1c781872f1d813b1e399872d1d8d407e0938170a02f059c1be471f8132032a38ec71d0c8a1c7a7bac1fd1eea17720aac155202d407611a901b8d220a02319c4631f4d18c631985c90c611f4642f87d0a0331c444da448f8cd6123c2f9853f1e79405e2f98f3ca02b0bb417a82c70191084e0fd8212a027181c315501181320322807c20103f60322806c09901ed402e11b82c700393fe60238ff8a013118c23a4f2185ee1b5276cc67f092b120424a4ecf9db21cbc3968ece9db33b643998f20a00f0d142174ecb8e4a1c8c76550058db21d92801c12f0abe1472800c11f01213ffe155868d00a609f27fec52b1fe13fee03987ad8f5a219c3b347bf90a61efa3ddc8650f753fe624084951fef01cc3f7c7ef10ca1d927fac013002e03da7f9c2c50615204642f88109fe300cc2464fef8d021a8a7f6c8310c29217621b84708ebb1d7442e4feb90ca1fba7f4cfe91c7e0a147174fe9852e0a3c7124fe7845e090a7f2c05101153f8e34086a09fc308d4346864e9a23344467f87271a051bbe37785dc9b5336a408781051b9136a66d4810b1b593f7e38387449fbb049c0b640d1897e178426340cd819a002c0684f5d88d23d727edc1f708ba05f410e44cd83ee117c071821e899320dc41c87e8845307f4114447f899216e4266447d8aae05d640e87a482df05bc0068174812711fc20d847c8123024c00480908ea700f42444751800e1d4c3a84fd98d66130a7ebc05f1fad1e4e42f87929faf15b434784a29fab19842434fd38cae090a29dc5390b5914be297853b0bb93f461a6842e9f9f0d141da4fcd824e06ca7e5c233007e00727e4c667090d3f1e16282ea8f07219c3c1484990ca2122666cccd0bb93f16337803f09153f0e43387ac9f83159c24e4fbf8d0a127a250c56709413ef6094842e814708040514fbb8d260c327dcc24900391d863d486170ec220ea7d5c017036d1e867d587a09f6f13643d3c75f0f4d3ed633486c29f671ab43684fb18d26127a7d7c23505013eb622682109f5721ac4174fa982ca055400e415f82a2057c00e4fa7858a0c42108c5f304213e9634984a29f4708d434982808eef214c3bb4fa1888a11ea7cdc1fb1f35201643588048f971d843e54f9f8d2609fa7cec82f103321ac40c48098f3220c23afc75f101120763ae881c9f2707ec7c94f9b8886084a7ccc4411efd3e5e3e3885f0f353e4e2fa8f929f2b07f410080f69f2711441094f91858a0c327c7c6830d411aa631d871a8d4f1a9c31d86a89f1b191432486d09f1718ec31e86d0909f1d7c4274f89888211d27c3c3fb08e93e161fb8f449f070ef421483149f0308dc11c842e9eff0b141784f7d883e0c327bdc7230e4239ba7bcc7e50f3321a43cc4f77848e111c1754f75825e08a23e2c8690f893dce1e38f7186860d7a7b7c5810a2614927b6c5130aad3dae1b28f669ed30d147b3c2c5088e10ba4aec44902b23cf2490c95d01c624823b1c7631032155a7b2c213041e11240b84f6386860e527b0c3f303e13d7e0b081f29ebb07f40ca82289eb7197c3504f598cd612327abc7ab0db321943d940fd81c603f236bc6d70c861b6207ec6cb1b9903ee07d801101f91fae3b087ea9eab049c00e4f5383fa08aa7a8c5150a813d3e3f18f4d90d61e827a5c4751e9310741da4f4787ea3d1621f84749e87111c1764f4189da3cfe2fd8616842307ec0ad82109e7b07ec1084f3b83ea178c21b82068c3707dc2fe84590439186630d85b50c311ad635a842d0bb9) (ReplayFast.packedGroup 6 0x6242498fb70441453e09f8206a29710a4176513f8e9644fc21f914b0bd63f7a8a6c1671e79452e2f6913f087e1d143828486a2931814316857b0b4e31c46338c7913c612fc2f284c50ffe2044294813502823cf452f513f9f4230347d085ed0e9611143a287470cca1b0c32486af0c861c2c38d912f18e2313463f849b0e2244fa8a3c4931df94516231847aa27f124c6a2913f0c3a450e2c48eeea283118c188513f8c5a14b629685dca27b17bc847513b83020e52897c605225d44e689484c6a26f10e42f280b5226b0524105513381de2142898c3fb012544be2d1862ca25b03bc188512b8d0e09ea894c8010f39449e1ef8be8a24b021c08e51238d1e419a890c4c30bb9447e0618212a23b1e643c84fa18e963e8288dcc4d0d3a2caa88cc541222f00f44344f4588c20fa47a24fa188c23e8288ac74b012542f60bb870d076d1dce134830a8eaf17bc7cd44c18bde084a24ac05f093911e623083f108f10e3e018825687170104083807085a7049c0ee80352179060e11784810ece1d947e186d91fd63f9c81b8495092e0b5c169838f0716060c3b9875109821d5a7aac0571ea9444e33f8262a1bf437c0868ffaa22304a41a8510f80b242da832c05720ca06da886c025021a3fec878510b80b63da2415c05910554426324870aa20f110c23a423f86aa08fa882c2950cb60d6403887ad0489440e3048f52a203002412c50ff8de20d4287ec05d074e411a4e8c9d109c2277a87dc039091143c632b90de8cdf19bc87850f98cea12bc012865721dd43de167842ea1eb192431e870aa1e7195c33986e1219a437a838c021008241c2878c03f091943be3b68072a1db14dc3a950eb8cc2413229fc03d0a7d19ee32d90de8aef19ec2bb50e9868a0eda873c68507054396039900504c5438e37484a70d3d43860f08fe4a09f013c08a8099209d437e01482d91fcd43763368258a1b70d1423383b6a1b317242b950d78c76127a86ac63b04ad434e2238f7ea1a305847a850cf832204ca866cfc310821a7a865c5d10c5543263378258a18f110423a90c5884a0bc2861c03104a5430602a808ca17f00cc04650bd8a7205c2818c2d1206142ee33b829104c51f3e3e78394a17319fc02682fb099e20da827c67f009a1b648278262a16f0c2485ac68d1f5d20ae184882aa1670fc423a50a785ca1ac485350b188c211da857c6150fb620c2856c34506f142ae348827ca1530b3432750a781360b3a852c46508f5428e2cf858513b54286340909f8cba1a8a84ec3050805426e2f68740a1331e6479d5097883e084a84ac39d0365134602584d09223167c2c28910a127060424b509185f2098a3bcc41b077903963bc80e4a11f110c79e508d88ca089281ac46904493a6e1a3813297132e940c48b889d2b1a0c81d482d905a3a6c1478e948ef31de43aa4fd98c0e089a29fc53f1eb13f4e02a849c9f0700cc7b2c66109153b2e68e85dc8f6f119c7c147598eb21eda752c09d1fb13a6602582f90cee098a435c6e90dc63a9241bc8371db121a6333848a90cf02e400e44d189a219fc17c883690cb3e2c7f148579f1a215a42fc46910a3181c7a9483d8bde112410948398bde083a41bc7f10f72098a416c2a105163a62415c68d04f920a60fd8f64904f011481a48258e423b2a3f6c22f1fa5034627080d0840f07d4103421983ee086210fc1f7043d09061178240847f08bc11f4245845e0912104c1f50411082e0fa820a840b07d4102422183ee088210ec1f70439086e0fb821a84cf08c413342618462098224bc481092d098e1188262812f1fb404b47d58fda1f523d4c7ed0f511e7e3f6879e8fbb20e43ee4815907220da3fcc83910291f8641c87f88f2b20e43ca475b8fc21d6a3acc82d0eb11e2e416878a8eaf21443ab480190a220023fbc8510fed1dfe428877e8f8f217c3e347db90d21f6a3b8c8690ee11dbe434876e8ffb21a43fe47df90d61f7a3e6c86b0f991dd643387748e9f21943a74639907a18e22e3c82b0b8d208e41385c68fbf208c2e347dd9052171a3edc8250b8d10663ef84188fb31f6c20c47738fba10623b8c7d90831025e3b980968eaf1dc404b40078eae001a3aac755000d1d3e3a780068eb31d64003475b8eb6001a268c67f009a134424a505b83f6416a845c68b093542262f79012a053168c814508783d240aa81bc04d206d19f6256867c850308d41405021846640827ffc2351ffd090e32c82429db3013476c44cd8c0613327c4c4631f113f0602f8fc08943017c250413383fe04ca167c237059d09f611a827c84f708d413d420d83f60832107c1fb041d08560fd821484b708cc12d42598466096212ac23304a9095e119825684f308d413c435184720d42129c23304a5089e0fe8226845b07f4116422583fa08927d1c0611f45421621484250769420e28a856e85eb063400e42ef85de107c17a508180aa3da6345849e860f199c826430588ce3da213fc2ab00a608d47ff868d060a0c1c13f47b98fc21ee283fc5cb0add09fe13f907d873610ba42bc6890e311e3642b878ca0f7022400580f89f9b08d47e650799062203e434880ea0ef0d4c0a5507580be3e92839c0611f493c2e09585dc8a7b14f4785426584620992838c10300e5406e02e82350762406a2bbc2310aed41be04e85dc9f9b1a447e648458d2612823b6c76d108a)) (q (ReplayFast.packedGroup 6 0x332a64ecc9b0e7a3272666cf2104c5125e023849699971994376873d1aa234dc655c6ad1fc132460ff81fd0ace06ba3d6c24d05d51e160ff820120a51dde330904a8edb1eb40384137826e341a35ac043037601c2329c6590dca0a5c33a84ab219a090a09bcd23026e00cc644422f856a1a9a09bcca50d6a348c00f810d0f0a32440238137045e332c90f82f7061234bc146867f04c61ed47e18243007e3482117c0470dca194c15184af0cea43ba09bc0470902043416e801f012a1db401f803d1a42336c117829504861eac3d787b10e9e1ddc1dd80b7026e01c23b6c6e50ca60a8c25786750eda41c2648c01f1ed2043416e8d3f0dca0a8c64887670f6a1ef419f82f7007a336490f8cc71d320e2c69681bb038e1a347d78ce7074e34e2648c5db03fe17542e785d904023f0c1218fcb1d951f0631385048f0b1ad421085cf0e92197c7f146f7840207f418480fe8d6b173c2ed8d230baa176435a842d084e1e1418687c10506324414a82a3053e003c21585d9007e348437b8d1a99231f04141842d084e1e1418685cf0baa176c2ec86b51a46003c21592131a3a0a5c1498c9719221bde34386611f9a193c81786f68f8310b4213878506220bdc691820103fa1f046558ccd1a4a00cc6414d499f861ef2692c6dd05ba0cfc3de8fc30486347601f8033191933360198c988f8310b42138785061a0c4417b8d23003e34c465987c10cb23f9c3d787bf199a0cfc37286dd1a923386343829a999b10b4213920f062132ae08080f699531a4c1c147c1803e176c2ea85cf0bb232cc6538d25021a1b74654833f0f820eec01e8cd7199a01c40238caa999b07fc0fe81b9038e06ec68d8ce1074e06b23c2cd310f0a33ba658c5fd23b532ae1c18eca995319c434986871a3a34840238653095e43ba3c2d2131a621e141418d19052a0a5c13e8687192d1e163c28d311a1632cc36e82430f5e1efc908820103fa03fc6604785a426108421682f11a4634c46858cb3003e329c6418659052a3f9c3d586d9199a1e1465480450aed1e1636e8ca70cb2007c14a8fe71f8621043d5878520aa32c41568cab194e1084215803d19420de41aa8b44a0ab19cc34f84af096e32b4657803d108a3e947d18ca11946150c1c2804303764152666c421085a0bc410081fd199a2b32909c0331a45484617e8105067d34c610081ff1f95348e0ff82011f96486c210842d05e207fc21382011a62348c1864d319966484c10081fd01fe07fc1008cc51a4708d400e4ccd85fa03fc64f4cb3999a48446594ccd85b20b746914cc5998a0bf417c8d30998b176c2ea85cf0bb2331417d8ccca43f08040fe80fea43b07fc10082330039486e0ff8201003a4866323864b0da1485e22c84709a3334641428295191d346668c828d1919485690a8297051e346290acd21050a34ba909c1ff0402228400e521185b6329a907c1011f29483610081fd00020e2c08080f7193d482e0bf821a9fbf17c42258fdea41302d4104520784d20fcc15e47e789c2178405a8209225247e23e8c455072611c43e887e6a40b08dc11a830aa40717cc05085dca403178c8a751ff9f2600d48dd51fd8342069c00e51fb85960c428fcc5e123291c0e38187050c9d47de2348609035208a28fac5f9186147ce322863b0e1547c62348195044947be3048197044d47b626c875f103d47ae3048197045147a623481a50449479e2f191d723cb202430a51e389de17ec8f0c5e323ae477e4048616a3bb1e8430c51db843e47663d08614a3af10f40568208a3ab17f455051d38d5e130a8e8c4510e89473e28985830a49466e2fa919aa37717d48dd51cd8cda096a8e5c5f512b9472613582b686270fcc13782b6861f0c4c212830ea38f056c82d51a9889246a28e2c5130fbd470e13483b8977f0f641e68bbea38309a4842830ca37f198c12d51bd8bde25728ddc4511e7946e630285a70c5546962f691a4a36f1bfc8d551b588c63e1a23cc4450e9611e28d9c4450e8d46c602c8278a35f1a6c39c51ad87e240228d5c439047a0f741b151a982b208328d3c4631f09442633291090d8546963a58746a34709ac13a84008443038c11051a188120e4a897c5eb225d467e2ef85910c211fe612a87c38cda19a43a445c586be1f0c3e487d70ff21714292519d8b2214928cdc4510e8d46662288210a32f04d42915195897e132a8c9c5130b02155a8c8c7cb10c5463e13a8f02a1671184859518d87de11d28c5c61110c320544305189818202ec00e5187848e0ada8c2c34506f9460e3e58816a30309bc1d9517f897e1312110c45d0c0206243888221072a45f63e887a4a2f7169c31851798cd6122a8bbc68d04f545c62269170a2eb146409951738f3e205a8b8c5ef223d45be175916d8cd209628b5c24722ce45a639e82eca2cf091c1bd5165888245128b1c5150ae145860618f92a2bf18142d3862ca2bb12fc26d515b82c20df28acc0590039455e2848630a2ab1e9c26d51538c0e3d728a4c445228944ce2359132a27f161430c4fb78d1e126a7d0cfa1181a452463c913f088217b43a584dd228a429423d845318ce44bc63884bf15963edc0718bba9f6f31347db8c7ea29344fc220914922a31d2c23d51498a3e17b489f844109ba114c231846518ce31346388acb177612fc3a587450e8e038c37c86b71f6e452463f4fb78c06) (ReplayFast.packedGroup 6 0x19d48714d2f8cd6121a661c5f91985328632d8ca0862701fc1894d2d89c247e2695c60124151ad601186b49a5310ec8a74d27888e459a497c29d125d07e609690948097012c848409783f2025a3b7c1f90edd33b621e8cec9a4b01348894d23889a447a690c5f32299347e1478e989a3b119442846cf89aa1b7433c82fd0d561b3a394cecf0e421ca43938ecc996f110c1084cad8cd232da1b6c36d1959346e22291a49a2317d48e84d0b807e4082683c46523d533be2f084f70c2d33b62f4920899d717a42388f79241133a62f1843b0b3e1854404920099cf3f1418382ea99c7084c8ff80ca99b73cf410980991f5105960b2821499b3112c0b0870706f9335e1348f0299a7179c8eb4cb98bd232e2668c0c3235133360be861a999717e42f1861488fb11f410e4cc988920842663c60102fe0872662c5870c31330e2be8f6c8ee7119c3b94cc1832a11a41d94cbf8852107412382ec997b0c34188809922b132ee223914b06f532e60578208996f00dc174825a8733199465543978732103c1cb46cd8d561b3265ac281045132be2ff851323da1552656c12921fd329e02290ba994b19a417382569947014409381d9036532861ac8244993f199c6514c9b80ae03fa5c4c3fb056d10ae027842a94f705f466e493f811602340f482b89243248449f4837809a20da4a0c67f009a1b64666491785f622ea328c4cf0ca120de33f8836920f00e401048b3916624240a08916916705240a28906913f041c0394427884e0c1c6834827a01e00247ca47858cfe209a213c021001221a468341379a0e109c09b47758d1a3eca09bc1371911109e21382a3052a3f14690442785061a9a180c03706010e1e0ce81ee860319a41748256826f0e1c67880530602227c09b438786020a2c67a430185060e1c0f48301084e3f343ba8d1088570454010442786020e1c1418b43084e02043c2909e884f22cc0464301870e077c0f48283009e014c02a8b430baa17642b8842d084e10ac32e90a10f760c541de894119e229ec6638d451a8234f418083910a922e2a53dcd0b03fa29ec6648cd30a8e0e446044a7b860213545c48a7a928317542168427062a17642b88ce9197e338c6738ceb19da15141808940870f0e1c00488b3805a00821c5c1ff040222ca1c3c38705060e2c02986a724290e2e141808e870f0e1c141866904ae0ba4010804f050640021c3c3870236008402982830d4e2d0a1c3c2830121098614682f903820e1c1c5900504c132663358ca2992b3d5c7f34c93885a10840fd82010192033401b82ec99233fec7f34c8d850e01ca643c00901fd321602c80fe990713345c2cf4f08e12d0e681828f19e12cb614682a31a5d2c2664e8acf9a920cfa3d9c2fb0f6615da4a0c4d5174922de0108ca5020a0434660804f191122ce320801c9147327432b90cc913f00c490e413799de0a4c67a402180421db409b48458d5a410a3b6c6670066122a11fc76d047d1ef61ab8ace8eeb1974825467d808a41ac2bb40218042340c09b842d0842197433e82eb0d421e1412486a68cfb176c09b46558caa19f449a831d12ad19f618c8327127119564998941066624f2328c6791ff1176e32e86c30943190c14d40b7808e3fdc33e4021826e10b40ff8421040200847e582eb0ded00862508137085a108469882eb161212dc2578021195e329c65680250cce445c243882b194214d465c8c9f196e010488281b903763242010c5db1a1620ac15186e10042347c05b8cc880431b8441582a3084210ac3338869007a121c29a83810042335c65e80b785b243c46a49210804310b4213882b0622043401082a30d2e07ec05b82d91986025402082fd0caa02d45c28775027e194232ac65513e51dd605a813b116622dc3a840b78dc2043401082a30f7a1dd47e18c9d1986025402082fd016e227c4518b2d02761d423dec10d00421d9c3de86b524220cfc65f88451989176e08680210546176c2ea85cf0bb23b2c6a08d3d05b243c43338869007a121c37087af0f62336429a87bf0776350c19f86b50e420bdc17d8ce71a8a406c6964b09884210b469882eb094204dc2158c831932323437082d9052e43c43d787bf242232144158c93095632543338869007a121c643853519360e041ac8b42905710b4213820103fa03fc7dd83828ca31d9c03844a183fe08047e58137085a108417584a10dc2194465a86f78cce01da328c4a10dc2322415186511056011c8868cee8ca33da468544a199120a8c37b869709420084086865110562c2432acfb10575194633a8047125e01cc68f83bb10861a7c32886551a4e328e29a848689430a8c6578ca70cae00942508cbb02023e5465c44a185463da465a84a10ce6040434f906d194520ae15186970bb617542e785d91d96443487980450082010c6a08d2d198e339c41590b7074e0afa651d20d00e606e40218c919922328a65dcca7195a24be02390f889433e542168421084e10ac1888cb9125e24fc66286931f5e3e942508565076e0a9c1f782eb12a20c6449b4cb9820e043464f4c9d852e43c237bc1370dee1cb464e46f7854604dc0ff82010e661cb43938fcb0dee32ec65b8d3b1a4e44348798045008235346998cd1075242da37bc2a3197234a488690f3008a01046a78d350dee334a65dc20103fe3f2c151873d197634ac88690f3008a))) (q (q (ReplayFast.packedGroup 6 0x2b2491b8c6ea20b1dc48825241834a067c00e523fa44648f602e830aa46f11747b652358a2a06ca916c035006e0dfa914d22915aa0cd45935229865a0cec5be522386220c2c3469046a44335a46af82891ab9475e00480f8a34b302c594825f17710da61b48d10a3031e648eb513b8e2244ea8acc51b0bb94536224816322b1405e3839016a23b1e94850c79303a1427637c8135239d19b61bc866d06f942563fe880f098e170c290507188d246026a4c3451a91410e3c98fef83a23d9e09a91ba9e430dec33490429d9f06a49194ecb80ae06b265fc3e700d2075a614c6090459308e2e18556983311947a94a4387ce07524e4c609035208b24dec45b181526ce4d9831b177126ce0448b7e85d311947c24137a4460eda044c2e9011226cc688408985d20da42238089048e26f469f873d05d207ec1828137186a3c8485b8e50937b41c476749b3826e1d321b4c37523750ba652e8137146227241b486b70112111c162824705d602944de89b305d21e74400833d18c617a48d249c9a0e226f61b486b7026e26cc60c85e9015e26f41e789c914631d347ef49bd98461e721b4c10101120da41238447197e3fbc8a64369826e0da4518833d14b50da65218ecb0d6e109c182873d0e0e1be409b89b3137a42dc72883691ece114c84a4a439d961cf40808a431d961adc38386f9136604dc83889bd937a30a44e48c19186616642f383cf015e13ec3ce879b1002204426585c30a493b2e2238089048e34fc7655095886e0ba480acf7908e13b2e7658137172a0ca46194fef806a405269ec7110a2611f6300847c939326f44e48a3094a31d343a34743a23a075a126c5e704990ba621b87430bce2942044c2e91366022409b8d3d0d6e109c84e4d3d85d20b144d98089026e0dcc233840299eb17d48dd83750e9127260a08c288e8710dc5288207197205044e443e187c21d0c580429f8bce10dc126c141040d022609b810105d209344d980891a7a0c1467a8c89053e42545804d3d82020ba412689b3011204dc69e8b01137a48845f74089858a02247e5c04f00a60c2a767c13718690936174842308d6119c4d98d3d026e040458089bd17de093454e49b3826e3c8461a45cf8332463a174c13705d10dae214836b05d90d9684a8b0107ce26f2174cfcb16020c845ca424f888e0ddc1748214826f111c09b83f508ea0fd42238423084a45ac0494137965226cc91b8463058a0dcc35f86c10d6e04dc7b383650692093c7f78fe11fd1093e4d9923708c60b141b986b7026e3dac1f483f702020c34319824f00b248a491a4373888e3b3c17685cf06e61d221b2c44706ca48b2807c48d0cde00e417549b39f1248da127c2c50d0e403c2238fef2142093c176474387a20f9c4d94705888e1c143608742a477004413c43cf815e0812126c06902fa0f3c701824d1ac148e62e980bd014548be91787a4a46f2ca41908bb8a46b48d403489e0a46b35a47b3829706ca3572044c44724521eb40445233868a0eca918c06b0b420752917c79303a948b6171842ea45708a402b8f52a45300b4044522788520baa912c02d0115488e348805904f9488603483cf1ac1487e027808d001603d236dce711ce61b6c737521d8d9631ba8e8c7cd0f2d41ee027907a849b111c0288089049a474290dc447049a058c1bc521580a206ca65dc24f1975484e00681b2a42309dc186520f80a6411a906c4631e8d42d602990b4a30306948c0520b88d63d9a904c0c505d5480e0bb82289d3317cc74c51f9801209e28f6c455079611c28e8c02f06f10f868e883e107962bca8e8c9b3079226628d2cd5118d946760b0837ea29b091c1774fbb9aa231ba62ec4fb18b93c867dd90710e9a3c847ab503fa07e32e27ddd14d07f234f2521ca5b1f76290a8a6d14d22cf1d34728515984960de28a7c33d190145361e68c0aa29705741bc511f886e32e2889c04f00ae07b2886d0330ae944163d18218a1ff08e481750d38d6e434a87cc2c9085d0bd60c982f4a1e7013c04650f1831a45d2871c24705710a962d285150549437e22f821ea19b07fc1a38f66a0a703cc8294d4d81ae117c6a64ff79ea602647fb50bb82a6058c00e50b787ca0f344d950a988520c3284fc45907ca2e1466350178892405a84ac3e307ca2662848d1fd045141c6192833d176d41ae0c081d0a0ab10a420f837aa0a703c400e504b829e0072821c37b06fa00ec12b479583a21e543f4502f868e0072611c8011aa2308a180c3010701403e186900f062140867c090a9085d2e3622b8b8ca01f0164823500184263cf401a871e971b11545c64c59869210ba528ca51197231627fdc34907010bce17983809d9f111c7674ff9970a3f6a7fbc2291ea6015c07c4fe3807212327e6c01703653f2e19b832515bd3eee27d8fb18a1639b27d2c05304f13dae1628447084e3dac1754f6d81b2180c10f4f57867a0cc45be4f219a2a0c12767c2ed1d9b0d942174ecb888e0c9419e8d3d176e091c69f4e9982ce085266dc5f319b5354627291949a9f1fac2384d4d8c02087a6a4c469085d34862248d209a8b0624300821c997f111c1238cbf07010bce21482f29a87112479e4d41848e0afa69fc2c505d934f619b8b289a770a5486f467d851a19f2130c04504c134e60fd92028fcf10f43f340b7895a02da69bc5df233934d614b910c9a67) (ReplayFast.packedGroup 6 0x217622c885ca1bf035c86f40c7802200240634d799af2185a085c5fd0f2e1e647a68831043e042c30b52c38b3e166c4e24d55a5e24b0a299c5331aaa04446e442a39cc60a8c6b242f385e61222985c5d70b9a1502984c43d040d4c1e2258748a60b0c6c5ae5303864a0cc459a40cb802e003406552f584664bd2980c5f50e91027e04f842e946f13e427f8a369d33112474c490d8b36243297fc519036d24362cf890ca5fb01ac0ea4d4983fa3522675c43d19d54b0e961890ca5f742ec79e52f9814a4bde21b8208a5eb08dc17652f38bc2177c60b4ba18bc2177c5d052f18b3a163c48752ef92da13cc4b152ed8d6e109a867c51b219d4bae2cd8a3692cf17842ef8966a5d33f1424387530cd60dfa973c5f520014b962258cf4a5c728d460e80af12b14b863888e1ca5bf178c51fc5e10bbe28fa179c03f05e52aee2c2859115754b763ae873686d7111c1b552db8b0a4b662c88c72a5af112c38187489fc708cc7f152d59f8a0dfa969c5fd0ec2086a968d229019d30462cd8c10a19f0d1c86751d98bfa476410d52cfa4520322299c10702163592296c5330a594b364078520a09700d48254fe3846a0ada76ec79919d93b3676e8eff095e3632758c6671fc53a5e01085dc93ab167c4ea4d798f4208726b9c5fd23b208724eac5850b2227521b7c36f1d990a267588d7305120a746bc4d739ae60a4474b4eb19d46365c1438eb085e7111c01c803d05e5354e6a98dad021a35926a9c10f0222354a963c429083e0e02919c347029e04ca49ac05700b248ca495c92b126940be7c0902f085d438e1fc90e2a5830bf417c8e4092bf16442cd895e926b4b1c49a92c115a14b1e5978adb065a24f2759c2fd05f23aca495d2c7125526362cf859113194b2e2fe84592593185c3d0821e9373167c4dc47d788be32c22e0c7e30b7e17043eb4c0f8b36164460752c1862e0c6c49651db8b9604ca4dcc591137124ce2fe845923b524ae9608933065624aa963c331064a0cdc56652c58b3e1cda961c59312bd154e2fc85529f9b00447e652c186320c7c494493586420c5c49a52bf802600240b9421988be07dc10c52bd88b22b2217fc17f0b1a117c17f52bb85e200ec8b652b987e2024a94ac6ff25290e4e2c6817f05ff447466342199e9a1f343eb821905fe0e4a1cdc42f07360c2a95bcd2b0b1a48be0bf922ea56b084438552b387a60752958c5f304254abe02b81ae81eb03d4765520984924822956c0c502ae08328ebc00b23ad4aae005800901ed03d600b801301e94aa61a8842ea54f0fe41258085056d1bce3798350a2fb11748be5135887644d2945d1bb029a4a2c8f851358bce44d2952c1f503ee27b27a5c18f1e9542463049090842b320410a8b290d361a9c74141658be611340628164a5471a047f4514f814a3e4a10ac283229e0852950c43306bd4a2e8ff9052a4873e4c8ff8ce30e3e47ea852c70d0e691bc622e8c0a8d130b0c21c877084db018c0ea4215a14a30d4344919b1a2211442fa8089020249c435f86fb251619940fd8463058a3e0421786f106da193c10a826d195a3e44185868124854a7e005801702e1429634490a518694a768dd91ff02e1429622890a4a53714549435299854e0baa81fd03f1ed94a5e227842ea52b10ec7cb9258a527006400a80f4a5231c442c08734a4e7005c00980f8a4a70f141ca506b8b1a41aa91bc43b027e494c69446898d1233068a78c348d134a2c9388b2901122f9c52e843b0d1233046328cb9246e1e5a7ddc6f50a360d42344d28b24e22ca4220846301122f9c52e843b058a07f434491b5085e49cc4f08341027e31942f480af19721e743cd88010f8e0d6c11d8d3f0d6e3eea947c34d07690d761a1835ca4870bac92182baa51b09a42338f908fa30d0c1e087d0a4df005c00680c8998311049374689888207f423182c5085e3e0413483ef0ee633041a58f9101e203cc3448fb3003a092469f528b97720ca4640528988c24632943c5a50a814a16402927ea5070f5c80a8d28a50308cc11a82b8a4ff12fc27284daa4d749ac5dc4f9782923e5a7c3c4651f0d49f6232927b888211ea938d27116fd1d662408758a4f305fc0e852778a1636b293ac0d91a5549ce1e38c0aa4e30cd4640526f88c6463237ec5e91aa11bee23083ef08ed18e637d86fd0c7149b60a486ff06bd49ae90e8c80a4b71be492d49c988d22722376c6ed23e61c6a3acc04d0eb23492934c7730852335a850d0a10f35499e1ec84709e970d2c66b4cc184d211947a54137a3e2065409b8cc0a4bb19a492e526584ea0c2a1d6c3ad0615498e1a5842ea4c300dc92fc66304b149760188258a4b708ec1ae52598876179c0a48206a4af11542384d4588ba351292ac799040d432601f90c8a4a71e6c3e3835aa2fb0624300839522fa08727cbcf9706bd437617882ed006e4372914c037006a0de25accc0b13671c4463e4089936602245ac49b3811226cc1fa9228a427492490980caa4a300240b64f2188963c843a4524f88961c0c926c37d00760dea925c311061a01648065249802200240654edb8e3a3b6a8a5c24b2295491e22587070be21d22922c25700620de285bd245216e2fba922cc35079627824d9c9b31eaf10fc8044b599eae2d6419a8c3290c71f54431466d846e08d4186425786f219b412b5243809e403291bcf4d1816)) (q (ReplayFast.packedGroup 6 0x4e0465c540d82fe161c6b9540b88d603bc11254098b2a179429454078c0e0bd40758226a80b161c30a53fb888617bc26093fb1e79500e2fc93e4a80304d4292c6ff0a494ffe2c38ccaa7fb02947bb53fba66e3d5468e53f98afa144c30990790a494d561629354a7ef0b147d3935586163dfc9aa82eaa7eb16641f2933ca7e73d3430d53a3a74613129f8c459223b447410e5393a726081a9cac44b0e894cc67a684cca2ab45542665015886e0f9464ad01504991fbe2f38149272909960128287008a325413242e785c60b9c21744978cfe125c3f79330a7df0a342bb537580b24dd27aac099006a3d529f6cf5327d7106c10953e9860e491a380c5ed0c0e114479e84c123fe214411480991ea90e663808398913f010444f53e780b612729f2c5df0c29420e30290828e3f045c38f53e380723ac424693e18cd61d229efc6af27bb027426150f3893e190c26143b7823243ca029c05303c2021c1db53db806612221dbd0ab076e09e29ecc7eb0782495a9abd1230ae132360228c8ca4cb18ec24552298cea4d9a7dccc6b176a1b2c63f47598eb22e7a7bac11b2449265608289949e7f00bc02881d9011537b60958f7508363cf2590c4ef1e7d042e22c84370bc6042c1044b1b87ae3d3a58cc14104092c2617882ed01323ee249ac467058a0d1418290cd040232f4914801d126a49924cbc429083e0de24cac29705b22c22433c0bf10cd264e7018d61037637b24c8c99513260f644c8499587be0f945724593932a164c58d85871631164e2c98583164126564ca89990afa265a9aac66919552136006884c98774d549ab8c3a988313cc270935718814f5e0f9839d03d9436e1f690daa7ab154472a53d387b213229e8c7eb279f10dc99c50e988d206541f690e8902303bc8f847ff90221ffa9e6c0af24ed135673384d51ca54f2e7a68cc6a793140c30c5099a13220c29e3c43307ae11c29e2c435242d44b6235912ca78718249b653c18b6239828c0c46123014efe2cf9384a77b118c7c853bb888246d29dcc0c305d54ede0be8d78a76b1e644189328a76710f4126518187d243a2754d181106120b64168293052e0a1475444d589aa37229d8c59f0c294ebe22190b284ff110413f53ad87e23e22858c43f21614e169c29200a657164c99553ab88823e1a9b6c0ef26d94ea6688853923751fc621386e51a05099e13387f084ff3fcc13f8f88a74f10f416e82088fcf1aec3f353a58bc64e727a7ccc71e9e485a4b0cd010fb5256e4b084f712b51d0e12681410e854e8e4008834a743161c3d08cc68a7746ec29d8e78899313242384edd9dba20c29cfc4e10c2d4d3614b934ca66b051499a539d8c26202490047a18f42184a9cdc13f03a14e3e8b0938ea733179c9cbc6ff1edd4e5692c9393a2e614928cac4e323294e461fa8092a71f1b0c8cd50b187d242c29c5c43f27154e36225837ca2fb0d0c1e3871122f94e2e1a283e906f94e261a283e908c20eca9c3cced270b202430c538381a6086a9c0d27f100a1e5a995c14126554dfe0bb81bb045a034c089537d906218429bdd35f1c114de63028570a20711948815377884a0baa7f9c4631fe54d1632c9344a6eb0c2407c537388d647aa9b8c5c91e794dbe83c85229af317f422e8d78a6db11ac7a9536b8c4a17729b4c4d50dd544e60579138a0fb1e6c408852287430e8483e46ad8d5a1ac418850938c76190c3614feb8db23fac84982649923011c0128c90a6cf195c34f536583be48529b1c6070c59456e383915aa6c300cc7ac5353a6a639bc73084a71ca94d7e9af8e050a9239729afc5470a8a38329aece611cd61cac724535ba2f215029acce6f0542392a9abc4f709da30e29aac4f309fa139c6295353a6a6398c2558e52a6a712c42528e56a6a317ac315534f888a11d29a6c2931d854d2e32b82971a654c962f69324a0db015c8064677852219dc08886e920d94396146810d008a43923dcc00d00120e9c0d9475998861b2c626423184621d62133c7b904cd41b634f906d26614d267fb8d528f671b743d94bbf977e2fac1e38bcaa68f1a1415e468f8d1e0e0a38cc63b0e314c962229324811b014c155808ca68b0b6c7f353438cd63d4265ac3a719694d06221820ca67f1a0434682ba9c4b488414e82911c490eb621483aca67b0504850824ca677036427792caa6730f3492b53378c0e1194114533582fa3f6c1e2911ca667013c0454c8d804a3232998c045051a01ca997c4432561277e302916292c3277c4b0896b89e625aa4efc4ff09f230ea4ebc9d713be163c4e1495b89fa140c4ad532d80a609f2928c01324a14cae10288090c254ca62cf8618a1231194848532782fa11746b953258e961d127a8c5eb0b463d428a8c44522a14c8e34d83d10e71456e1a283ed22b54c8622090b2a63f11c42648618a63b178c48f531b9cc6394c98cc68509354c5e2199266a2ab038c8aa53118bf2161430a51018876081a13dc27b04f218ec88043cf8bd20f3a415d10b10553d2e1f98f4aa1e305448784ca180563282900c43b240132f621684270d6e10841784183809a060a336c66d197945ae223916a9d6710dc9884cbb8cbe32ea6f2c45708aa2e3a6e9ceb31ba60bec6f25315887a0822989c0110012033a988d0150411433e0a790cea61f17f42fc8ac4a61b035c3eb52f18bfa249a663c459198d) (ReplayFast.packedGroup 6 0xbdc08b809901f2015c7068feb030601d2039c0250cae1d943d5883f00e63f9c19a869e846b195c33f8285046a20fc34f82418dca1db474242358db2413c68f8dce822319fc14284d11b9e08d474086571a66044441f904f1b6508d614284d11b9e013c11a8db3209e04543d58307217e3a1415a8659268a0b6c727802b048237dc1ab853f1d1d08d614290b91d1619fc08888651d01044637488a2805319fc142811b023236cc6e782d90052012c3da8fc31f061fb47404043991a401443640018dc219cc11a8111096a1944877869f1cba010c4218e0d07763d540008df70392233683a85671ced2326004849c9177114498048b987e21c7245ac227044a17249f548b18a6e3ac2457c00d001206ca455c125071206f40c548a3852e228a44ec1ff231232f244dcaef13f62ca4592899b240220249ff489388ce48144494897a69a38aa449c467058a0c2c13a844f112646240ff92629127113c23382c5197a3f449fb488f87b208da444c4370fc61f947a687990c3606fc10348858b4a4342441c45d117122062198b1a90ff310461d487d8bce2c6243cc149273121c60fe920a875b108c1d646298bd618a2436c04527dd20ae2d190828e03508c38047d98896456a3e8c05b1055060e14281828737119c1cd46d59f9a484a179cfc905e51a8e22492fa8cfb10cc3e8464d87a644ea325c3d320d5003e007924e8c8f00a469d46418cba32ea264c3f922950b5e34c8b2a847313bc2818b14846f132430a41ada66220ba07ec44f19ca08dc11c8015252d006e6ea8de705f23ae200cc44d2771005643881d310da00543ec846900361a8c00c820308a6106c11b823305ae0bac05281ad01f9006e442886d0fb2074c8b082d6802b21b40e9841b10e2006c351801508ce0064325864111d2191c44285f522c2193443e86c30e9a22043a4464788a6106c11b823300e233ac05282eb1155006633e887e802b192c32386d1046a005400c80ff11761b4e9608dc48d47074c46b467d877e21f2326c89b0666224a0d6c327110601c447340fd80e222d200dc2351c8a21b4325864700361f6436989171d19006e0e988710d4621f41df82351c8a106c67a84530c96191c11b80150466006400d86d505ae03fc74682eb01fa0bec45a80a5116201c62f48eb28037074c43886a310fa0efc11a8e4500e233d4323801500361934233871b07fe06b47498fdf1c1e0e4443c88c880e3223c43688710372192c3238235002a08cc7228e370d46021c15d8d71008a0094038867d0eca3a344a08fbf1cbd1a8e32586470c82226c3518e830dc21b447464871846608d414194271fd1074e3238641046a08cc438888905061a8c0e98473105922260e9887108e6227443ec6470c821a8494041d3a442074a438c44508f621c448191490c96191c3698461046a22ec466825f1d721b2c4784871a292192c32386d308c221f411a8e451d1a0bec00a801b111222bc44b9131035a50ac4384cf590da192c320938e90db223c436488199ea22041ff4e018e9a466a447ce01111e235a709c3c106864a82447c88f03a6118c910488f90fa223c43e88bb0c96191c3698101252608d406b8dc59b8a0bec6e64e11887632e2700c33d120522661ba83fe9103190432691bd256921fe1e6889890fb07f47c040fd910621fc43e80fd110137060ef81e90ae536c621b85e9040d36ae2348ece9a7b144c3f74ce5a5da4bd264ac3eb28392e2611a823705ae486418648f98c0e08a246fce311b62235616e82db1b55230e2c687110e6922e60c48d3c911710dc64a48799116221421b84710fca1e6443c829f11f1229e2c893e49117116422a888a8c5318142d18628914b04d47a848a18b1a4fc23ecc235046e11ac74e438d8bea083a16bc2d7114222c419988b885af0b5c4528327114d0b5e18c831d11a9074e6e088c32852118c230846508a6106c323864d0e3622ac45d888f03ee0b0c11a823904660c5c18d889d10da0fd47f18b8906f2018c700887911be04d40be83d30b42384c7088e1519ca074c1c682d70f261f62700c015003607640d64dc1a852118446648c3a8521194447942908c622ac45d88c3062e22745c4831b10d9230ea148463117622ac16188c308721184466834303ee11942298015003606b443c817d1b82034c66f91049b83118c45d8461119a21e40be801b002a11940d682351c020be46e04b89810e2e2286fc5fd21bd50ae0be8e0e9bab0bf417d8dd4a853508c0078019002a08dc11c8445085e033c01054278c8e19043514e9d81de0c2a6ddce9d05b236ea5c4c23504662e22910c2370472110497a92ed085d3e0623284451f01389671292211c7e0a1c71754258df20d7a9f8c60102fe4fc2941c43b2505508e0fd82370472114421752538bfa180c6374e3185ba0b64718434d8686494a188c467058a0c440fd844d085e0d2c1a69355017a031400e542189c64572a0fc08504920ada868c70721a125ae27f84fd12d550761348fce93a302c40578a0693971834a0e89d11395507627684f7138d506e1888cab06155066911941780220024064541588ca45427b1c189078e1c4422e8f629a7b160469e4b85970a08729cec345231d16762fe85e30b3a4e72a03c0110012501a1bec34507da0df2a09c5e9015e3aca8a1c4932285504626385c30a45503e2358850a703)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec43687dd0fc217a422c92830fb6180c3f688bf1fbe23d23f6c5a311d91f8631387ed11f51f7630087b302ea331a27dc88709f621142e3857b09022384437887b0b52169c47d88fd0c021a6425c87e10fb91f6e44388450bd2171c2bd81f7090a12042418d170fb6208c3fa88071002131441f86e509ae12e446d489f8d3212e2422c89f110e2244380846b1089227e44f88908fc31f843f4489f89f621bc8998845864e22f23dfc8c90911171e475888709021efc2e388e10d3233ec8318d048fbb238427a843708b20ccc4568327117a1f747a6821f01a6224c42247dd8bd2120c3cb87fb0412496426280a521a623122e3c5e9086e11640fb848509061f743ef85c70fd21e5c0bb9217040e0efc09a81bd03de21ea44ed1971e79210637c852089f713ec42047ef8dfe1fba436c48510cf179c0a0907d053d214e46788478e3a0232422d3cf119d210e448833f110d2106241911f0bd244e241fc4830dba1b8c26245c783ee121424185c70f5208723f6d02911f91efe30188f28f6b04d40f647b3890a12040bf85548f631be49924529887e401a293c5270b6e14a23d7c3e503a242f439a47858f0a036c06b8ab68f0b2ea406c8a8285c30b841b74783846a08b23bbc59f136d1cee37c87388603491c38383008e3f0d149c64703901238421a6cd2923a20d3235ec46723811aae22885f524851a8e22680c31efd1a7e1e683d3078e26b233dc5ed0e9119de1589097014519d60a682b08ce7181c12182288cb317f456046578c32185c2fe8591158119460ca91f103d6039c075815e8c9f07ec6f685dc8c9311449734647a8161d622bbc2cb014515ce00e816b02e202f495844d1889a084a236ce5b0a8a39ca1ddc7591d19099e077830e809b01341338ed8802b005444e4399802a3d521abc015280d0c4600a8310867f00549fd42f5802a24d215ac01516110ac600a8866855b005484842ab802a1a8a14ac01525ad098e00a904a84c3005485d4243802a4902120c01505e908fe00a928a846b00548294233802a336a111c01523f9057e00a815e83a7005438141cd802a3ea20c1c0152311044600a864e803b005400e40fda0921d1207ac20d041e106c072c5c90451027e2f791b8802b074c07e801517110236388800080f311b4817407584be3ada025c5e11af1011e28a85a30ae501162359296808708cc00e82cb2016435413e40418e761c4a01fc049012a0392015d371045100a632486c28047015c01180f4800300040148e81007a3d92014c00121da000429f8e8f0e5a39da011c0f90446027a000c075007e373c0118e811bee00ac0148657052e390c0208d6f008a3a1402188411f8632743f68ca11b660b4474780391d621c7c1cc8e6b00023a2a021cd6f0052390c740829700963974257934b008e010c7358d350dc236cc7458099022e4dd2025c0291952390a022cd6f0052390c740829700561b949a28fc31082010c6548e5c808712bc91440418052390c7408297006601047e188410eda3a143728ca91cba4d2c0228e6b1c9e0aac1db4041852e32743f690311b6500fe7e28e350052390c0118e81052e37dc015803f05ee0bf474580411d0a1b949a28fc31082012c6b781070085012e0118e811ffe393c02580458cea4d9c25580448087008c7408fc51c6a0a5c6fb802b268a1ec41dd86e50052390c44f86b5125e12dc70688cd1cb901067e28e350052390c0118e811bee00ac01f82fd1d161a3417b82970cce0c1c6d98105193a1ec41dd848b001200cc13e8faf1ade0afc35a83a71c1900fe01f8d6f0082041c03c8e85060e36cc4ca8d3500861b8425780091d163da472e4079852e1b94039d34505b62b3a01fc033008600fc6d9404ba0663972021c9950dca21a4742403f806600a47218297060e3a14372934505b61ebc3df833f02024134046866b0085008e6fb80731b9e012c72e90691ade008c08388531c8600a41468e35007e3efc337805f0a3e38340dd812504c21ad4727876705621e0c83b925e809737dc8758db300f2390c7e2804b1c6901e6014807480e701cc03acfc51c6901ce6fb80291c8643ac8738db31cba012e16c802b00f235bc14a810d008e1ddc1568e4f047e07340e38e77207237da021c0431c9d011673b876b00871cbc7474029808635bc0148e5d20d23a0432b90810eda3a2c74286e105b61aac0228dcf1a3e1ed442386bc808b010c6b780291cba00cc9328382808701140148e5d050a010c740804b0aee347c745910b1b9d012e01287b51f8632749a28db3060e3a12021c02920c63972014c285009a012c01480431ade12b473b90eb1b660b6408688651d1615dc3d987b51d0a3f0c64f867b1d1d010e7c1804a8053012c33f804d050a08ec0218d6f022239ac014876d21d63a141778db311aa090c49b87ab0db2098c1948b608087012c33f804d004a01cc6d98647021a439432c804305ee3a144228e8a80e743ac025c04d1d02195c02580751ade009433b864700e639aa03ace81009619fc0888e6b00ea0904451404b9d0219fc142823b04ba12bc25384ab1ade39ac73b802900ea00cc49f8c9d009e1eac6e786d9009501d6740823b04ba36cc03984af095635bc73b8029005a24fca0b924921f617cc22685371e7901ce6d986570cfe01341428d0f1a2608d46b7802500e61b643c28ca71b9e) (ReplayFast.packedGroup 6 0x4a343b986c501a650820bac12d02e90e261f2823682eb01740d941038e964592002cedd19dd000e29388bd000a1f8400188d911f623d446285230a4e178c24288a70fe6104c4188135077e0f3440788cf0f621482002c527000a040c291800311b210dc29385e303ea121424190af0c2a104c41d841507ca0f343f5891710f5040e45e852680834f4441d40038082000c4488d0711fa232429185270bc607d424284810906161441f90af23e24f9c67d40418082148c293887b020623ec0a088bd0fe5040e29388bd0a46149c67488c5248e040c475404190e6149a001c5270bfa148c2f18175000601044668615082a103441788311ae63d343cc8207026a0e242d2887b1a523f6c0de88c5119e104c383938b11b10e2629185270bc6010468088cc8207149c35b88ef1209010629380058b362382001c5230a4e178c0208003081a0012020c5230a4e178c20a80058fc22332001c7e102ea149c2fe85230bc612e424088cd0c2a32c46b988310f3208241038d0119f615842b2855d0b66150c689804119ee120467d8005000606e46e08c8b02060e240c58391206633ca1c4c48119f618dc31a878b0f1221543b487130d6a0e141c882831f3e33ca020c0030c6a0e24455878d008105d643a81750aa51ec637c871e8aa7149c47388d90f6223f20bac5270bfa21d429185e311ce233420a8d7302ee18544178819090a120447e81750aa61c3447d88cf11ea460446248758a46149c2f188bf10ea233425c85b11a0121d6293859f0b0a21d245fc5270bfa148c2f1892f126a234c45f84130b36237245fc3cd07b2232c3ec88be926b24bc29385fd0b0a05d429185e3119a1054206931110761fac48bc8d9119e499c48b492f8a4e17f447e858502ea23fc46749178fb22312481d3550c6523fe22290b29193232429348f787d23d5a47ac523090a1fba479c86d1ea523c621b81890c022e12476c13f07be3dc2291c4b90a4623fa474c0a5026a0e32443c609044608b2291c523110d197e21993388a4723b447485228cbb197c32e88ba91df120c2f084f7274633ba108c211083647aa476c523233221ce2cf859b10e523a62c888fa91cf161447348c98bf22322409c211238e107420d80bf0172204a473c59111e903d607a91ef02ae053443648e58c1214542f981fb044e4fb4837822281eb065c8f591ef01ea108c20d80eb1e7a476c158486f8c1221b411388e527d91fce24285df26de4f92291c4b911fe1fcc2918887090a120c43788e3112207dc2fe90af237643b468048e38c12440c2328f9323760e64114486f91b2221c47185f511ce0f9443748e391c6239e45e841291cb02e411148e387b22312291c52311f9236e1e988d788aa08da466c485090607dc2fe90ae919317ec47748bd8bf623ca45ac51b0342054c74d48a38bf61362446c4ed0c21148e29188868b8f1ff49be45238b8e46642914199831e06641584813a1e221b412082248a47223429388fb237604d42428523102620047c980a511e60344475488d8972223447b85e511c9227643688b4911b177c2f088e290db03ac073801c908b201406984d882eb12142408174908711ac11a82248f6323ec2fc84850bbe229c3d8841310621c9496645c78b8e21ea40fc81b08d217cc1128f53033e174c15886770fb9206e07591e88b8f171c4434413890a120c30a8413105e103420587de8b8f206c0bf85c711f622440c08177119e40d422891bb0466016c40f4413890a120c11b8413082a42ba40fc4810a6e395240dc5270bf212042428555103a20cc30a87f38bc223aa3eec1cd20b51ece22885f527c60e3401e853f091a199c45d40e588ca039484745c78b8e221a3d8c4850902154c7ce94028c5f097c1cb45c7890a17d422885270bf2177c44e880f1fd9149e25c88fe89f7051429344b98c5e171c27d88450972221c2f78757211e029409a88eb090a120c451462f8fba12e22e3c62f0b8e18043d987b10fe605fc43d47f3908a171c3d986010f62062423c88ce8f6312e42f38845090a12042aa881b101e1ec23d9c5810971171e25c87b3111a16042e347b3897215fc44885c789f6211425c84810906347499b80d302ee32bc47944fb91c223cc26f88ea897313ec46c87b311f6221c25c85c70a6a4c922e3c74b0c6112e647085c711fa17ac25c887b0b5216243a5847926c61c74467889111e61c440c49143092a387225cc8e10b8e23f42c5874b03ea23842e388fd1f4223ac47986990bd21fcc25c47b38c5e23ec3a58cb7088617bc101848109064ea43168631108621ec47085f709ba162c3d988f3103e1d7c26c80e3228a22f2317c8fd0b8f21b42d188fb119223ac30285ed0b8e137431748c98e962112456c74b0c5d228e2f287ff898e1ffc29145c78bca2114436857b090a120c68d93250d6e1be42e347b18f6214823a0cfc919321d02436c4fb10da2362437c95d10f521b630288538bda1d2c316484589f6236241fc85311f91fce2408d4720c6352a293c6ff0a4d13ee27d88ea8973121424184b90bfe1f7c3f944b989021a6427484b8808f18140234175831235140ba85549047126c24e863b0012122a2b8c68f0ae11fb624484870012435a3f0c8fb0fbb165447047db8c7a130a27dc90509f60cf4199886f22e222b22e3c4c50ffe148227dc8e1108a171c443857b09ea)) (q (ReplayFast.packedGroup 6 0x18cc7f98dc11f1a3e2c81e8fe09b83118c16292230c66004c46e4d779aee0a3c6c7466985e219a41754db39f7610ba6b7c0d91755352e3e5883a9a3b124426c4905920a34726a3c59f138135063068fb09a77038c62e4d37835a3d02442c5f1110934d675882ea9a6740b47ee4d1f8b36258a68ec60d1a2f1d34689c60d0a164bbc7364d0f8c1a141c5b08e6c95c30cf4192833715c134062cf89cc99f711545494cf78b76229a67ac33d18e133ce19e8ce5864a2eea66dcc5b0282273250ac325142932ee2d98e6089b317ec25f84e109b132be2c88236954b166c55241058bc6041248bc60d122d32b66168bcf24b228d2482c60d0a1a25ac4824571832e18242b88e269953198c3504045858a011258dc325175d25ae277896b1635329e01b9010994330745e78e111469327622f8c5c9917394c73184af006635924a4c1ff22b1246e019803d03d9243e1ff869f22cd22ce459891b121e04fc4a44c7b88b24c5a62fc60d0a1e256c7304c5d8bfa4b225dec6bf136343d445d46b38d6626ae05084c28d3f26ac34f89b093571a7c1f283d9135526c64d883df177919161a88645208d315e2fd897289a315d461c805b127e134261cc5cb21b1301e2d98e78976745e415242f39a5e0bca5d2d00b01451e0e2358782973b0f2c1eb8bc897132c846134b71983a2da619e8c6696c313fc2778b1b89f230e22e6c5cd01452b4e1628ad2963340cc8858f90962b00bc1c64b09802e146c8904ad3889a4822567c59118b501fe1fc824700fe4722439c83b0fd64c5a0cdc19b10e524fe05e893e9567164460f470b8d821c2a45fc5df117d2aae21993d30c2d286e219888e940b0d2c94b49359542238619e8aca91b71d3468848d38c1211ac7a98229034208d2467c5df0bc22aaa45fc5e118b519b69d691a708c622fc16281fb23763e4c94b814d0cd921ee02a857490e7064400e48558bf613848cf478b8d96274a2e3c5c71a59154e3c689ad22ca2154306878d12ee154c285878a90ab1e344d69165135a25dc467897703ba1e344d68855272215723c6c9ad0e9631f44d688730f1a11148da88e112ed1e3643989ad0e9607744bb878d241a2382439c8db12ed215642a8a588f1b154c3c68a5890ab31fc281878d97ca4efc4ee4673932e45a41bf436d848e3ddc177873d20a9077633989ad03ba25dc22288db236a234a014c36d222222ec31f80288ce726b40ee93af135a07748ff91bb029a17d47cd895d03f611144bb88db08c60b14217866d8cda3e3488841dd935a07743398445228a15965bd8c7f063a2ed20eec67312ee234c4bb81dd135a1d2c25c85648ce726b4222878d0ce611ec049846106d21002339c78d135a46ec2fa8f9b03ba07ec22289770e9615742318f89058a19cc7a283a1085e0c34094929d0c163a9429e478d935a07744bb84b90ce645943c646738e9615962a985650ce51e2e4bb878b01f637822b2d30f0aca20bc7a68ac513ba3f6c60446d5802e04a487b4565926a185a1ced1cd195a22ea0eec9ad073a25dc19f85f5211e154c2b28f9b0c924924285887b211a1c740ee81db26b9154e2a98c5d18f5164e4ea8e60873b15942fa89ad08ca3e6c0fd84450c92338c846809b0daa10bc1ce84748acb17d44d68465211e0cfc0fd89770a16215401582c51f12164c1b3856490ab215463f45938bea1194847833f03f616b4502887310aa39841628f890676164c94b83f502524a72502cc7b0aa6428c73049cf8b2a1bfc39c49ad935a31fa4dbc40f252926b6618833d12ed1e2605887888e0311ac380417582ea0c2a240c9d5090126562c88b709283177c2f08c5690eb21d46da493f818a007249bc4370866286a49ac5e118c11e2635d84ca800f062c3c48006925f1bfc0a28d36922f142c482c74d1cd923f62f185e114810d661ac873891f71b0435f811091eb0fac12383451a92265c838921b058e054c00e48ef8bf6036c475c6cb2841239e41d843327b1238663f833b164923767c6835091b72ed41948c7e91b30d0c1e3929491a7234c56983351645234e19d832d16f1233e9d5855d8aba2b7419d8bb2805711ac162844d117e00ac4218235048248e47a9402b831a053401548cd88760822465c809223d2326a0b900c918b16a49a848bf889a4ab243dc4431eba21ec8f848bd8b362e72455c69b07ba1ce2448ce39225639323c5c78b14fe036c559487b8b92400243ac875016202bc502487596d202b452047618bfa1d8486f48738a06317242acc510dae3ee4733483f87a638523f9c455181100fe22c8ac48007000c01f4639800618e23aac0030ea9001e00180068eb7000c3ad474f80061d3a3a8c0030ea11bee1f786fb083a335a3f0c6990e6d1ec62318441058a41447c447a78c0603649c0478d958a03ec36b8fb91b9a1e2e06b80d917491da622b8bb48367433418281b28e2717ec2cf88da8ce7301c38e86379366000231ac5fb139d159622185f302aa059479e8573046a468c7f9456187ea35022aec3211649154e28184f918bd043e2fd8c6a82170f2c7fc41058216041408792ca8a4f167c6584279a36209e402e908c8a4711aca078229031a08d2290c5ef09823cf401a84690ce6026442844c5a3760e647c944b988c20fbc88344858c061b2c07184cd0f4e5082241c5b50b7a491c35b84c4890316b473c4413858a) (ReplayFast.packedGroup 6 0x35562fd8ab89a2710dc79d81bd242d329e6538d1308ae35542f085e3117e291c3278d2108662f726f6c9970df204d43d74d559a26054c6a792cb01c60c9c6384d4f864e2b2a689cd130bc23072689cd1302a6475430b882f1a733d342668c269a27054c5504ca7994e17844e64ca79382054c4c792cb01c6274a649c2c70592130a58ac1211cce42d471d492188be34ea481c0c11f8a0bba472c9a90cda285a464cced16b922ce21a91ec913b20c43cc889c8cdb10dc327c59f07ca4c7a0a9c5f30cda193c0a988b3166a0cc44a148b38cda054c32785f306320c9449d466d8be619b45d1832718cd22766768b348cdb17cc44e8bab0cda274a44ec5f30bc217ec9cf860d0e9a22744d48a1710621e649df829f170e3f7c5d8489d8bc217ec43784570b3e0f941938237086e297a437c32713c519b622b859f07ca0c9c30c8a4b107610dc6a7464fa2c224122f9cb990b9b1b5c306874d1d1a309c3658c368743088c11442398c12145411c8d3901d6045c3ee439b83063dda11cc5f30c12239405f93ec841b182445a820d017e02e44368223044d083630488b5041a2274111886d0471083622481630419054e30481fb0bea11447c991bb23fe21bc0a981550c9e2c241a7d3df13610c469819305173108e67a984250b9a4fb2109c25b007600dc1c640c9805a2c52011c90500464594482802301924eb448280230192469c6838441236a19b410992ab119237da109c463088218cc7f98f8b1f1a32ac9aa8c9311650326482802308c6084c220831101923d5c1f483f51a42329c162860d0a164bbc67e836f05d62324a0c40c9920a008c23182c50426110430680c923ee3e241f7850b25de33f41cd83a1255638ec6fb8239126103266538311120a008c23182c504261104306850b25de3e2467e842f1c4e005c006834f02aa3fd406489029167118c16284411f3249bc9544507884e141c65e4311920a008c10983111eae0fa4653896712410c46109860d0a164bbc18888b302de37c2188c213120a008c6f68d1306223fd494e4d13a5e235546894ded8426241447191f71bd9329e0fe8ca700451f5e7188d1f0fad38c64a1892701c625ca70ec915124e4c9c4a74ded92ea252c48f88d9129d15be342856e9a272454493897512964cd44a74887a362221a654cded12852486689892685471ca478c40238426008c48282a31a0e24c407d860d0d4e4bbc2868dc91cc61a7449042a38046084c48282a320f6440c65442a38046084c498860d0d4e4bbc28682a29bdb25cc2668926910f272491d88869a27253c48a8d55264d008e01182131a2536ce38a928e9a1f252c92c891e8047008c1098ca9928625f44b98927090a25b246ecfc50e7f339c17642b58cba1a82011d1f7120a119422084751bda2414232860903fa11041fa8229245606840118db3056a237411180a10e7e177246ed1d71bd9008e304890508ca08a46838ded085211040fe80228427084c687471b8a2a17c42ee44d18e36417c7fd439f8bf645721b3c4611fa109fe1fd82bc8427084c1b38905275a09fa1b3c9050426198c13f91a71a0e118c16284410c1a46d41b392ab1fea37dc92588dd18bd0d9e22091b50c663fcc346920f195109fe1b3890504263e241f78f4523ee198c23182c5088218342859297074209fc1cf87b106964ef49558f8b1bee096480882ed237622c426843119fe609d41884367920a084c3068e1d1f12198c23182c50882142c94b827f25563fd4713836f06ce0bac8dd90109c4f118c162844108020d447c693bd24964a6270ec2130cc6329e482910301e2234c30482c5088247fc6538dc50d8214548074645801a09243224ca7858a11046534dc58e7e1afc8904c5f88c60b1494b427f8c6609fc2994663884e22dc283c6b719250b861b782ea850b178c995423999fa0a141478e2b1cc6198c1708258842718342838905047203ec23286090426317c9a446a988ca341c8fb840108e908e6306850704710a2e31f86a8847324141098dc5012211048598fa504720a2a6d4c6e11ccd08e627784ff04720c845cd428b9b52372471d82f915c60a2c142828f1c9238ac73183f724c1221e4e491f9110d317e90f8d070121084e4828213088211d423280fb0c1a2d842838c5e9b8b1834654c5070a65317e6b78dc8934b265c7bb496b80661bcc045487b858e028a3c2c8690a7e1d22379c05100aa458a2b9c59f131d143e1238672891f40cc89183b888e74d1c156c2bd19520ada109c60d0a1a084c156896b01f637246d485330f0a421c73186e5060e3992156c213120a11cc304910304523fdc8eb90e11aa5084e3068507120a11cc1fd821323ae03ec304922b1fee022c6a94213842624141fd8dc48427241423983f507de0fec0fd89050882183462f850f134a17cc0b281551e7a084c2b980bd055a21ec379929705ca123c3a4487b81f614cc79f887a934b167c4d24ca79f32329c1764d6f9c3a035c6b74e1d9572036c5424e1584923f1a0e0c1c11aad3836232860903fa08a415680a10ac537de162844122de3e620dac1b51aae35840e58d669bdb440c4824de788520b1c9674de19baa3c1c3708f109bab1b743728f0893af07fc7de49a58c1a269419489d69b9f3e8c80e85749b8b14cc6d489a7a82e48923d0c5fd0f42437a4d2c9a70b1e26926e0c4630882))) (q (q (ReplayFast.packedGroup 6 0x167c2fe85e1264e185460688310ffa34b45a9832f15e112f67c980a508c6441c200839d077a167c2fe85e1264e1854606883109ee1ff44078b530d7634b42658bc117f6170c49743bd88c6441c0aa91a300fa03b4187830b267e0b3436841d782a6118c0079107077e12e47a284bd04ea271c2cf8f93014a47fc8dd901f0bfa17840a9861510621ff40eb8b4517d21aec696832f15d1075e2f085fd0c2a20c44078f93014a075c27d85e10bfa185441887fd18f21aec696832f1621075e8dd81350bc217f430a88330f26075c031875d085218345bb86ff0e6a1c341de83030adb1414090427588c6055413a81ab01da0c2c1878429059a0ef438b86d0897b3d1425c82c509790556221932f02aa0ac224bc82f10623d343cc8fdb0941003e0a9800f092e010a2b4d3b519d9125e2318441058a167c56584f71e321352021cacb127213dc9da400f82a61784021859d1ed217f40808a0714be33bc2cf882f106620143c9875d065e27ec13483ef0ad210a416582cd210a125c7818717143a06ac0d1800e8ad309a42318773061a034c52686c5073d125e1ef854308524214781870d02ee15b42b4873703a2075475d8ea70d32050c24b459d8bfa17840a9859d1ed3167c58a459d858a1104231889314be034c0768cef149a005441792971fa220141a5839f02221b1490840438bfa054c2f0859d0086167c99386151eab20c43cc84a0808717f42f084450b3e185441888330f321d746768eb317020d141f480430a52080496880210356463a021c3e9068a111416582cd0086335c64a81ab03461c5c007c00f0039010e1f483450b3e118c56c83e70d364b1439c870d0df23f3c8c09055249a09d40d180428b3b17f40a984630bc21104162859d0b3e18547278f199eae3c4686683730d6e1b042138f6b18b2060c076941a8b3b0b1422084630bc223dc44980d301da005494b8fd10696044413b830d0d8a3c445f08be90b3a3d02788c5fd19d13c1e2fe8ed98bc24ec2759cd2919da2d12727c82f10623d343cc8fdb1a7734a45e449cb814a0b82016c11f024200b406749c7a376110c0fd84610a52275c94e475f89c22ae22dcc4e10b6713dc525456391c62b2a293c083057512f622180c300324aec9a042518bc6291a0a9c251174609440a984bd18ce149c88180d30b6a16e462a84ed0d96136c3af88351a021862293c5b50b72315427686cb22aa2aba25ec251139a167c1288c551c9e054c1288527138e31542fd8615105e201430684bd18ce1b5c36585b31ce512f688184650c1208a406981fd0bf6319c36584db097a1b5c73985f10ac5271e1288aae8a4f117c29389cb1a76271a293c45f0a4e31524cfc59f0b22267a752c5fb1d3720247474cbb9aaa185a2cec82f100a0e7a17ec2fd0b3926765a593271339135626a898e993b0bac124801c962b289c99389888b3b034c17c8b148acf399c17d8e3a88e74c4c08e42f19c7a0bec73942c98a0a39b2128d2c308e6256c7594111830623ec17882ef0592402c128811089ab27c49c28a8e8943289c6768b5288e7310430c882f1e9a1b5c306850502a632ec2f8851509423a6c75284731a46423c7308e6720ba1d6445d869921260ad473144739882186441a882f1e9a3a943fb85e109aa12448198567173e2a1474e8a170d32167425d8b8700c601bc1f4847315c5159e2b380d31939135662085e109aa034c64e8b9f150a3a7450b859d1c1b3d145c34c9d8c3220bc7a68ea50dae178464e8e6689ab1b5c620856709aa2eaa2b3c619105e3d346458567023d322e52684cd13e1159e30c882f1e9a4e149f48be1099a2a3a250c6d703fa119430485dd220608a47308e0d1cce02842b38759098612846454cbb9882183465d4eb987be4e6a49cca7719da27c248ec91d19da24e2486c91f127624349c34eb793a2247c05a893a9d6718342858eb301f638c46e44eb38c1a054c285802311c6033436b8eb31d6e2eea759ceb91cce36b475980b117013b3e18d832917013ae649d831d12f93ade5d58a170fce2cd2759c6cb063a2dba74dce9b13a620bc758c5fb1d1d32763658c9d15713a965dd8acb099a31c274ecb8f264e2a1274dcf4d1352274c266898e922713dc27c8912955b2ab427e8aa29d2706f484c4e319ade38c23c2c03d0f091916004864491eb113447a48f188ba23c2180c44b060122262f188889d1f17849cf4e858bf23a121cfc4e1073d37563738dd491db10ec476439d806e0e7233fc57d2805013633f804c8a5311842944cfb88b233ea2a9c0230aa53a2e1628772992b119c64a46638202198a170cf89058a118c65e844105c13a162ef93f8970b11645c2405383d2014a461c3d311853a0622c8d7285eb111c17a4e778c024e82735c45708b22a1272ec4571285391622a8c0c82a7391462a8e4502a6393e2738c3c9c8b31040a94e438bc20e2271cc4350711306e2fe8c1a9c6b10dc1c4c59f0711389e22b8ba2994f178c60dc437046d149e071852691cb112c0e9874486ef0ddc60d84e118490dde27684f718290dd667689a282a70ddc2288e2702a61164653860d174626a42cf864f0bc218649938435086620cc5c78b35170e1e4c3ae83748f5f178c2f08a0c86ef329c713815308b223920a9cca702a62a121bac345120a030c46d838d0df204d41ba837726ee1eba713cca71731) (ReplayFast.packedGroup 6 0x2ab41289327045a003c55685fd02a60b342768c54859b291467488f717b5092e0078aaf001e054c2fe82510c2e20bc7a68fdb17f223dc52393bf17b908b660684ed17e906ae09a81a98e0e4e2a0d1d3c312d905e6011800f16d625b46808251148e058e754861881a30b6c1ad400f801e03440d1815302c6234c0bc891523c647fc4c4417981a2274a0b1c023134504461998e4481a303440d1895a81a306a40888331035206ac0d1802316a60f2c22a817908a217d4088800f02a6167c32783370c321034205843315b220bc4188833168a1ff43c988050b3e18240fe85e116de17ec25f87df0a2217740b1817703aa04340684163916a1824235822d0f060c0c07882cd0496058c34884d086071824116857901a63472088c1a90346008c0d5893b129e10d408841798352068c01181ab02f106a60d1895b0346003c2f081a911c60c0c1b980b1186e1aec1d783670c2d0ebe41887fd1a5a309a1b9c8e312b10c0e471802316b906a60d180230c1a033418181a9016249da0d4c3030346008c066860d03524f344ff41a98346008c007860902a611ac2f08eb7140e4efc9948b45106220d441981a90f321dfc3c98b53040a0f4c9bf923116c50c0e0d18023121906a60fe89c9035214a41819388859b1acc16684c286cf17ec61341aba3ee003a0d1c00f0c124db40a9417b8cce1abc361417982f610d40bc417b940e2d4c21b811082f3167c327861908aa3d52088c4550c9d01964738e8e801f0194007898e80cb003c03281111226245a088c0650bfa003c2f081531382278c27b8cef259620c441d80d30f321fac19989a311260b144da865f135e04444c480c31eee0ce44cd4111a5ee0ce40528f77133501962fe800f0bc2019401189130c2e20c44f1891513461ff435d80b11aa2274a032c5fd13c633bc41887990ffa01944d18ced0d7626247c980a51a5a274a064c949253901960a985fd13c633bc4188799105e201427b85e122c2262403289b508ba317406986331f1a3fcc319868d058a1104231935511f6029446689af06e63d5a032c2c50882118c44980d301da274c00a84bf09b610bc1b386c5069604449de404385821712007c00f1e0e010a007c00f0046178441887fd00ca032453b8acb01621aec6a88ab881930194007892680cb003c30680c909f201943a68d4080cb0324007802302a613e44178f4d0bfa3f6c41887fd0bc20bdc032817918022d4c25f878882f30cd4231882f100a3d345b780d924fe086c362817706762b641f782692152335a032c4f90bfa20d43bf88310ffa20bc4028f4d0bc231c44808b81097e3db406c927f09b202c4208821b022619e4265876f02f605e403286cd10961d52064c00f0c1a345c00784fb088607ec0a98463105e3d342fe8fdb004625f44a7893b065e24c41f782691b66158c38b8573034606ac1d7842f20420b2c32e801d01920af22b9c26907de118c417880519ae49a421480d3061a1b141cf89728ac709a48e183b502ee4e0c1d644fb90621e640078023123a13dc48644bd88ce401a200c5e10ebe32ea127d3c7151d0066162801880871d7c2b98618801f003c200824f008645841998a768803093c565400f801e093c55043db8e9e1d92166c2cd06190ef607480ed0039093e2f085fd2762010c1de85fd105e3d347ed8c0d09ee20cc3ae88310ffa003c2f083db0666093c2cf83e5080226742f0917e88031adc372873b1175093e41885fd105e3d347ed8c0d10761fac3fe81530c1a113416280c300323dfc2fa8401049e236a200c6b708b24f1c27b85fd1e9a3f6c2f0917f17810f6e1de800f0bfa20bc7a68fdb17e10ef67838153008617f41ed8459105e3d3410f80d303ae119c0fd800f0c1a11442008153008620bc1ed85fd08b23d3410f80d303ae20ec3f585e107790f6e021800f0bfa3b64306815308a2119c0fd916107b610061a2903d0e9a17d48cd909311c90f6e419875d0c1a1d3461b8d47179e34441ef86f90e721a6460943bd88b24f1c2fe8e391689075e23381fb089a0b1406186a31fa2072e334941a822309dc08841c5886e072c44492170f2e07149f941cb9e7610dc44481cb242d010e1de8043077a003c0eb43bd801e054c1de83db0c1a1d344878fdf131a301a1edc5fd058a18343a6890f1e0e20bc7a68fdb1fbe0f6c6068bf106722bda1edc447048e34d417643bd82a60b14007860d08ce1d3468a830502e23a2c07480ed089e4a5c1a581831939075e2fe85e1276220bc418883b1e9a1e643f5839d0c36344c50383e503ad0e764648a3484eb33b45ae829f16ed075e67693c5146905c62028e5113220f6c813400f82a6118c007910722c2075c13a8f93014a0d8c4c6817125ca1adc2f0856309ee2ae42fd85c682e3075c0a9800f22c209d41b1898d1f2602948dd91ff08c6110c0fd8171025240f42fa81fb0bc22c242fb856309ee184441887fd157234b435d8a7686c73e4c23191071a4210041ce83bc84eb054c8b08463220e0efc25c8f4523763e4c09a80a504ea26344e3929d059a17d40fd85e1161217dc1b184f70c2220c441987c50ffa1d7425e8d2d0d6e1aec45d8a610df246ba25eca8b156229948db8a7286c72a3455b8a7514d62afc21c84e1047a467c37f8d4b06c509d613a815283af054c007916108c6441c0eb8f93014a12f41fa92e50d6e)) (q (ReplayFast.packedGroup 6 0x156c09c81430822116c41b85c30462029c06a809683b732e47088407081219345e441a98bc209b42a9858709f217e430988330eba1e4c41887990882054c1e983e9068a102c0d4939103b6379c8b541a993f60f3c0a0813503522c7a205c069197e0f9c09a81d5271605dc37c90a523010f4e23085e10aa6161c27c85f90c2620c43cc84410c1a0a448c6889a85230a4419d8a5e8523384419d8be884db17840a9891f12ee4ffc418879919da24ec48f815312ee4ffc41887991a52252c419875d0f2620bc3e6858704da253c0c0871107a60e5c0ea92c500c60a4434b8561126109b60a98977123e4ffc41887991a52252c136897d088235241f488f71bce250c0ed8323126109b62c389271c3a08b447b894283b70db49c841b382a606cc0ed91f5186230dc2c38c270bc213dc30888310ffa45845ae86bb229e34b20edc15304da0b3c0ed840b0bf2161c2f084d109ee1844419875d10621ff441788191f26029426b86bb1a5a132c60085c303021c442ab44d796de13645a944d18b0e17e42f08c0d18e21384308883110663e4c3fe875d09b5102e0ed860d0aca03bc9b6940b0b92423c651856c859f458440d830302aa0b3a136c4430bc2054c987826d081613dc26885870c2220bc41888190ffa135c8b09009077e14445498a7703021aec7c980a509961c4461145118bc2161c30888330f263d9c27d44d78bc209b420584f709a2161c74e822d22c20c7453b44d1958a4edc604440b981a31fc5658587264d09b698784430bc2458425c826d09ee102c2c3861110661e4c2689009077e46ec09a84d709f7161c93c44d1a61e13dc2f0840b0b0e18444198793237604d426884d794ee13561978a6c89a3161c0bf822d03a20f9c571440b96f60cbc592426da61e110c63f8acb0b0e09b40bf90090c2a0efc821883283b711940618d2326821724883922b03b608a2167cf932376271c05c82cf214e09844d8430381de1342136cacb045a2eea0d9c153060607f426a85f90b0e09b451a8c37000a13dc5ae93a5179e17cc23580ef28160b1491e81b2805b3f34282802c84db054c27d826d108e289a136c4fb0bc217e42c3861510661e4c418879902a6102c077940b092e05dc4578fcd1d66033c7ab811d077e09b2205c5e10bf2161c30a882f0f9a20c43cc840b03ea1b5c29484d70a2114a64238b8e89af12fc27b85e10bf21854417880509ad14464238c00881711946068a5f030234a46768be9170210fc7a3849708ea2cac5dd83bf081513ee2f085f90b0e18544188799105e201423281fd0a2213ec294940b0f62281c222847507de152e19789fa8a5329342328a170dae0c743658a072842110406984750da60e9c84644fb8bc217e42c3861510621e640fa8d2909f60bdc077852889f713dc2f085f90c2a20bc4028e0d0dae13ec25f84d78d963434a1084d7215e034c2a5908d0002406c96044fb9e8a2f8226ac3030bc2054c63f8c3114b2119463585fb1d1e1f9c4188b7b0f321104694847517ca0fa47a38497164a0c8c5da449781de119422082c51f1218cc7f9840d1f1a3e2c65582a71a7d0c0e2f08153261e13ec2c38615092e20bc4188aa106063d343cc8d2b264e0e74069889317e1125e98784d5092e15ce4238a92892f17842c3861510621e64a06822d162a125c72784071d3a272c10444d5a61e161c2b98acb09ee3d1426a45738bc2161c30a88310f3220bc7a6860d045a34ac06985110a52285c222889320123d1450383ef065e226a294c5e1000a34a470688931e8a2d12288ca5f1a523d145f444fba61e178463f8c3114b22b14677882f10623d343cc8fdb1a5230247a28be489b7029426ccd2d0d6e22ec37c88c289a311a47a982250b920eba206c0ef247e502a205c7110c5d0ebe40d881f033e0ac4414811d005e083a1b9d1ff203e46ea046c71d011a2fc21adc18102fe2a4a181caa1173208b461842cd8bf2043a116c45f2819054e00781531399071622a8bf882f31164557415382a6008c0bc800f06e625b20bdc43508662ce20a9c153278605e40bd800f22c22dac21a8aaf18ce315422c82cc82f305e40078c1c82f707140bd800f045a24640118331140108b6007817b004607141ad81a7045a47dc2f1830306e70cc45b54303929a1c4c4b2422d8046248c53891e3155107160bc817b0046003c4a98b551452478c60a41a7886e178c2fe8459038a185411b8e931ae505ee0a9800f02f208b407789c9034e05ec1f2835b06061fa440a83730bc64ca4522837789da28f21b9c153001e05e411680ef1392069c0bd83e506b60c0c3f4881506e63d045b2815301de2724007833306e7314c72285fb07110d6e21a843714010c0e92b8111169105ee2358c2902ee272430481fd16aa28a45f6859f087a178c1e9933d182e14542f885dd02f61e6441883770c3105ee6948bcd02f6491a0d3c153001e05e40d3822c8223044423841a788d603bc61481a7034205dc4e482c503060c2c911825d1eee30745fc867d17b90b36276864e845b05e40078c1d148e2abc680845907ca178c60d41a38a0647820bcc00f139a08b44718153001e08b463393c30346140c0bc422d801e08b44b6802318ce0cd45b5422d801e30ec1169161001e2abc2fe82cd0b3e18644178f4d1fb62fe2166c4b918ce092e5b5832f161d08b6125859f001e) (ReplayFast.packedGroup 6 0x7ec19e810f08d64a5c1a081d71792115432641d78cbe3032087ccfb049d03462378101135a13e4662882f0f9a17841f28de50b0e17e411b8325081219345c740c3812e00640a9846f020226b427c8cc5066e20bc40285e11cee04e406180d1021e050e19e8b2a821f0b1423381fb15a63a2c502823481a329b4745928d01a61b141cf8ab88187025c67980198272025c2f0815301a20064061810f0bf2161c30a882f106620ec7a687930fd6331c0a181d7046224ec459894e846311ac2c380ef044a3d4c0bb85c91a8604d41f281d083af29dc4598a92828737940e583cb0285072e5a98319171d050e2fc85870c2a20cc3c98237086a2d4c0c08fee821f25dc6048b7b079610d40e5810f03ad030e23785e1173a050c06189ad129e17e42c388d68187030c0a18b9d0bc2072c2fc8587046e185467d88330f26502c0bb8fee83971fcc60484710fc61fa47a68815199a2b149b68c6b0bee3a3a061c143173a17846f280c30bf2161c11b4143886a10cc5a240c39bca30245bd8be5176a0d0c21a81d70cbe0b0c2e040198bc200642379161135a253c2fc85870796185411b882f08121f34326401988a611546f28cfb129e0b1407780c3081a0c2c00c82a90239034609c80970bc2054c0e580d1089208c416385f90b0e18544178f4d1032331c1558927127635241658143065624c2155c2ab14ee0d141958a6d07d6325466b90170e1a05dc8c98ac0858f25dc5bd810f058e0aae077936d1036502c2e485d3033e19dc15542c7886a178401f83888463072c2f082310bf2161c30a882f1e9a331c13782c712760c644a142c7903617d4148cf9301720aaa118c5e116f61da40878e3881a3054c04b81390396178411885f90b0e1854417883110763d343e287fd0fd6331c068828592760ccc4be40d181a20c0c53b827586662b2a068c2750bc22cd45c38bab086a0f5c9e38f93237612fc270840f014a04d406884ca84eb115c18c93c7168909be53b8319150908c60e5897716f6043c0eb8231007e09b6077940b103e067c94e4231821e10d472141d7886a17843b483888397178422681cb0bf2161c30a8831101e075c8b08d2112ea08c4130c931067225f2118c34507d6091c1bc909d1a4d075e0e585e10bf2161c30a882f1e9a331c0fd81d708ce0b148b08927252e0d2c4be833912622b4c11a8e8a83af072c2f085f90b0e185441d87eb22c2252c72e93c6839725dc08781d703962f941188b25067231fa118c0c307d6091c7bb8997058e098403e826f230d075e3b4803f01de075a0e5d3c70fd220540d9ce8f18d504e604b846f02a604e408084f9135a33144188799223e06a619e8a5e8273054c04b81390352281c1998a5e8353025c0a98139035217842fc85870c2a20c43cc846f0c1a3acc5188274835329645bd810f19da1e644188ed8827317840d48139036617e42c38615105e20ec7a687cd0fd6331c11881cb123e27c450b8a27058a11ac07783cb08aa0604185925704ba46820e5c61510621e642238437041209340528e3508a611546f28cfb129e301416280ef03fa491c62c81ca846317e42c38615105e1f3422b8231081210dc3268a268463115c1c441b38bc204e452c87f3181210dc1e5925711161f943f48c730ffa205463f84f7090633ba09ccb9d027217e42c3861510621e640d984551a76289a0d9c61510761fac9e38237086e287209cc7f3027106a62f081a9068a06cc2fc85870c2a20bc4188f4d0f32331c118826d13e221c450b426d868a11bc306843704120934052826d10e228c45d8426d950a32f418242318c2a20cc3ae8793068a111c22b831f1c6a27c44fd84691a92091c1f58ded1a4d06ce1a28a59034e2b140d98871176906ce0d984e118d506ce22b866c835317840d481b30bf2161c30a882f10623d343cc8cc7046209b414280ef11250a164f88d29151d09b64a59201123d08c65c39201142d06ce2f08be514b234a43cc88311d6231aa0d4c5e108ae04e42fc85870c2a20ec3f593c71c6a287209ccbe52506296204bc1530366025c0d489ad0b0e18343a68138835306cc04b8153135a47d411885e10b0e256427c861310621ff43cc92e3035230b492386b71aa2309a118c097036625642f08153135a161c8fa84f90c2620c43cc8ca1186e20cc3ae882f100a18343a6833b1a222c1437c88c317e208c419a8b5c8463309c47784131731076e09a84fa835328d4971887c82870d141f5914d0486335a09cc53b11b5025e0d98096814f1c342b1409782a6025c0ee8587014e13e4306850b278103563888af6814f17840a9809703ba17e42c3861512fa035425c893107ce029a06ac1dd108e253a053c8331f2602943ae88310ffa161c34d87390df222ec35b8d2d12e5025e0a9826d012e3adc05380d509f215a45bd85f927fe0a14417883116ee1f343cc870719720f3c2038409026a19349c584a0814f13e405380d594be0cd450340a78bc24ed475940978bc209b42a9858709f217e430988330f2620c43cc882f0f9a11040d48097014e04e451389fb01aa192a09cc44119720f3c2038409026a193457b939107ea143a06ad39107ea04d428740a780d20f9c0ea81810676303204bc5e10b0e13e42fc861310661e4c4188799105e20643e6883b0522076c50e8a2706860f7c0c087110c960e5c32692fd0aae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201c2d28799054e082c6678135222603fa322c2c5236a4372172c043089e0b9446e42e18086320432282e107ee2ee4049836d0d8f0c8c5944645808632f422786b5058a118c8da8df705d64a5c006864506a23e349de46b597723194640848518dd1a8e8c889ce8cf3010c1168679089e42cc61a467da3de433c43642638482172c2e48229044e108c075886d04c604ca33cc46f0819193e8b08042878b07ac0439244875f169428a82c0839b073424f43ad8072033a0e8c0e923f505461a5815122e9029e09f81d1014e059a021c0431901099e1e286b48497021c7b0404396fe19e4125804308ca3d1c13386372786221c36b834d06c74694720434da43a2ee2133c24b1e8a19e2125c043049619e46838445216618da125c0430cf2119422281fd0c9e40249e1936d01de502c2e48637075e0eb41d39289207a099c12587f925461b42053c0a70f1d010e0218b7e8357179c1a290ad06f604d437c93928087010c3278679088a46d433e404396fe2b2433c864f0086483433e40438d4619e43278c650d76109c6328be708722784605817d0de2010c52e8ced0bd206aa021cc6517ce302c1a189e1078a118c22291bb23fe0d8c09a8029203e31dc2178cdf0b32179437f804283571e6c1a681ab0f8e1c8c47646b587be2f1a351c6a30d69092e58689f704962c4a35aca5d18ca092c63746a38cf212e433ec32f165119e633c8c3482171154085467999020ccc5bf466d88962942334c8792306170232ec5890fc118de38e86371815195613b903a8c9f0c745dc4007827a001a326c3e51141192e33286ad0d85084e22885f50f86084a309c5e925050b062b891ee854f1f143b882c1054d17ce09a86f90be24a6a2e3c0e7010e053c0f54587810e0fcc328440d8b0e3192107c2c50819055e0ab820e8acb1d342b245c58306047203fd0cf00fd170621d926c8b7f10ec89a86ff1f2d1036a05881108d603bc0c68193081a060c892457984d23d2c74583f30af1167603d801c8b0f32043a68c6f09c60b222bcc0ed01d2507c00e42a7889e0a9a03fc2c500fd15a62d581ee8acf05242b3414f829e057400e45678dfe384a2b2d19b221234421cdc5f10876113c8808209026a02942a0873d1efd01fe03f839a8ac70fcc93445618d921b1c31c45578b7e087229dc24707f22692294c339064e2b7a1edc42508460fe48b54185830a0f6c35a4511879a23c227dc5130b021fba26fc4b91335136e43c9173226d13662f688ac89af1a6479644d1901e21e2263c5ff238912862f284bf09be131a1d0c6090741120e2f585408903060c177447da5564cca136c26d0935092e2f486bb016a33b4894919482eb05d494b422d93c208b44f182330e96092a119c74b229108b611689e304662702236c3c111e108ce19989a2845b278c4e68233045911260008f7b1cea1c9c73f4411889e1d2492390dc86d71b8c73e42e786d64372119c2c70466271427a86991cc60b9c34386810ace26a2119c2c7138a189c36b823305ce1a1434180011faa20ac4d4878b08da0e7e19389ba84671a641198e7c85cf113c3508f5b0d8219ea163c44f05530b1446e429d8c0a128a136d3e7039909361628467140908b6116824b8dae3a34119c78b135108b62f682c5089e339c3a341db9c56364414e8f08839b1a2c819830e838b26441ee902683570f140b3c2331a5104461cf8d28814f16dc3b140198032054c6308c670bf2161c0538c1d02ce2fe40e2818107960cf44b68ca7148e11442fa916116d63cf421a8111026a1e520b3c01902a631840538c67183a059c0d58a47039a0ce458788f506662daa0e6c0190356291c0a98c61014e307463381670b0e17e45ee843307ae0cf44b681cd04da22fc7138236835700640a98c61014e319c60e85e327fe10dc4188799040e34a419c813519b62f74587844b0e0e0aa20b3caaf02f222040d3940d17ba291c0b388be814f054c00c80a717f2211c63040a782a60064630858718ce18340538aaf0356291c167895b0a1625b4730833b0b5a2c3c69083ef17ba0f7c72441ab8032054c0538aaf03fa11142308c6118ce178c9ff88310f32203c6948bdd07d20d146a482e718b6336c9d991cf16d61be447b8d2717460c8c58740a798c206ac523817f08c2161c2fc8c6703b616dc116896d0a061864417833b1e9a20645878d4d0aae0fbc0538ba2845b458425c824a83b731840d58a470bea1114163822d10662e8c3c99009211e0efc0ed41ab8bc64ffca068831080e1e641268d29040e316c0d58bdc85cf491c38386b106f60b9c7da440b8a06248a204c45d0e2211f21e9c4ef189d0f3e165801c873f04fc1ef90a0872b11a46064389949a33b45b74233827e42820e6c81b103e039c11987dd039a107405f82b1048645d2180c41f08ed0b1e2fc940485870c4432a42ab866629ba154c3eb23090a9e176925b0e91093e22d8394846301a452141d7880e32e20b3c34502ce3a6480b83eb060104e63068480821f138449040c3854e45b204bc2cb0979006604b80190186034619e83311701030e04b801902a611bc08089ad09f20cdc2f08e770272030c068810f03ae113416281fb08d6316419e8b2b15a6091c7a190cd0d8208d4a0d41d788de04044d685870c1a06c454981811a4216b4704410f858a13e4662883b0fd620bc3e685e11cee) (ReplayFast.packedGroup 6 0x186c10f8f3b25ee051c09e8002800b0b9c09b8005150a0aac105843f21661042105d1cb110a082c2fe861510661d744178f4d07ee10fc50b853b21663e14049842308a605b410e8bbb171e2b8c34d83d111220e4439b453b8bfa185441887990a750aae15588850b9914ee59a8ced1745082e2f185df141d001e1038027000d0016002820b0557161445e420b826e0b9c00282ab17760b9c8e5844b0bfa2e6422c87af0c2a3a04418883b0f321fac2ab86450312472c3d7861510621e6419c820b1e764bdc09a80a50a762b8a105ca0d141227cc27b834507da1f641058a0e8c8b28443228f3b279e0fe41238135215a2e2a322ca1115ba0f8c653463583121022155ca79150629fc2c291cb13ca178c66588310f323cec97b8339026a0294531853b0555001609b8a8505ce221400285cd8b222ec22afc3ed033a1c5c1dc86930ae900165dd82e7239617f44428ba10c2a20ec3f588310f3220bc7a68543037200145cc89330c360ce40248a171e764bdc9e78135024a02940138095031614ec3c388950ea100162fe85571722282c0028b2e8aaf0ccc59a42e9831235e2133ce31196104de09b82670aae2e1c1748b988aaf0b9c133c2670abe155c5f484451f0e171e1918aee8b7f1c7400085b18e222f221a8c6f506a1157e1338137179d155e133815c8a1f3f7c0b0844707f2143a294c5851821099e133813705d2173226bc711129d13262fc858523ce0e0222dc885145910a600c898887eb1b2c6134267826e00644e084651e8e18344cd8f45136a09e412f815313ba1c742c287110b623ad2131c4ff23c104de1318137170d098e09b832717d1057600c89ae826f099c1fa813705ce098c50b413785ce04dc6f28411032e0d2433e857b010205745d581eb0bf60efc65344118e3a00045c787111769100e1e58b8e87eb0fd413343778b720dda1fac46f0c1a0d8c13181370e9a0fd452f8a270806296438e87110dae29343658f368807098c52f867d23d61b5c526842308361b2c2648a3b0d4e135a1fac363026e115c2f1843707ea1c74000840318fe30249e787e9102a3d0463544038e220c9c60643f588de18343a6867d23d6065c1a4808102ba1b5c211841b0af607ac74684c9077e191c35382371d0617ec34c8c7087c316142c88a4e87032dec3888b5286f731843888bf8826f11a41a291f107da065409b881b0b8d0de6270861086db17ec52643658bf218d21b1c01910dd098e4ae91a9017e02e413143498cfa057433e8197010207b21a3d1df223d0b9e00c89a885cb19248f7426b80322452133c46f1209092621a8a068433166c2c88c468417091c22383791a4e04d437c8e8483870d0c22d86890f9d06867b188632521060e20e877882fb003400481b682e337cc6f481c31aad02ee6c78ecd0956360203ec03d091501160058c868087010c227817102fa07f403e82c5225a03bc235804518b24d5418590cd0182060c346826b00ba23ec3c182e70b924c1a03ec17d02e202ec0dc8043034249f403e8f4504f249ac36b836283a707246af41a1843205c43a68fdf008605f48b080bb0372074c85b81a1137a29741248c3483a7091c0fe844f068a11a46a483eb21f2349c0e982711b56421474a82b883432e545098bad171a222a0bec1710086113c0be8411058a3d5c2318f1080fb4584227824707ea0db433980c102da0d1c03e416d87ea45ac2128f4680fb01f40b6417d817606e40d0817d07c2100c8b3417d834205c405d81b9008642dc3a68fdf22c2082c05d81b9008605c40d0874d22c23f7c38290b71ca2099c44c8df902fa383c816848c82fb05f40dd81bf17de289460184370e85099e0dc8fdf0e0a42dc123844f04ce0e04214900e84cf06e46998e0f02fa2fbc1338a2480fb491c383836d1a4e060c1a4807d11f609cc8c341a182e2010c1118f450341088e449830501da005210cc2230a522edc18f8b26834302ec0dc874d0c9e05c47ef804304320d9452e8223257a222c0d04267a57a09264458c7684472e546198323160108661a2844f048e0fac856853f06f5082e54e89ed157a4af444541a18a5231d20b8cbe702e2010c8b08a5d0176099c0d08043058a319460585e906860b920b8cbe70176010c0b891610342118c162889301da005494b8341089e09340c182eb0476297463283df0bd248da0d0cbe70176082c13385bf008605c48b081b9089e32045dc8a5d18ca302c4de813f0bd208640fe846524fa182436b834d22061aa4114922b01ce0684111818304920bbc6e285150abe05bc63b85991bf908661a18a5d08762b24694817d0f2e3d342ab82188b7f02ec105804322c21b5c38e81b9190229746058c7d069a04fc4d981811bfe38844579022841705c4021844f2512082a208c6b515910b9605d8043089e48dc11d873e82e30b9405d81b9121e010c05d81b9089e224c07480ed0e9a00540b8824d0306385400e440d99261772172cc3518ca2ee45f384570176193c3098a5c85c301740f842a78be21042110c08724b902ee11680bb0086083c20693ab04172ca46408323177102ee33c822d0086103464080bb234e0fdc7c28bb901260f6c36340bb80862b2417080bb014a458452e8c650bd21bc46408c0b254a113c5f3843b06860f1c2df8c770be20b943a48c6f24a619145dc834d0dae038c11088eb18fa)) (q (ReplayFast.packedGroup 6 0xd4c00182670166161402440b386a604e40208cc903161f64001800504ce150c2f18125063210244fe404986a604e40208cc903161f64001800508be147c13385f90a8606e465886151ae60374417883103123d343cc813d0632287c10393150166012209ec139008233243ec813d13f9062e09c804107ee3364211934e806300c45a940418006010409c91cb147e0d4c13380050a860f842fc81370c2a20bc7a68c8a8297150c1f0814b1ae60624513414b8b6e177c31a8a2080830d4c00182670a8604dc0208abb199620c43cc827506a6000c09b8a7680830d4c00182670b0a0d4c09c80410bc6000c1338ccb10621e6498481350c1a150c002845f1ae605dc0a583190721052e1fb856880830d4c00182670a860104002845f0bc60e7c658413d86a6000c133800508be178c6b981891962038c5a54125943e10245174049843e0874024812502961e043a788c703122342001c1390006183409e418587f20d141348f4b0b9e4a9c00e80e905961dca09ed1a7146102562cd8b62806330344a781a3144d009e1a28cd6800704e48e58031027a29dc09e8027000615b2020c5851329000e09e80270b0a0bdc09c81b9030a04145bb88a90005009e09e8a07027a112c1bf84370bfa178c30a883b0fd6485c1df88310f323cec97b8027126602544178f4d0c36049409a8177009204e40dc80410316150c1be8b528317062c3c388a90ea10dfe09e837f16b90ece3cc827599da2aba09ec3b3006204f413a43b3827a00c409c91a715410df61a2846706fa436c32a83b2827b061422d813d14a9116e0c2845b066631e222dc185066616442f18459086a17f449982371ae60cac069817716560f3422d8c0c830b061409c91a7146906160c28139234e30b20c2c5910bc617f430a88310f3204e48d3839c827b177c2c88459086a17f430a8933046e35cc41d83330656034c1df81770fd627e49349339181902a64188799262a02cc984813d015212ec1978184897720c43cc8835109e1fdc34c84bb274e4da2325ce9b19d915b62c88a02879f20544ad861686ff469c09c427789de036462e4097868a173c0a78201012d04cea058193031a2044077846b0102021c1e740f181de15b2018c03126da1724077867308d61834225874d0cda192c3a240318272472c23581390cf20d140ca90e907da173c781827723d63d748f885d101e2053c0f58133108600c481d837e8cf319cc235813923d613244d6439d873a3072339c46b1f0a04e2264c71d00021c4451384c9129d195e0c48d7909ee278a327c0191399081e50f8207168d04e60a981391e8a00640a985938b262772324d20f061d191e7fa92ae8c8b178c2f089848c1f495441845cd866626822dcc4a91dcd16b61988ad683831b9456b41bd837a07022c9c5430e3a406400043cf879e488a103c43d0bc6081a22dc3eb24d110fe30685ad0b250bf60a982fc88330b1422387ac87130624970429187123d1400c8267028e04dc2a1871d0362183420c843f1a4216b44ea8e090002154472a8fa30bea0a4402d86d71ba510fe4c789890bc6161422f8d73031226d220cc98f08323d34417867f13b210fc6908988887f17e42a185e31996185c8518503122110266a281891e9a20bc89f93110b6e183c20444199a8a437c48543db868210621c4c2670a8604e6306874d02710bf600c89dc84cf051c09b8007158a31fc630848518d504e67ef813882b30c8c4fd400fa3ca33b2003c14704ce001c0ac81370bc2043c007843f0712008c85982fd09ee31c217ec45f0c1a317428282fc8713003c44291cb0712297c1ed8ced17010f6e2fe85e10f3220c432b861509e616446224389801e472c2f0810f0bfa33bc41887990711099e0038159028e04dc00783f704ce3e1404983db15960c8c536426794ee0c7456541a7863a297a0acc00702a6116c0a381a707ee056444292df18ce34dc62a4159a19e05648d480b9017e0ac40cd807b03d5069e22d8153026e051c8e5888525be099c2c88c79034e34dc4b7426788be099a2cec0810b3914ee55c86cb15950e661cc81f0899b13e43b0445b826e2aba205c4ff0f410f462c88b76873f038c5b743919962038c613408f8246047c027808e8587178c2ef89ea855716e4522420b810200720d6c61719de102a0d3c5030ec1037e8c38247057e19048204007834e31fc0a38007026e037c0d681a7064e30bc51785e31a6e30820d3c1ad026e051c00380df04160aac1618391034e16442cd8c79110a270a1c8c59f0b22261c4428a5285870b0c52580e3148a178449942c38bc624cc0718c7085570c9c0a3420b835a04dc0a3800701be082c51982ab0b3e16444df888518550aae2f1845f1962038c612420b828e06b409b800701be0aac2f1820b1a6e1ddc4428ab28417082c61342ab8556167c2c8845b13050aae515820b899a13b48ee41ad826e051c6a781371541037e06f82ab19a200641cf89da81bf082c8e58d2101be0c641938b6d133e2dd407185df1265037e69085fd13720b0c61281ad01bd0b0e69085fd1a7220bc9f2861909da307a105c20b15860c9c54d42ab99a2054a105d1cb02a5037e4538c2a800f26b401182c2800710dc2f184590bfa16444538003126608dc6b9883101c2037c1e68799000e08220a3c005170d000e2f184590bfa20bc4188f4d0f32) (ReplayFast.packedGroup 6 0x4f220d9c83b0fd6116498b894a82f30f0c1ae4095812a06ca078c5e109990256078809502f217f40698459043e3d343f187a30bc64b2c001826f262e2ce42708b3a84df11643cc800319da4c5c5ec84e717a105e6078839f0052000c0bc80b5155d05460c7815081e3025407880d30bfa116410f8f4d0fc6000c98b8a1c84a313e416642418bfa094204ac09503670e7460e8ea5184d025604a80291cd606cc2f1826f0bfa090413a88730c2e3ac42798b9b06322d7a13ac5e3187a31540718ba28483000c1f0814684231784087417987a627c497b87990fca20c4108840102f24c5a108ca891d622a2a04ac3b304220c5c13a8095048109d622c83910b3609d461e43918bc611642fe8615194e35cc418832b078205dc3cc8ced07210c5e0018b45062e166c5eb43178bc617f430a88310f320c5a108c3b304220de62f08a468423152c2fe821125d60de430b8eb10b650ece01483d301e235541d986170c2a2a9427084e715450ece41883b314ed090622c824087c30c645a242418bfa09020c3c69b07ba1cdc39c870f0ac218e435c86ea81c303840c391d887ab3d8c431820a87a7178c2f089e8873f00a453b40e388be038c2738c5c815313b42fe80a90c290e46587856317f10df62fe888e86f31164439436d8bf6223218bcced17b90b2e2fd8378815335e422e80a91961084622c85fd143503c601489f0806305cc0ff8f0a805300c4078802904220b2c65b8d07019a1e3443a4211805203c401889770b4a145468389590006252c1ec82110ae22722108cc571a0e084448f8959129e115468f8ca6859b1c0c30b418b80062d12018c031233200a2099ceb712d900c61658465031604cc2fc80f100610b2e078890484170f1c388865c8267150c0788385099103c601483af026603c41658c09041630c2165c02910260ebc07888fd0266000c49b82cb23e2204440d8195059a039c3b4815102be0074040865103da0efc2bd82368597000c5fb8bc5169a288c3f9827587b233aa078c13300521834078827504162d4c5c7831d1819082e8f8881b032a0fc407381510416194213ac60d005204cc13a80f117e22d745cc8587062e2c1213ac2750bf204cc01482cb23e2204440d819501ce05440af801d010219440f683bf0af6329c6658457113a389a165c5e317f22d4c76e931084eb04cc0148813144e0db440881b388de09d2099c2e500520ebc306813316f603c463f831d047d04ce172802900060b2c32f87e9102a0ebc16681b318c103c609980f086db00a4409839114690b961c28543108d0b2e09b93c317c909061ec8ca6847f2e646838bb4840f17e409b8a1717562e645c78bbb0bc6111427685850e220f1c7c3861115c620cc34d92dc8053081c11f802917620c6c5bb4207847e081c4ba406589f20f4a014c2070052019211fc20700ca0b94032820703ba46ec09a8029026e15f42fc85df12b60d9c3084029800611ac0fe91bb0bea08fc2288ce3059600a421742078482081c2684241840e01940ab813701ea46ec8ff8f93026a053405c886d048242342ef8c31183a309c42a8367a0f24e5a103c46f00ca000c306856482af4db4a0580ef0b92174c0c9818d056219dc0ab801c839749643cc88310b2233dc3f7413d8dfe04f2032c207039601945bb91e318d101960e5806512e9081e52a81cb80ca072c1b38003040e1e64418867f06da177c1cf89ad0f1a4ae41be439f9a0e2e244ac437d8006081c3cc88310cfe2364604436d979e341c5f24367839601942ef8003040e1e64418836716420cc45b7436798ae257c9f24207a4b2252c6698b448397072c51a8d0711fe01942648a588397072c1b68457142d072e00181cb143a28d42ef9373059a0f8430a88330eba11148da8a5f0dfe22ac4fd41cb940e0194198891e80cb072c0328bb116ee0c7463c41cb80ca000c9b9813301de0b3452a85e317c6048408e84dd014a185c40488cc80cb177c0328137040e496421d87990fca20c40e583671a0e0b3445341cb8cfe04dc2ef81cb0ed20df42388f5d032a0f542fb86150af6163c1cf41cba3ee04dc32f81ca873f092c583437d8cbe2e2c18c8b4c840f0e441038a59146a47ac229806506db04dc219836d0bbe09461ec8cae840f0194001867f10621e645038251195901962ef9373026603bc1668065040e0e7c22d812124b213748ef420780ca4dcc166881101de04cc2ef836706fa081c2b492590f321f94418865f1d1e2ff22b4c003167e192c5ef437d98c2081e2ef867f10621e6497c811c80cb177c1be9373059a20440778133000628741038a2f144629040328a488a97000c50e44d1985a2ddc2228f8718f212ee1978b1e88b7341c0018be4873f0e7c2be8d07059a13447f6439f8afa341c16681370266502c077881102ee048426e8611105e206466180030b610d9e0018c1d16ba2f3c89b8367184e1e642708831181e18421c8ca07088a3e1c1bfc54b14bd0df61b68d070266502c077881102ee048426e8a590afa1844417881919860aae3888a2684eb281c51a82518632285a103c36d25be15f4090811d09ba029430888310ffa291c52684a11475062e1f8934e827b0f1c948412586860f1c33440dd8bc20942059c377055501260be93131f56033a020c019131d000e1a98003026e012409c80410fb2099c2a185728093))) (q (q (ReplayFast.packedGroup 6 0x1fc0a38485149901fe0298a47143a00a42f084f72596034c44984590c1a1d347ef814b0052296403f8237867227ea029c02900a627c210cc3ed012d05b60b69390802f004400b42138bc20b2a0abc1570605082e06084188337006432240078a86001a0bdc1ff049904c61a98290821f04c41a8400586a6001200cc1b9003102560ff8b0880cb07fc36a4017802e19da029c20f026d00a60148b6300a60194014860d10fe14145bd859b0b4a3982029c09500ca32dc0148053140e178c2228b6f16d6043c2048b53235a2cd2058c493113d014e1cf802980a600a40cd817b0bfa258c5b091e08053066c0bd85e30bfa014c2cd8615105e3d3404a80b1088a098c04a8029236a32a2058c0650be20254222817b0bfa066c131805300061fe44a586a702f6066c21e80b10425066e04a805300ca32dc52f8cb7066a247a058c23d0d3a38ba029c053012a0fec0328cb70006111494490091a16066a029c09502f6019400184450be21a9c3fc820b087a014c0588b0b0427178c2fe859b017e1854419875d05ae38bc1aa8358816308f41978e2f0d3a3132029c20b0d4e11145eb8aef087a178c2fe81f70b361a7430a8d051c5e39bc41888150b4a1e64058931507e2118416a9009053220b40a3805308be0f6a105ccb706fd069e2cd84fd0bf2462c105417b805205ec565419b810e0afc15b86871f5e0164239417b82f600a418e8a8482f702542228029236a1354565406580ca05ec5bb418b89f2477a0bdc17b1f2602948dd813500ca2dac1be8b6282f701940c581cb00ca281a0b1c41f228102a628191de80cb066c03280950886058c18d80a9175e46d41968b1c815302540b1806503360c6c2218bb1236a12ea032c163015200a40bd819b0bfa295403291e0833702a40b1897482f724944f591e31561058e014817b033602540b18003237604d42ef8591154e17f445388310f8a069c37f91ab261a110c58591b5173d069e19a8bd482f7066c04a81630006069c2ef858f081646ec09a8f930426163c2ef840b088605ec8da8335177505ee2c785fd014a05ea109c32d0886051c8da833515d9069e0cd8029066a2b2a0d1c53b1509066e054896302c602a48dd81351f2602941be896c82c716440548163000600a40cd81cb1475058e0d184ff0bbe058c19a8a5e834702a401480030bbe4bc430a88310f32343a0cdca1917aa251c54385fd034505e61cc81f28153086405440bf8bfa183c30a40a9834e17f404a80030152084c8dd8f93026a029405f817902f722fc0bd8c41033631e41be8c4c8337184441887fd0d7611fa0bdcc5b187a08dc58741799f2646ec33a807b07f60adc15f8273056902fe5f18bdd06fa2f5a054c0a9017e297c0e58c78817f069c04a80bf001e0cbc22289fb236a0c7450b40bf8152066c0548095088a02fc0bd8a26817f295437f817913f646d405f417982f2464499140a9834e02540018be917c6111450e80a921662f22054c5df118204045eb80a917c1069e04a84450052000c16191bb1f262a3c09a80a5155e0e4455f8659034d0b0e0148095088a000c54782c3251227c45608a6d154e052411b42c3800600a41618a8f15822a4c1e3834313e22b2c2e087c9102a0db455c41a78bc21aec27b832f063a184441887fd101e132c2e18525034d003e2fe85e1001d069e53e91b514cd066e0e58c5a82f70fc480480bf834e285a058cbe508122f2204ac17b16ba02548cc817b181e066c0018029012a05ec05f92f323aa18544188313185a13e40588bcf0dfe4252189c80f128a25544a886ff09e650244749094833705ec60e40bf82f602540cd831302b6416c05f8bb30a510c4e0cd817b181d066e04a9199065605ec97980950052000c10991bb1f2604d40528675033617f430a88310f8a30b41be8bcb08721bfc8d58af906262fac5df8f70865702540bd802900062a5c5e68c170bfa10e437f88a71062084c8dd8f930f8a04d433a91ab15f60c4c7b98bec846f1bfc1ee869d0d4646aa0d0c6ff078e06820cdca9906fa2a520bcc439047a05e20bdc095046e11642fe819b233205ec2f0832b08660f44447432b833608dc04a919902f646ec7c980a5026a0caa0bdc00302f62ce45b385df04810cae0018b3d06fa2cda11bc39f03370e742fe835d0bc2066c001823718f60f3c3f442378662252a0d9c19d1ec1066e04a835d0bc206cc21a8003042646648dd91ff1f2604d405280b90cea066c1ce823706560ecc27984e1187d0ece22c85fd15550cae2f08240846f11642fe85e1086a0ecc5e9859b126608dc069832b06320efc1e68aeb028e49a45e143b388b217f42f0843506fa164411b832b177e0c4c573439d812a46ec7c980a5026a46641ae802915820e46553837d8bc213cc2c7837d106218442de85bb0ffd0df63fe880f2821090622c824086bb02548cc837d000610d45ee8acf117e0d721bec029155d0c5e2fc831686bb11641be42cd8cea46ea0d9c33100060b344d6835d036625b42f0931086bb00a449342cd812a466416643178b0a223a166c095005210d400182cd06ba250404a8029261e46ec7c9867500f64b6418b435d800622fc0148095059a4c3c8dd8f930cea01ec21a8585062f11643068d73046e05dc1df85ab03e10b3698788cf15761854418880f237604d45628275951e4e5c560426f8b0a) (ReplayFast.packedGroup 6 0x250c2f18bab164220c43cc8e111745051e06e814702da26a20a3c0dd000a04dc5d885df0cfe144c2be815481bb006406e413b87de27ea078c00f0276256206ec0f1000a04dc00780dd02ae00a42a98193000a04dc078814702af037400781531312273448a836504a1051e0078005026e00a42a985f902ae04ec00280292756003c4ad80dd026e18340a386d70a160fc47338e4907ba2cac3658b1682af00a44ac93ab12620c8c4be4147800a003c014855302a604dc38e9311000220c41558799087632e41bd413b801e28d49718c1d0bc6062c46640f181e205b4007815303ba17e44e689150bc213e430b882f100a274c47781ca81e3003c0a981dd237604d4007895b0bf2001409b860d0dae142c733815718f21b2c6344005801e03c45658147000a04ec17e414782a64c3c00c814701e2263c0ac80290a1e061e19d8a6c82b300645478aaf131e33bc19e883115421e6465b8e1113e100160a9930f028e03c446781ad105e20c44028799101e05640028aaf11de2ae20acca8f119e2abc70889f11ece09d20a3c0f1124d012e4a7896d25de062402540f1834e03c40a98147003217f45d18bbb13522ed4677883110761e643f58e11142e17d40a38159173232dc8478187176103c6078832918cd069e4a1826b02f61f5c98e8cb712cd066e65b85f5211e25d40c3c13502ad05ee4ac8943064e25f20bad31104de4c720b6cfad0051055e2ef8367114d054e0a98023005104ee2a98028826304e448440ef8d0e0ee2075c2ab14b1038e02881ae81c310ec81f40ab8e222fc2032c49d092a016c11240419fa61274016c05b0239003e0038153003227740168019000e003c32785e10cae26d2007c041005a006400389e3001e001c00c89cd005a17f44f18cef10661d7441a884f10621e6441788050b0a13dc2f08139135e21dc0329161112605ec4c489d3077a4404466841301c2007c09d80ab13361d6c0c3406580ca001c3274065805a006400389a90422274a007c9a3001e0cbc26f400f803227342c28989001e268a020c007003227040038019005a054c4ee8139135e10cc4e685e108b20c5a016c0070032263c02081fd08ca038c077940b01d60194016817481c7038c00380410032054c167859281c7001c00c816d040a010600380410262038c00381530032055c2c940e3800e00644e0800700322734003801902a627742f08007003205b421980070032038c4d44131800e00644c78131000e00644e0800702a600640d3819b0b9a276a0cdc007034e081c00c89cd000e066c00c931110621e641ba4207803226041998986834f001c0a9801913ba03bc003813902a600643068893034d064e21980e28263001c00c819313510196003815300ca4db4a0581570b92125c457908f0006407a032c00708ca04c422191bb22c24a744eb80650d6226c2016c02d0409055641891bb101e5002075c60d005a055428280ea82eb001c0a9801902ea000c4d7402d800e0064a0580ef03fa118c0a9860d088a05d4103802d2512266c19789a2840f001c0e54205800e0064232813102a611149a783bf05ce072c4ee80190f16054c1b2860d139a274c2c28213102a20bc3e988050646508444d80d3251242344da901902ee0d0c12741cb8032278a0d3c74d07fe1a7c80c8eda832700641b189c082eb0b14449817481d703ac8468051024105b609881371315043e162846711264a5c07480ed02be4f5a071c457062d02fe11f8a8480eb065c0f6405387fa07ca003c0530bc600a40038075058a083c0b68441264245148d3846327761a9c6268aa717e62f5c43f87f10bfa10240e58617252e31246238831021e16943cc839a80eb001c02985e3005202fc2209321173e313403a8aa71a6e310a03acbf3173e341c7c386d70eb21c74624827916161c4403a40bf800e304c5cf8327189902ce36b83ba800f00a4163805302da00a499080b3017e166c2f180e309fa1a6430c882f10623d343cc80070bfa117c62e821d01a605dc0c9811d014a0814466813503d60fdc1fd85c68327021c7d286a705f238fa003ca9303262a3c1338007108d064e2cd84fd0c3220cc3ae88310f321a642f188d9078e069c8808ac10e7217cc562418d8be21e142a040e380a6178c56580e318e102fe2cd85e31776051c5428b8f09fa1a6421d81cb1af202fc5d8841102ee04d42d281ef1cde0fec35340b3805205b4990844108de18346838f8701661b5c13c86a701d612740c6819309fa1a642828f0905f63aba0c9cc71181a31fc59584930d3a097c755418d80a6080c103823e82db18343a6887f059105667359316816711042328475211a064c0c681df0b8901fe1f682f480a700a48b08a5f02da01fc014805322c202cc36b93210c1a285c5138a4d078e1b2c0ac83fb0a0a3b120b6c07f028e00a40299161143a3e14211816d02b101fe029807f049a00a422091b5042e4584990860d0166098c1628463088246d48b291a7264217c415386b70e7a109c94b8dc1021e03a40768dc502be4a1c30542638bfa295451389fb0dfe16448cf88612645093601491a722c2287203fc02922c2297c014805300fe45844f8802900a645849d58159142d01fe8b09321092e27c2029c02922c228d452f805300fe0de41bb83b280ff01fc0a5c327142d01fe014820f13e1014e52f8053148e)) (q (ReplayFast.packedGroup 6 0x99e001863684c7000c378425180062cc2127c0031501093600189788497000c4b44241800631f211fc003158d08de0018b40844b000c4f0422180062d3a10fc00316f908760018b72842b000c4cc421380062b52108c00314d1083e0018af28413000c6364207800625c2102c00318c507d60018a5a83cf000c55a41cb800632020ccc00318c905468e3815b02a216a405c81990b3a07b20d6c28b1f1d0636383818c835337e470781bb1ae1069e70486471b9506860a68357056102c627480b083370c8c18f895683270ab4353418b883643120c4c5ff0a2615fc2498554821f36ec16d82dd1b6d00fe0018043007e06248998bb5064e31fa01fc003008600560c49153002a1c7401f833322a6043c8a983570b5212740ba403f8312454c38e913306ae2fa424e803e831306241998014831300545658be914be11641ec8ceb18cd057638e914282974d7c9ea8000824b000c52e40158006010c0ae801517ca2fa450e8125151e14445e4814b064e2e1a0a5c57906722bba092cbe917ca0d5c8a9820f093a1c7401fcbc9170e1b5c5eb8be10e221b2c8a34015800610cc227804307b204940a585a9002a00fc52c8ac518fe31ac6308603090a31ec0388b85176a1f940528177058a1e647bf82eb1b6208843da4015824a06240c589f1064e285c00a8a2707aa28ea0c5c003008616a41ec843303ea062c00a871d03261804288885d170a00046008bf90fca153c2a485e9097e258200ac003008616a40a880148327000c02185a90e3a2a4c3888ab904da450c553418b87b210cc1938a850c022e14208817704960ce457141898006010c2d483d9086631c4565917d181a05440c480151775062622c8c82829704941ec814b031231cc52c8ac50292179c42e8f79220106261938189031627c452a81a1144e15e411b418b87b2062c22c86010a22217427d87e31e9a087c06988931809062e0fa8ac115722abc43c85e70cd212fc4068417098d062650b84fb1761052e63f8c7909f6297a092c00300860d5c8a9820f0e3a127409285a902ea052c1938b8f173e05b45d5417598fe31346068c7102db1c448a14125821e04940a5c327176904960a58327171e04945d8410f98fe303463c812514bd005644983bd01da020400a810e82bb2d14001804302ba0d5c8a9816d0b522dec5038b53024a2dda0b6c49d16de2dec38e8b630702450a0aeca77000610cc021815d0b522dec5c08a070c020f642368b8516a605dc125833915b105765bd8b7709f6281a0acc15905461ca4769872b1e5d056637c88250e523c6c3988ed482af000c62541558a6600620a9c0030429051e8cc87b28287181c291413d8e3a000209cc8e1124d04de0018b288263000c564410580062dfa078c0031982006206ec00317cd0226001808881af000c60540a9865230da025c003198100ae00180d901ae2e9a014c00316b1008e0018bb88033000c4bd400f800631ba003c00318690016001927112f5000e054801908aa012c21b85e3001e04e409b85f90006001c0118005058a469c3068a3126224b6c4188ca70f320f2410493fd01b90066054804b001e000c09c8005058a001c00c8029026e00ac4a78c0d02ea232c5fc40a9801e000c09c8005234e001c1628023003200a404681368097003c09c8005000e469c015891f035228d2014c4471a91006600c85e3001e04e409b85f9000e00148d38029155e249c55084f9068d00a60078139000e000c28380190bc6003c0018139000a469c0038137058a111c1a9804b060a04140a34019801e04e409b8003005600144f8807f0812289a007c00f005200640ae4029803202a409b80290046110485985be8153006409e80a90b3e26ba054c1370bf203c42f1801912962fa40548130827b00640ae80f1003204dc66588310f3204c64a58bcf223e2f72078c02b143a006600c80f10b0a04da078c00f026203c400c8029026e008c66588310f321c7409e8e1106f6000209ec4d7000103c60788019803200ac0ab40f1800a04c401493ad026e332c4188799105e20142fc802b01e204f47088b68827b00ac09b85f901e200a4002896d12fa25cc2098339126104c601584290056247c0148137028620bc41d813d1e9a1fac513865f1a8a28d44f893ab0262297a0a1c02b146e186209ec13d0056247c01581a8827b0014014802b275a28d2098c33b13f500ae00c802a81bb050c498402b826200ac4f1833d01b904c62fa802b139a178406e810102a60d9427c861710621ff40ee860d13823e6c8dd89d30a1602944f19195087e1adc2c288bb0a723982015c131000a00a40158aaf02620014014802b026e17842fc80dd09f2185c419875d126a00a401591a7196e4ebc5478ac1027a2a4a098c0dd0262178445f8cb716e104c6098933b19e9051e60e8bf109f20ba2098c13103ee04dc13b84ef01b22c8420a845d25a620bc0a384bf183a4ebc5fc4147900a17e43ef854d114504c60808131196e309a098c5f5026e00a4002860d12b6142c6138c690afa3e2484781e71cc1037600780dd026211440fd8005005204dc162802b009700144a58927097a012a06ec00f01ba315c48a819b026d037606e816d12290376002891512ea256401485df086600ac1208926800b0064002813701ba26a209bc029000e154a002c147001e037450b8005026e) (ReplayFast.packedGroup 6 0xafc82082b6843f096c15c42198c7e1c6210ac233008504ce2f68042818f0b4406381328423122c107c03d1ea106b65f4813f035908362438fc927c10826194833d1725074e71e81d31bd5081e83f862c81fb1d143a380fd0e1504462f4811083ff07e42538d9683f302ec0fb84b1094a36120fbc4b5096616e205dc0bb1d9a12dc2568ede80cb115c0328bba831f063c61b41f58b96432a0e3c5450a8e387a0dfc0d5164905c60b881bf0376072470441bf9ace06fc6ac41a18cd619ea0c7c3f5173106164368fd882cf10b42064161987246e203cc18f00f1057603d8081023604645d2859c802b28cc00a8a56814f163405340158202071c1168167002a05740fa8813047d05760b3919902ce16a400a854313de292c8a98357181a12740ae8a38802b059c2a18217008646642d480150fb20584923876d10d205f40f641678342297c63c8167030a278c0a0864c830b059c27d8be90b02144c4418185089610dc22c8c0d07da06ac18c8b81048e2cac1f18c8318e106160b384fb17d2220c300844b086e30345dd83ed068a088c0c28219078a2cac0bb83e31709059e63c8c4d1596072c0b39153226606842a1801503ee05dc0fc849318e107e62c08513181a2eec1e687110ab2208440c87d510b20c641cb862f0e6e2e0412e8b2b0d2e438a0fbd1530a861c74303913306ae089c24e8c71092630345dd83cd0e223af41fc91b11656097c756416783962b2c63c810113c6059c0c4817703020e5447c41a183ee072c0808203038e2b2c7c991bb034208b20aec71102b907de0808203038e07dc300804303f246ec5f4813518ce31e41ec84330a261bfc2f28c711ede12fc40688170fbe1f2c20b835e83f346f411641c782ce297c8dd81350c9a2b2a0d6cbe9028a294a0b3c97d039644cc52f8bbb22e20c645c040a7814e16d40b341a58c0a169c429418d8bda4e5207acefb0dca3bd200ec043003a0c9c04a40c98d96300200ed415003a454ca0a809522660fd436b80c901ea16a438e816d1faa3caa0b6c0ab186100762d3801c81eb50548a98357093a02fc613871d186202ac8a140bf82ae505405f809481a717b4315401da3ee44cc1ab91ef032e0d2416080e71b9e146c00e859d00ea07c401d83fd0a4e439c0d685748193505404a8699017f0c9c60940b58e222fca058c03902450256a0a8065a2662eac058822d22662e8c25f809522662ed45cf84930b1613a434c80b508a6019498d8e550c4e397a05ac0bf07ca02548998bb5173e124c27485ff016a285c21b841108e211a43f1884510a102d689980f4812b02fc0588095045a44cc05a85a3176102d689991f71bca02d45d88ba30a2a08e450b83330c262cd45c38447031902d68148bb0812b02c489989a9012a02fc899816d034a47dc6f280d31bca02d4504409582da069428f80b1041a17bc303929d01923e4c1a78094834b44cc5da4189886e4fd20b6c513017e02c41168583016208b48998867142e03d68b8855681a70f2c4458a16817f44cc5cc40b181a644cc10b8bab02da150c8f580f5017e114c50b8ba301622e7a0b6d13301a60d5c5cf8bab176a147c8a98493093a2ed45c7871d0d321c447ea8ef681a744cc0698bb106ae454c89985a9075e127438e8b8f175605b45da40d3a2662e7a058d13309ea17a410180b101a63f64428817708d202d411691ef007e06243fd880d22fe1adc5da85ed260e144c2bf8840831320640c48bb4816b100c44540b189ea17a4058822d053e165c3cb879d10ce201440085bb22fe1b74a1040b1a2a644cc05a8b8f0fea216c1e685950d3202c44e78bb502f22e1a05ac7fd0f8a147c8a99133171e2eac2508567016a2e1c1798b3482f3169c1a44097812e461208ac11502f1009e1f58026825b483c170904681ef264c6ac81c71bd1031e75b80ad148d016621386b700b2031c45b8d1b003103ce0bf81811521031e413805980b203cc0ff842103fa0ef4076842b00424a2401a8ecb018e08b202cc1ff00b20ef40768906818f335464481bb19b90166210846308ea141c21386b703f603dc7ca800900b2013c06382531a3222dc659892881ef08040fe83e901ee07f40ff80f31d96109c35b8059009e322468d812d051a33c2096c1fd042a084453d820e81cb346407280091a6103ce07983fb07e21a9c3f8812d221e2d0c595412d885a118c18681ff04020164483801c81e7118c210847481cb346492f8b2d192e0a3c64740c586520c6c10f400391c6000a04dc1530031000e096809b211a119411485c91f36039401a8209088640040018235058a03ca001c33f08ca08a42858443211a17248008f9b0dae000c93980c5049a092c10384e31ccd026e0a38465088607ec0d284c5183217247cd908f006a090c04d842f03f211d2104c33f008504b619f826681e7119422181fb01e608a4096842e81e7119422185c913ae423a062c2050202142c06283bf1f120822062c465127e0814080850b017a03141d080f31c92034c846853323d24d92079c2050202142c6e480f304131b5c0018e66840b314410484e5040909be003824507b20372122c0890031070e6ea8de10dc61ba479340b7883a489a012c4ad004a0a1c646865b016e32443b387651f861b641228d25038640da136c437213d000e001926a84d7000c1a640438006010a116c0030459)))) (q (q (q (ReplayFast.packedGroup 6 0x9f6121897c83cb1d2c8ab40a38d4e019c0f481e5014607d415340a38a1200cc1db876d0572051c03381e903ca01ec08d93db09163f1417788df054618ec33585d70a32167414f80a304fa4b1c7f4803f15a10ae603381e505610ad67f48acc856300cc09242ada2be172c61c912326f10aae05780d909ca044c3bd877d1e9a1e640ebc1d71ed90a9e0198489054717ac9ad41759fa605d20b0c60503ea4d5c0b0429f877a15da0cdc1b5048629aa088c29f022224b40cd893c822304441948ada853f2c0c088897c80cf019c1f88043003202260038337026d019e0fc8067026e029c196810480cf02241fe404d80ce0132036c06d00990a76274804c85331404026429589660132148c58b00990a3e2c4804c851b12bc0264287895a013213cc4ab009909de254804c84eb129c0264273894a0132138c4b7009909b625a804c849b12c402641b58d3a01320bac1b502e9031e75b80c6839f09340e741618b4e0582123c23f1e41039614180e4812f0fb404b419b8642066a108c23f052908363308ff0840f5054021418d831a090204ac0950085079e11f930683a70ce419983271599071e3c691b3135906d60e38e1b0aa23c6a0a5c14b26f5065611685a91fa905d670b8ee70a923bda0b4ca151465059e302820680d701ac026413389d60132097cfc525d24674384848b00663d7a030c69300c20a72063c0c716d5044619b833b06422e5a012c043004a113c01981a080c7014490a885f035d0096099844f004a018c3c280f783e606d411640638222009402180630266113c313861d0e8e1d1435b86bf084e092c2ee852d0dde400c28e812b03d603dc116411180861814099844f048e14540b340258266113c012820c818304ac0978154804b113c46e8133089e09b43a4804300c61d1431086b7084e1afc12585dd0a2e23ec36082110c4e079c8b88425058a429c171811d008221a43c28169018223e40bb8025045a00740ca8174804b1b5c1df804d020206e420283ff04e200947dc858b05e20254088402583a63a247398d6b1cb6343468480251c6509b602180630266113c13686070c421d1c46e82c5214e0b8c08e80c1034109b61368133089e059a136c5d10bae17642978d2e82ab07b40aa424ba7be130c050811c83cf010c2279151084a23720d6d3530099018e16386d703ce018c35381ac83cf010c0f3844f01060682123c44f02660832121c6990099073e76886e31d8506b6123824280c7079c031936100c6079c099844f0e921b047f8406380c6079c021844f01020682031c04303ce45c4099844f045a319c136874b00c61d2436081ad0c3e3ff40b3c16711b906b6099844f008645c40f3822d18ce09b43a580630e9207d488c4063808640a400a85e900c604cc37c870717d206b4893843b0ed6404c880879b0f261f1c0e7835f0496103c309426d8086079c099844f0e8a1dac3184263a3e6127a12fc1a302fe3ee212ec3f30d4d094e88a80428183030412941e783ce048a129cfc70089079e0f3844f02660c1c3a441e78cd6048c060848a82d305a40f3424f89ea0132126c6e90dc23b12088cc67002a04445f4424b953e05fc61742478dd236a20d6cbe9035a04fc814801484870dac73141a190d2068424542418086091211fc1330bda0912118c2b30d4d08ae249804c84270cd419d8212844b163475c422389ae25da0ffc16d06620e020dec1bd1b720b6c6de41bd85b20b7475041ab915e3f92037c06f009902ee05d804c830344cc02141578ab616ec2ac40b38b4201360268c1302ae08cc0ab874b016501c605786fc809b31340268327173d01366268333037a06040ab896316c62a9c8b882c508b228ec6268c3d009a2f5c1118bf3079a01c40528f7706722c2a026c15722e2116461e844f0bda28ec02683d918f6184c03887e5138a02943cc8f7f24b236c48af873d114a311a0c0c157226606f44b140bf875e204c01f40b5817e3cc405a8f38817f02fc390872d1e4902fe79987231e3902d63938f22809b31240c089c5009a28ec05a8c1304da2a9c62680bf067a258a05ac04d147631240c089c50b1a055c05a8bd7027e10ec1ef81ab154e05fc1c98eb9081e1e443e29425264906aea0a8156816b3d1405a4181830202d423c81568303013451d8157182610dc05a9153154e11640c08963188640fc61e4181982631240268a3b016a10dc01f83ed08961f6462385810a2606ac626818100fe091c585831f173d06061998b62809b02d40c08c13275e055c2f7908f026a000c5538443070a31244e281ff0972258c62489c50b1a2a9c0bf8135161602441f3806904620e4c6ac878f08be3b1c02f805d1e9a358c6af9275009907fe944821516162e7c1f382fe837b0cf4626418182ae31242288521154e06040a389c483033d9c326415582e208b207bc993037a03da092c48b2686122206bc12102a902d609e80b51891029e0a38043264200a606b8019009608ac00c8465024a08fc0ff82250052182490180a70b42055a053c111033100a61e3824100520604053423f9a0e099a115c1250262006404480dd0876098c007903f0331013e2f788391e7a4894027822a83cf1c1c96340db8b4e07b2015c02b049e036c0f341ff811203720fcc043003107de1ad901882eb1c740ba40bb817607e40fb81ff1b0508e60798c7e846b) (ReplayFast.packedGroup 6 0x18cc3ba8ff28063118c3a582f7000600143608f8b0d5500ae3a580030dae072c135802b1b99006604f80c3003209140ce86050b4e18940218183091e0e1c8b19379005e091c2eb81470061010e06180190c4a169c122819d03e206cc0f683ed0d4e051c02192bf01ca127c38b844881cb169c0f6860526f2175c48d80308087169c0ce81f101de0fb40a3804303da06cc3028245008e277c1078717093e0044a0b80d7116e039449840ef8b4e09140ce80ef054a011c13789de81df169c0ce80ef0ea607b2077c0c3003218942d38605048a06740c1824702320204247838726f2175c28d8031002f005c2ce40db804a424a061c19d013e169c89782ad0ea6036a025c6a707e61984025409f8a0a0062021c3a92219006600c917b01e24ae400cc0190b4e027c47f8042813f0fc407840438086030a025c2c301de1a8200cc19d013e15d400c82c3017500660ce81610096021c00c8183013e06742ba824503960b0c14c82de8097067404f8575047e0b1c0c1804b00f608548559056858f1d3411fc19d02c1027e0ce809f091e060e1f98066813f0674819809f030630e43c281ec81af1d4c24587db0a79027e38b849f013e0e0c06b409f833a027c8dc902903da08fc95f42c38cc23e3a122c2c3048a169c30285ed0a1218aa161c2450b4e18140ce8d2f008e458c0a8826f8e2e1a3c891849f023a009498940c384de030a123c19d0b4e0fb4247823f237215d438a855f048e021c2844247868a079c47d8246858325f414e8972857327445b280ad14790a7e38e822300010a5e05992b28513115c1eb8c8284cf0464324425180de357414b8d6884930b1458c830a848b010c025c04b003103c602180f0848314dc29a92d4847b0254595423b916202ea054c299015107860f0884d21c108de432867b08363df2112c46308ea21947be4221a13614340218627213508761fc803e842718ec3ed8011093d08266bf8ec904ee09b475f90451dad081610c8f8e83ff21a40c941eb9f6e422c24a87b6836b06d45ab8ad1051e0a220dac1eb03fe0a240da823d1d3e0a1c6ba41ff96061aec57d41eb97d21aec5e641df9f92066639e91188327064c0cc8279051a36620cccd8704e23ba20c9cd9f1e2a0a1c7794169983a093c61b414d829a20e20abd3db02be0a9a098c9f515fe2bec57e8ad109b62b92089c71d000238940df4111858631fa086c28d1ac9041e87681250945041621b824881fb359c13c8d6281bb3c741368f04818b43ec9ed8122814b1e4c112402384560a440ab400f80d60752002c0051c02008c120814711761be422881fb00320b142318c5f1f3208b41768341014a0814925823b0d8a04c4007819901ba494c06c83df24fe0314403880b0f8a1ea41b081bb0435037e7d980588187072c00c850d18a2392202cc463058a110431993bd249601649558f7f05d60dbc06140d588364162062d2530226003c0cc92850ef5025e04b80c51bbe09cc6ed40c5849a09e46eb40979bba376413a8de28113012c04483fb2229022602581a50096031404b80d50111031602581a50e39029e7a892ff0905025e119804b8096029c0e583350209001e0038097014e040412280df0b4a072c06283350426118c11b821d07f6441c50388d9044203f40ce905681fb072c06282690425037e04b826711fe001a04bc007222a169c00383fb07e2022445c823301a90226080878d012645441fd84630ab9001e00381ff012e0fe404480fd01be0c4204bc1ff000e012c2d481470202169c4d68097058e03f61f98269240e064c34186810d79025e07e833d012d03f65f4816909f62c6c6154097865208245c184fb04a1022602585a7058d001e0ff8101011203f42d38111000e35b40838d61012e24ac392872f000235a432087ba812f0a7c2258096820f169c0ef4007822203f42d381df0222040407e85a7028e02240ff8007020e189c6a98533245a0e94223829f012e03ea083c107021a001c0808dd11b6a41b404c81eb029e03ec9ce829e83bf0fb414f411181fa051c2d385a9011207fc2bd811103be01b46b641df95de044408089ad05720cf40ef8d3d13f10ae657e8d3d13e9044608882b90dfe077a15ccae5067a2fa2088c33b03be1bfc5f440fd826e0cec0e5408981120b042d385a9057217b42278111058a437414f86630e7a119c07e42b98222169c03f829e83ff012c2d493da815304cc6384007800e07fc67980a884a328cc1948a0a815302a45cc411182022b8408841ff800e07fc7678bbb066a2cd20ffc007275607fc571833b177507fe190832916550356208800106420352062c1cb018a0cd4128400783fe072c19e8007014e084c22291b483ff11ac8f582b903fe4eac8a982c7820226b438e800102da0cf4161c711181907fe235915108d647ac8a981fe85830b0419b833b065a2d6a160c2c1066a0cf456842c18b5a2c0a15cc46b23d6454c14f846b22a10a7e08089ad0e3a00040b6833701a907fe38e81ff000107a619a833b15b1077e0ef833d066e2c720efcc2b06762bf207cc63b20cd015e07d80f900ae4cda0cdc0870d4d05d67e993e70241028e7998f130dbe3cda033c0a300ce06940f48067014622e40ef933707e205d412181b503362c8a0bac06701461a9c0ef81e902ea31fc592832304662ed20cdc28f0336090c0da838915e9)) (q (ReplayFast.packedGroup 6 0x4740c580750101017e0cb801f1fae017c00b807b2066127c31d80db00ba096412a8037023a062c040c249008901ee13181b320660aec13583fd02b1011e00f80c30ea601f4411828b008d017600b801f206601267e282ba807f06f4062401f802e02ec7e2803f057e0aec1f9804900f6005c7e2803f05760afc1f983fb00920fe4061805d003e060400e8faf186e18ec05f8486803f3f1415d805d050601cc092800b0072047464282f7003d01ce0be81b709120304151401f83263f140808125003e00e408e910f00a601cc7148e2d050e3572029c1930db61b9436e8ef5050e3682024c0170d6e21a406d8fc9222e02c4213800d0012246c7d78181014e06dc0d9852e807f005c0298025007e0ad410a88ff047606940249117018500fe00b80251f8a00fc0ff81930016246c01c803d01b63f2433386f7023a07cc87e86c30d6202041fe81ed07460c3464d4081a1fa0fb44428112807f005c012805301761adc03d80c303e600fc9238d2f03cd00fe7e283fd00320e9c01f81b480f703943a9853f0f0a00f429882c7084203bc06b85dd0142027408e4049a0ca012408e4053802e472c3d9815b196e0544029401781be174400b87b302b60a9a03cc2cd1f25005e00b807b01be06cc04381311f0601e424e814c80f302d400b808700ce01e408a807b01be06cc24e8f83012e04c43628081025a1b1458280f5112e134c612412d82c64022040c1310d8a021c0338079022a0c3c097808104b2430c31d8fa708ce04b2097c08700ce04ba05ac08700ce037c0d980b48263066c00b807b01be06cc24e81310102047e7c5848a80f3005c08f807901d201ec06f81b3093a021c36b819b026205367dc828f029a3bfc77384cf0dc631c20a6c243223504c6098814d1e0209e4770414d849a09d477541319e2e3bd41398f0881eb073c44b829310d501e606f85d1010201ec03c815f054501e603d808700ce020403c90ff029e0094225825680f3005c06f81b3010e019c01f807902d2009486186a7112e04c203cc08700ce094a00bc0df0ba6172403c811b0102021c1db814d002d01e603c808700ce037c0778093036630dc05ac12f007d01e604386a7010e019c06f80ef0126046c04083b700f606cc0a985d50ba6174407a80db1f6602d40ab932d03a60e3c92e8ca505c6057443d80792465074e416802503a5055e06d826708ce1ab47d386c2816b199410c80b481eb021c03380df01de024c08d8081076e01ec0d9849d0ba617449ed848b025e055c8e38f8b007e15dc36d818f1cfa09e407a41d383a62b4418e8ada820f0af428a81d9054500160838004829b053400242c9a6d60012163d09b0009055e0ab8004858320f40024237846e0012158c2b100090af64ef800482f305e400242a385460012153c2a70009029e053800480c301840024195832a0012031c0630009059e0b38004824b0494002404f809e001215ad415000906960d28004830b061400241f583ea0012069c0d3000901960328004855b2314002415182a200120a1c14300090a9626c80048207040c00242a18e020012137c521000909ae4298004808f011c002425f8c520012125c82b0009091e89e8004848b4c94002423fa2a2001211dcd1b000908ce2608004841f214400241f9a25e00120f7d157000907b68a9800483cb3e8400241cb9fb200120e0d089000906f681480048367181400241a18c3e00120cec61d0009060e2d1800482d716a400241658b4e00120b0c5eb0009054e3038004826f1d2c00241358c5a0012094c62b000903ce312800481e3188c00240ef8c420012072c5ed0009037e0438067010203940778e4701be392a077c005010e019c07880ef02361db47c18fc51ce2237c9ac8e6f05de0702078c0e5010e03c408d80f30eda3e0c7e28e591cae06f417786e505422b5a079c11b0102021c03382790eda3e0c7e2848b1c5e237c177866b025e0a4c3de8e7e81e303bc00240e5a0d20014040808700f60394077c8c5018903961db811b210240cc83381cd01b63f1436988df05de0ad206fc2791eca3932061c1ef03da021c03340bd800a06e481280f701c6213428c82a2805700140ff8fc9222e0c1c006817101ee0474426802b1d9502c6357824a814709d41468d92813f001422687b302ca068204dc0a90581020e1198005800a07e202dc68b005b127c02a802c80b3014408e405788c23d248594043806602c201ac083016100a64eb816b007600d405b4005800a040404d874d088a072c19d9289026d0016080809b0e9a00140144031856e0af401d91be80570eac4154003800a040404d8f93000a466c9ef80030202110c23d846301f61184229809306d217d43a291bb0cca051c116802b000a04040a38003088611ec23080311f26214c30281dd0362492438e849d029500c6002919b0bea110c3a286650202000c0a98757227a051c1168103017a024c8a8836908a6118402b93df03ca00ae36b83bf026a04040fd857b0a720b4c1b886ed0dde17dc30e860503ba14cc117802b04be44740d1402b8056028c0798e20805707dc7114005820200ac0188043058a07ec62f80030e960bdc002846323763e4c8838129127e142c02c80df1f96016c340823a808700ac08085f508864002018c003020203ec015c74b0202000c01582f708c6001435680310d86) (ReplayFast.packedGroup 6 0xc240244045807204747608fc509164cfc0048059008900ae0158486804b009403b40638dc23cd2026c05b1e5100ae015804d1d06004c37080131f1600ac026805b1f923cd202dc6e50dba3cb2026c63b053500ae7c5863b00261f0401b802d1faa4f6c0294019816608b2009c0130032007e019811e803300643e0802b1932088200cc039023a01347e2801300320aec15f910f06120e9c760807d02a9006600980191f16121a00cc013009a006c015801f03ca006407b92470809006600c8012809b2194009402b8026036c7d9401b8072016a00ccf8b00f9004e00d8019005a004c00f822d1f8a00e4026800b006600f408e8251071a018c07f808500ca2fa404388df11aa00dc0158c9f0319021e0f28b5b16da2b5c53a8105057609a4301810b16a1019601c838d003e08b47e281e518ce019446f8b5b140e29d422c861280cb007c1168fc500c9021601c8033023a002c00980ff007a003400f822d1f8a082c2408be900cb1adc01b802b193e3a42031c04d00360064016801f045a3f140198251002607940c08c3700b208f418c802515ad01660a982bb057e32d47d7404d8072006c00c802d002600847e2848b091221a431e816105de237c02c8a7502a60604599804d135621b428c85dc809b013436940599f8a00e443482ef11be2db40f28b5b091618f4244801b003200b4009801f045a016411982c10fba106c2188be903a20a24599405983ca2d6c22c8c67140e184c1088be88027007c1168fc503ca00e4004848910d20bbc03180650a2a14c41c68013017a237c1df8b5b16f229d40828f4e80270024009818510da0162032c063001212240b08011091619ac01c854110d23f1403280ef01ae340c67f827919f1019673c8e5f1d0636d471b86531d0d018e004848902c2004424587db033a1f042958d150bb9007e01c801f016a059424384890c7e18f4006851d010900b601c802c803300e406080190d2240cc31d801b003e018c243807d0916092c019809c80c7006400d86910c76121c819801f0496018c03e848b02aa1ee407b406382a604641138063001a122a00cc01b00ca0bdc00c822d0186046404340c380ca0bdc31d8039023a037c0fe80c281bf190c01c811d1356006c03282f7003218ec06f8695090e01f424580cf02aa03dc1d588ae81bf190c01c811d135618ec0208487019f06cc38d40198c7600e400f80170082126408e801902f2030e022848a80cb036c00d803900ca04647e282bb05de389446f8ad680cb0c3c5dd401b8536036c34381e50072019408c801b002e08b41878231045e030c043c0b31ba5006e14d868700ca046418780db03ca00e411787c104621a9c043822d0036030e1778b9716660f940874065853600e403280c181e206740604085833a03c404240c18c8618ec243848b0a560216005800909863a5a032c29b0d061a1431d806502ce121c03e848b02c2055407b8009026a054c039825d1099019601c8f9301de079414d8039023a036c34186850c8618ec633808503fa060461b80e700ca130c243807d0a5e092c07b86a7002a08740f385e9045a4a0c5f4408581de0a6c01c811d01b61a1c321863b010a03b407480210986121c2978236810b01147b2404d8502083a01cd04d21f63f1401c83070c7a05849ee804d033a14ac2ee806f83f6108421680c107150136061811b010a046c01c90eb018607fc87d904d016a08b47e281171ad2033c037804d1bc63a8c77393450f5621243678f8b1e2d033e1438e568187413431e93dd0c760c1c7e290fb093e208c0d981f90a2a0b240fd8421085a03061769312816b05ac00f409984be05d47368e5f04ee09d46b88f831d05025e87681230242026401291bb0086033a002d265000901ee73d8e6504ea396201bc869006e1f04040807b006e3f0401b87c100f6026c3b68e53012e35941468e631f8a3f2429a85db05361a1c71581831cd20b443388e3b0cb622bc1c28264816311a40cf88f2812f05ac7e4407b812e026c03d80370f82381c3b68e531aca0a348768e631be206ec0ca403b801600ea04bc0370f82020203dc823006e060c7e440379f8a3f2488b88690eda02c40aa800d001202d4060803700f6036c293849f074e025c00f92348183142405a40bf9b363c6c1468eee816b3f240b081f5033102c688b876d01ed029e4268fe481430a3c78d409781e61f040ef40378f8203bc35b86a70eda025c28480db003e109c058849f09360b2428a8036812f08b43b686a70f82025c6b48e6f0392445c6fa4097812e142204ec84d02a9025e3e0876d010a036c1c183070239021607e8271051a3952040c04310d101ee06d829a80f306cc4b5406787f6019a038c071010a0594245848901f2041a03ac31d128501c60d9816501be01c437990be80e301d40d9816501be01c40338e4680eb08340d9816501be01c472b8733041a06cc0b280df00e200cc7738f590e5e3bb2038c0332181017e199895880bb0a74099897c808f01c43fd88031e9a1e7c0eb403f83660a6c161856e8077474c2ee40378012122200cc03f00f200dc0b2801f0366037c00c849f0c86036c0238191032e15ac02f848103f200ec02e811d075a4f7410082c880bb1f4464d80a1059100ee0e680e90fa243cc164403782ca007c0d980df2066127c31d80db00ba096412a80370076))) (q (q (ReplayFast.packedGroup 6 0x547db80ba802b06cc7db81b301de00ac0a98014805706cc102801920c600140d98030803306cc0a9884d1eca06cc0a98019092a004c05d4019834206747e08018803b0014048401381de0052008c005005625f2006c0052055002e0028515030606e403580b3048601bc01f8d96800b002c002801321da00340218125005a122a005c00b001a010c040848b1f16070a002c0050072004a002c01321da002c00e800d00660ac40028111007a0a94008401f8e3a016200ec013003a06cc00f806480170034005401b80360134006804b04be4f6a025c01d009501360f7801b0eda1dac163401b8036001c87681a90459006e03b801b009a015c0318f0f052a3692031c271049a365202bc01b009a03746ce4055801208b2026cfd504be4c62024c1830f6500d69178d2a80572e041988c36802b004400989ad045a0a4473c40118092013c008802b006a001c2d7822d0a6e21a403d8055002a013402b8be9027e37d46f782751be1015e29b853507d61c7a026c1b10472013202ac6e50dce398a024c04f002200ac01a80070b5e007c0b085370a5607ec82d85dd091602e43ed4011800e013c02480330116004400385af02c214ac04d848b1cda33f431e81a12241014e003822c8097018c0324041828a05244bf403d82a6014a01dc0090b1a08b2015c0070075003e059800e804b4944830401d8026001e0038025003a00ac3e08fc1009100ae072816b0e8100763538661000e078c012816b0cde08d2003c16b003a1984020804b02ca001a00ec02b003a1f04012803d1ae10076012801c807b3a0c1468e5e8063052c4d6402d84320002012c16b27b500260048084803b00ac024400980120074284400987f61a9c03383f107ee007404181a5011e00240128223022206fc13d9177053201f40ed402587f61a9c03383f1003a06940048223022206fc03682991aed002600483fb0d4e019c0158024803b00b400440179fa606b2004c009002e00744be8031007a42cc2208075127500f600481a5002e007414f4031801200c4019814280630024033846308ea107c00b801d1f1224ec7ab897d007a0354186803125563e2c112821e807b002400b801d00ce3e2449d81a501261e3400b897d00620abc134871d0446090c0504031865e24c200ec01d0012005c0a380cd088242cc044401d834a002400b806701261e3401b90c7003a0a3c6d7401d8012005c0a380c6801300c4004827f034a00f404390c902250026004803d00a9002601880090176003401e81a50e3a0072004c5d5001100f601881a507e207c4049803d01de02ec7eb907300ad00f61f881f3275e3d1401e81f1024e05cc00985090559015601881a5002641cc039808900a9007600e80890445023e0d288b8806300c404783f119c2015a047d0630d4e06941fd801300620a6c4328687044a01f404482231dfa369c1438f1e8063069438e8683034a0fc485981f303e211041d886a51e8a00c203ec71d00fa0002043c3f7010b04dc049407d9f721c4408880c9171d01e61728c0108c208fa03bc0130a1101ce13589ac80e31094180404f801a1422017c04f005e3cfc99981ca80df060c03c40658b5e004a031c00d0131016e6ad81091b85015638e84d7003b007405f404980920152003c007053d016608880008093012413b826d1cad0156729810d1cc5014e23480b1045101367028e0b04ea381a01dc03b0b5d00960128f0d1b4609dc77b404583ba296201dc03b0f8205ac0228091045a026c6b286a700d609f4731403b8a6a091401d40499ad209d46b1403b80920674295853502c20b1c3a28869084200ea00cc0530032013413b8da480a73c3c772828d1b2901260b580491fbe1012026c275003101260b58045012209040e28208808b003404c803702d6010c0228fc502c2007c295848b0c7a01bc9ee85dc808b0034047401f801a007a020c00d0086123201cc00d012d00b60b5800d0189002e0218f648013208c0d987ed02c214542ee82130916002c00490f2805705ac0b287be800b01540198004804b028c6c4826d1dc5007e0d08098803b00746c482791b45007614382711ded006677c826d1b15004e00e801900250076009801d1fa6395400f800d1cde09d47304021886e2e1200fcf830025007600993db001a06f200dc01b003a362c1398d94803b0a541438ee480373c146ce82771de1004e00680430246006c0098f650175006e0b090fa8033005c00c4013801a04a40d98174801b00ac0098039001a006c2489069005a0104840807101b6060c00c86da803700340098f8300661db4245801b1f16008200dc02b001a3e0c05a822d0eda004c3e0801b01661b6a00dc01f001b006c009800d0c761984333802d00a61f04010400d803600e408e802b002601f4245800b001200344d590f323a6190c00e87c105360086026805b00c500769858f5b00a5003601c848b00120084006807d0056004c0678823004a03dc0aa80450092007412e8072809301f40158039091600240108025001a033c0aa8161002606bc0a98207012a04d401b8903064e0c745ae404582aa006c0158161002602d40d78153026a00dc029402582c2067429585dc803700e408e802b00361acc02286a7016a08b47c5807d004a122c0048021019e1b5c0c0884d02e21f0429a8220808b219401c811d008a) (ReplayFast.packedGroup 6 0x9c595400d936e4052004c203037202cc0328c67009e00cc0068183001231c2007c003159500360348dbf00d63632004c05b045601740048fd31ca5002602e80651ac9000e00480030046003402e80b300ca012a006c009000606e40118039042e01740598063002100260018065004606e401c82171ae2018c6e84003801200a400180230012116421b805718cd00260048055186d0026116800d0006008c02386dd0006008c01c860300b2010c203880b0f5200fa001c019001e000c116800914690066014800314bd003e0018a5f000600a451a8137003202cc00180230072180c10d803d13f61e943c98065001e00c40108297077e21941618a170d7a289a008cdcb0f823722001c003013e0042025cd650f82359a018c2431d06090c73787c10095008e011803118e200a4613403180062932011c023040600c40368069009e36b2025c24300ce398a015c0691b6a012c6d64011802200a40158b5c809708b403280b30f8236bc6b3804d1ee900963e08df28047008c116802508b20f94039402598e2309c08180211755008e012845900ea01dc011807f18aa012c01483cd17fd008e0148023175101de0148be880eb11641ec807380963152012c009184d005e11780928017002c00b400f801e005a002c005004900be002802e80e300140d5406f800a029a023c047002d0176002805c8007000c00b406d8572005a035c005134d01a6054801680cf0a6400b406580d6005a003c00701a5018e002847c80c30014912405f800a49ca02dc005135901663d3801680af40fc00b404d800a505a025d413002d011600280ca808749fc00b403f9eda005a01ec33b002d00ee05680168073036400b4035866e005a019c0af002d00c600280cc805b001c2ee402b866a005a014c33d002d008e192801680430ca400b401f99e6005e0038017048a08ec64f826a802f001400b8958803305dc00d4017800a25f419983271276113c00282a9128500560a383728027051c94e400d80123072003c0050366001c02a8153001a31c400981a1002a25f4565801f21622fa4010800314bd00560d98c7e802700140068c710366054c2e48013002a071c022802315890056006800700aa054c565817f002e31c400980d90029005e01d8006802b001400380090366054c0d34013800a25f4006c007026e001400680070026118400a927b127500560028007002611840068153001206cc18e832f128624c437d83ef04d2191c038830a802700140a9800d124e06cc003805512ee05fc00481b11c1d00360d98007001a01e4635400d8026003400281b300560112006c33b000e00642208015001a001c0d9813d08c2005c001813a801b06cc0038013002a0cec00c8441001a04f200cc007088a001c0d98015027a118400b83ef03d1004e00a84f1036604f400c8153002629dc003802d08c6005c1f784d48027001c01684630012054c2ea8c5f058a23dc547809f0052004a016c00502a603ec36b81a31ade373200ac00700aa01ac00a400d800e0154230800d002e0fbc0108aee805700140d985c9038e008e35b804718c100560158023002a06cc1558c610556001c22080d903660dec003805508c2005c1df92b68057001c01184410676000c00381b301d627ec23083ef002d008e011833b066a001c0d98a07070212e456c4023802a06cc0038055066a2dec1c08021001a2d12010d27502fe02943d24015802a00662228006802b054c0d98007158a1c445498461002a005e23a80068027001c02a83df08c2054c12389f1027e004c00ac3ef030d004e003847701de37ea006cf45000f001c00681531595001e002800d02a6249c0a9800d000e2ae2006c00d0032004c672800d00320cf4009c00502a638c436b80fb00450036002800d028e004c4be8c71186e297c22c8437207e319a009c005002611644ac8c27000f13c400281b3001a001c4d68015000a06cc0068007135a0a3c73c4013800a06cc00689ad0026005c4ac833516ba008403f808c804300144ac8c27179e038460e4017800a00ac19e8973002606cc00689ad0bee14444a7807f12960f6400b80208057001419e805f1275005e0bb8005001a001c0d989ad00ba006c00ac0ef051e3982009c005001a051c48f833d146900360028015045a06cc4d6817f001a054c009801703621c7401583e51c0500ae5f880ab107d004e002822d001a054c07d86d71c62004c011c18f1b99004e1f28012803300140bd4017800a08b400b801907ca256200cc017045a0f940028017002a08b40d989ad02fe309c1ef83e724ea2f3c58287a5192a20743868022802f001400a822d036626b40158019002e215c946802d01a2309c06c806b006900b6002828512b100ae002822d036616344d64019800a119c00681b302a6005c13491c3192a42141da884d0c8e0c541a58e8b1f16038c12d82b6802f001400b826112b1005e00281b3135a0054116817f002e01a401a81d501b21e3c9e58c26802f2cac19e8b04802b00140a981391541004e002815301f638c46e3400d802a06cc0a9800d1fa6004c00a80190366003400b4019800a00540d981530342078400d4015803200540d0801a802b006400a80ef0035005600a802b0032001405d8061036626b40a993e7045a0a440008dcb1c6207ac0fb84d700b6386200ac02b0366)) (q (ReplayFast.packedGroup 3 0x946fc401383f603940dc8f932376004c94f804502562ef4261802c801b002c15080150026017c0e5400b801600140148a5e8017001451a400980062a82002c00500b61634004806700ca00440dc80050012016c2c68065003a080c03580310566002c101803700560bbc00c400b840600c4015800d00310016032800900ce00140278d64800b00240058067040606e4002801b0282002400580291859006e0278df0803300cc01d8b6a8023012c6b8400d85361a1c16186a7003635c4037807100a208bc1598469076a018405b4009986e00241f2801117d2003463c4011801231e40c49015006a05dc22a801f181a) (q (ReplayFast.packedGroup 2 0x409b8acb0166000400b8030800b0ad4000c00b00d201940598009000206e40178d2108a209bc34f83ff1af635f43e093a880030014225800b001209bc150800d00921c74000801f02d900360058009009e0702004c0090052003a002c003000a06e40068ac10b32004c4f4816f13de279c12780411be2) (ReplayFast.packedGroup 1 0x4f000e014c00082b5000a002403280031ac9002626e80090af6001403280108013001405980651acd000e001806700ba2ada002c003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28678 : (runProg 6 (evenMask 217) (s28678,get4 s28678 0) p28678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h98 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z5093 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2395 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z178,(R Z4158 u103 103),Z178,Z178⟩,⟨Z988,Z5230,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,(R (R (R Z4717 u63 63) u120 120) u127 127),Z353,Z353⟩,⟨Z1167,Z5368,Z1167,Z1167⟩,⟨Z2049,(R (R Z6323 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u126 Z2978 126),Z7799,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z522,Z4906,Z522,Z522⟩,⟨Z1358,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1358,Z1358⟩,⟨(R u60 Z2245 60),Z6848,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,Z5131,Z750,Z750⟩,⟨(R u93 Z1487 93),(R Z5726 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2469,Z7393,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z233 65),Z4314,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1007 24),(R (R Z5267 u63 63) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6034,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7534,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4774 u100 100),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u24 Z1207 24),Z5403,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2157 u34 34),Z6378,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u60 Z3054 60),Z7830,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z551,Z4960,Z551,Z551⟩,⟨Z1391,(R Z5552 u102 102),Z1391,Z1391⟩,⟨(R u60 Z2262 60),Z6870,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,(R Z5159 u102 102),Z905,Z905⟩,⟨(R u93 Z1528 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2510 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,(R (R Z4465 u63 63) u127 127),Z285,Z285⟩,⟨Z1042,(R (R Z5297 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u45 Z1886 45),(R (R Z6110 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u126 Z2778 126),Z7705,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z472,(R Z4822 u120 120),Z472,Z472⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2185,Z6586,Z2185,Z2185⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z573,(R (R Z5011 u63 63) u127 127),Z573,Z573⟩,⟨Z1414,(R Z5590 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2305 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,Z5193,Z957,Z957⟩,⟨(R u93 Z1580 93),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z7461 u16 16) u80 80),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z318,(R (R (R Z4587 u63 63) u100 100) u127 127),Z318,Z318⟩,⟨Z1127,(R Z5336 u120 120),Z1127,Z1127⟩,⟨Z2032,Z6238,Z2032,Z2032⟩,⟨(R u24 Z2847 24),Z7772,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z501,(R (R Z4864 u100 100) u120 120),Z501,Z501⟩,⟨Z1331,(R (R Z5469 u100 100) u120 120),Z1331,Z1331⟩,⟨Z2220,(R (R Z6782 u16 16) u80 80),Z2220,Z2220⟩,Z3339⟩,⟨⟨Z600,(R (R Z5050 u63 63) u127 127),Z600,Z600⟩,⟨Z1430,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R Z7151 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z5103,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z188,Z4198,Z188,Z188⟩,⟨Z993,(R Z5238 u102 102),Z993,Z993⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R Z5970 u16 16) u80 80),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z4738,Z360,Z360⟩,⟨Z1193,(R (R Z5378 u100 100) u120 120),Z1193,Z1193⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R Z6333 u16 16) u80 80),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2992,Z7804,Z2992,Z2992⟩⟩,⟨⟨Z531,(R (R Z4920 u63 63) u127 127),Z531,Z531⟩,⟨Z1370,(R Z5524 u103 103),Z1370,Z1370⟩,⟨(R u60 Z2250 60),Z6854,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),(R Z5139 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5733,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2482,(R (R Z7402 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z255,(R (R Z4365 u63 63) u127 127),Z255,Z255⟩,⟨Z1018,(R (R Z5277 u102 102) u103 103),Z1018,Z1018⟩,⟨Z1825,Z6050,Z1825,Z1825⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7582,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4784,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1211 24),(R (R Z5411 u63 63) u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2162 u34 34),Z6394,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u60 Z3061 60),(R Z7836 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,(R (R Z4978 u63 63) u127 127),Z557,Z557⟩,⟨Z1395,(R (R Z5562 u103 103) u120 120),Z1395,Z1395⟩,⟨Z2281,(R (R Z6886 u16 16) u80 80),Z2281,Z2281⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z921,(R Z5166 u103 103),Z921,Z921⟩,⟨(R u93 Z1532 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4470,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1077 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1947 u34 34),Z6142,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2793,(R Z7711 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z478,Z4831,Z478,Z478⟩,⟨(R u93 Z1287 93),(R Z5445 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6658,Z2199,Z2199⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z580,(R Z5024 u102 102),Z580,Z580⟩,⟨Z1418,(R (R Z5597 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3569⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨Z967,Z5203,Z967,Z967⟩,⟨(R u93 Z1591 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,(R (R (R Z4618 u63 63) u102 102) u127 127),Z329,Z329⟩,⟨Z1140,(R Z5344 u103 103),Z1140,Z1140⟩,⟨Z2036,Z6266,Z2036,Z2036⟩,⟨(R u24 Z2859 24),Z7777,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z505,(R Z4871 u102 102),Z505,Z505⟩,⟨Z1337,(R Z5475 u102 102),Z1337,Z1337⟩,⟨Z2225,(R (R Z6787 u16 16) u80 80),Z2225,Z2225⟩,Z3355⟩,⟨⟨Z611,(R Z5064 u102 102),Z611,Z611⟩,⟨Z1440,(R (R (R Z5649 u63 63) u120 120) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2338 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z5109,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5711 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2456 u64 64),Z7309,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4251 u63 63) u127 127),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z999,(R Z5254 u120 120),Z999,Z999⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4745,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1198 u88 88),(R Z5390 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R (R Z6342 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 Z3009 60),Z7808,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z542,Z4939,Z542,Z542⟩,⟨Z1380,(R Z5533 u102 102),Z1380,Z1380⟩,⟨(R u60 Z2254 60),Z6859,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5143,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R (R Z5742 u63 63) u127 127),Z1500,Z1500⟩,⟨(R Z2486 u80 80),(R (R Z7406 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z263,Z4378,Z263,Z263⟩,⟨Z1030,(R Z5285 u103 103),Z1030,Z1030⟩,⟨Z1835,Z6078,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z7612,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4798 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1215 24),Z5426,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u98 Z2171 98),Z6434,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u60 Z3068 60),(R Z7841 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z561,Z4991,Z561,Z561⟩,⟨Z1406,(R (R Z5571 u63 63) u127 127),Z1406,Z1406⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6941 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z928,Z5173,Z928,Z928⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5791 u102 102) u103 103),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2522,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z299 u102 102),Z4529,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1095,Z5316,Z1095,Z1095⟩,⟨Z1984,Z6158,Z1984,Z1984⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7719,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z489,(R Z4849 u100 100),Z489,Z489⟩,⟨Z1304,(R Z5450 u120 120),Z1304,Z1304⟩,⟨Z2209,(R Z6698 u64 64),Z2209,Z2209⟩,Z3319⟩,⟨⟨(R Z588 u16 16),(R (R Z5032 u103 103) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),(R (R Z5608 u100 100) u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3575⟩⟩,⟨⟨⟨Z162,Z4066,Z162,Z162⟩,⟨Z971,(R Z5213 u102 102),Z971,Z971⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,(R (R Z7469 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z340,(R (R (R Z4646 u63 63) u103 103) u127 127),Z340,Z340⟩,⟨(R Z1145 u88 88),(R Z5355 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2040,(R (R Z6298 u16 16) u80 80),Z2040,Z2040⟩,⟨(R u113 Z2928 113),(R Z7781 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z509,(R Z4878 u103 103),Z509,Z509⟩,⟨Z1345,Z5488,Z1345,Z1345⟩,⟨Z2237,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2237,Z2237⟩,Z3366⟩,⟨⟨(R Z616 u80 80),(R (R Z5072 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R (R Z5662 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7194 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),(R Z5117 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5720 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7370,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4266,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,Z5261,Z1003,Z1003⟩,⟨Z1811,Z6014,Z1811,Z1811⟩,⟨(R u60 Z2645 60),Z7495,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z386,(R Z4759 u102 102),Z386,Z386⟩,⟨(R u24 Z1203 24),Z5397,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7820,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z546,Z4947,Z546,Z546⟩,⟨Z1385,(R (R Z5541 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u60 Z2258 60),Z6864,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3452⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3763,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5153 u100 100) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z275,(R Z4406 u120 120),Z275,Z275⟩,⟨(R Z1037 u88 88),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1839 u34 34),Z6094,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2737,(R Z7629 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z462,(R Z4809 u120 120),Z462,Z462⟩,⟨(R u24 Z1219 24),(R Z5434 u102 102),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2178,Z6498,Z2178,Z2178⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7852 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z565,Z5005,Z565,Z565⟩,⟨Z1410,(R (R Z5580 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6950,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,(R (R Z5182 u63 63) u127 127),Z933,Z933⟩,⟨(R u29 Z1556 29),(R Z5797 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,(R (R Z4551 u63 63) u127 127),Z309,Z309⟩,⟨(R u24 Z1107 24),(R (R Z5326 u63 63) u127 127),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1999,Z6198,Z1999,Z1999⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7730,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,(R (R Z4858 u63 63) u127 127),Z497,Z497⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨Z2213,(R (R Z6764 u16 16) u80 80),Z2213,Z2213⟩,Z3325⟩,⟨⟨Z593,(R (R Z5041 u63 63) u127 127),Z593,Z593⟩,⟨(R u60 Z1426 60),(R (R Z5617 u102 102) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),Z7138,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩⟩,⟨⟨⟨Z167,(R (R Z4118 u63 63) u127 127),Z167,Z167⟩,⟨Z983,Z5224,Z983,Z983⟩,⟨(R Z1655 u80 80),(R (R (R Z5849 u63 63) u120 120) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4670 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1154 24),(R Z5363 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2045,(R (R Z6314 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2946,(R Z7786 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z513,(R Z4894 u120 120),Z513,Z513⟩,⟨Z1354,(R Z5495 u120 120),Z1354,Z1354⟩,⟨Z2241,Z6811,Z2241,Z2241⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5084 u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1453,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1453,Z1453⟩,⟨(R u45 Z2383 45),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z671,Z5095,Z671,Z671⟩,⟨(R Z1464 u124 124),Z5688,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2397 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z179,(R Z4174 u120 120),Z179,Z179⟩,⟨Z989,(R Z5231 u120 120),Z989,Z989⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5954,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,(R (R (R Z4718 u63 63) u120 120) u127 127),Z354,Z354⟩,⟨Z1186,(R Z5369 u120 120),Z1186,Z1186⟩,⟨Z2050,(R (R Z6326 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u126 Z2979 126),Z7800,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z528,Z4910,Z528,Z528⟩,⟨Z1359,Z5510,Z1359,Z1359⟩,⟨Z2246,Z6849,Z2246,Z2246⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,Z5132,Z767,Z767⟩,⟨(R u93 Z1489 93),(R Z5727 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2472,(R Z7394 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z244,Z4315,Z244,Z244⟩,⟨(R u24 Z1008 24),(R (R Z5268 u100 100) u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6038,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7546,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4775 u102 102),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u24 Z1208 24),(R Z5404 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2158 u34 34),Z6382,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u60 Z3055 60),(R Z7831 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z554,(R (R Z4965 u63 63) u127 127),Z554,Z554⟩,⟨Z1392,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1392,Z1392⟩,⟨Z2269,Z6872,Z2269,Z2269⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z906,(R Z5160 u102 102),Z906,Z906⟩,⟨(R u93 Z1529 93),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z287,(R (R Z4466 u63 63) u127 127),Z287,Z287⟩,⟨(R u29 Z1044 29),(R Z5299 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6114,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7706,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z473,(R (R Z4825 u63 63) u127 127),Z473,Z473⟩,⟨(R u29 Z1255 29),(R Z5439 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6590,Z2189,Z2189⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z574,(R (R Z5017 u100 100) u120 120),Z574,Z574⟩,⟨Z1415,Z5591,Z1415,Z1415⟩,⟨(R u45 Z2306 45),Z7061,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z959,Z5194,Z959,Z959⟩,⟨(R u93 Z1581 93),(R (R Z5807 u102 102) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,(R Z4595 u102 102),Z320,Z320⟩,⟨Z1128,(R (R Z5339 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2033,Z6242,Z2033,Z2033⟩,⟨(R u24 Z2850 24),Z7774,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z502,(R (R (R Z4867 u63 63) u100 100) u127 127),Z502,Z502⟩,⟨Z1333,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1333,Z1333⟩,⟨Z2222,(R (R Z6784 u16 16) u80 80),Z2222,Z2222⟩,Z3341⟩,⟨⟨Z601,(R (R (R Z5053 u63 63) u120 120) u127 127),Z601,Z601⟩,⟨(R u60 Z1431 60),(R (R Z5637 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2333 45),Z7152,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z696,Z5104,Z696,Z696⟩,⟨(R u29 Z1471 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7301 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R Z189 u100 100),Z4206,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z994 24),(R Z5239 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z5971 u16 16) u80 80),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2613 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4739,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1195 u88 88),(R (R (R Z5381 u63 63) u100 100) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z6334 u16 16) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z7805,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z536,Z4924,Z536,Z536⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨Z2251,(R Z6855 u64 64),Z2251,Z2251⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),(R Z5140 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5734 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2483 u80 80),(R (R Z7403 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z256,(R (R Z4366 u63 63) u127 127),Z256,Z256⟩,⟨Z1023,(R Z5278 u102 102),Z1023,Z1023⟩,⟨Z1826,Z6058,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z7599,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4785,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1212 24),(R (R (R Z5414 u63 63) u120 120) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u98 Z2164 98),(R Z6398 u64 64),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u60 Z3062 60),Z7838,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z558,Z4979,Z558,Z558⟩,⟨Z1396,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,(R (R Z5168 u103 103) u120 120),Z923,Z923⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2517 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4491,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1082 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6146,Z1948,Z1948⟩,⟨Z2797,Z7712,Z2797,Z2797⟩⟩,⟨⟨Z483,(R (R Z4837 u63 63) u127 127),Z483,Z483⟩,⟨(R u93 Z1292 93),(R Z5446 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,(R Z6671 u64 64),Z2203,Z2203⟩,(R u126 Z3306 126)⟩,⟨⟨Z581,(R (R Z5025 u102 102) u120 120),Z581,Z581⟩,⟨Z1419,(R Z5598 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2314 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3570⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,⟨Z968,(R Z5204 u120 120),Z968,Z968⟩,⟨(R u93 Z1593 93),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z7466 u16 16) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z331,(R (R (R Z4619 u63 63) u102 102) u127 127),Z331,Z331⟩,⟨(R Z1142 u88 88),Z5345,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2037,Z6278,Z2037,Z2037⟩,⟨(R Z2861 u64 64),Z7778,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z506,(R (R Z4872 u102 102) u120 120),Z506,Z506⟩,⟨Z1342,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1342,Z1342⟩,⟨Z2230,(R (R Z6789 u16 16) u80 80),Z2230,Z2230⟩,Z3357⟩,⟨⟨(R Z612 u80 80),Z5066,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1441,(R Z5653 u100 100),Z1441,Z1441⟩,⟨(R u109 Z2356 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z5110,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2457 u16 16),Z7321,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z193 u100 100),Z4254,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 Z1000 24),(R (R Z5257 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4747 u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1199 u88 88),(R Z5392 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3025 u63 63),(R Z7817 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z543,Z4941,Z543,Z543⟩,⟨Z1381,Z5535,Z1381,Z1381⟩,⟨Z2255,Z6861,Z2255,Z2255⟩,Z3434⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3760,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5144 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5743 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2487 u80 80),(R (R Z7407 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z264,(R Z4385 u102 102),Z264,Z264⟩,⟨Z1031,(R Z5286 u103 103),Z1031,Z1031⟩,⟨Z1836,Z6082,Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z7614,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4799,Z455,Z455⟩,⟨(R u24 Z1216 24),(R Z5427 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2174,Z6438,Z2174,Z2174⟩,⟨(R u60 Z3072 60),(R Z7842 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z562,Z4997,Z562,Z562⟩,⟨Z1407,(R Z5573 u120 120),Z1407,Z1407⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6944 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,(R Z5174 u120 120),Z930,Z930⟩,⟨Z1553,(R (R (R Z5792 u102 102) u103 103) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z4531,Z300,Z300⟩,⟨(R u24 Z1096 24),Z5321,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1987,Z6162,Z1987,Z1987⟩,⟨(R (R Z2835 u120 120) u127 127),Z7720,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z491,(R Z4850 u102 102),Z491,Z491⟩,⟨Z1307,(R (R Z5453 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2210,(R (R Z6716 u16 16) u80 80),Z2210,Z2210⟩,Z3320⟩,⟨⟨Z589,(R (R (R Z5035 u63 63) u103 103) u127 127),Z589,Z589⟩,⟨(R u60 Z1423 60),(R Z5610 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),Z7100,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3578⟩⟩,⟨⟨⟨Z164,(R Z4083 u100 100),Z164,Z164⟩,⟨Z972,(R Z5214 u103 103),Z972,Z972⟩,⟨Z1639,(R (R Z5842 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2576 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,(R (R (R Z4647 u63 63) u103 103) u127 127),Z343,Z343⟩,⟨Z1146,Z5358,Z1146,Z1146⟩,⟨Z2041,(R (R Z6299 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7782,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,(R (R (R Z4882 u63 63) u103 103) u127 127),Z510,Z510⟩,⟨Z1348,Z5489,Z1348,Z1348⟩,⟨Z2238,Z6799,Z2238,Z2238⟩,Z3370⟩,⟨⟨(R Z617 u80 80),Z5074,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2362 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z5121,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5721 u102 102) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7377,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4298 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,Z5262,Z1004,Z1004⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6018,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u60 Z2646 60),Z7516,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z392,Z4761,Z392,Z392⟩,⟨(R u24 Z1204 24),Z5398,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2122 109),Z6358,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7821,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4951 u63 63) u127 127),Z547,Z547⟩,⟨Z1388,(R (R Z5543 u100 100) u103 103),Z1388,Z1388⟩,⟨(R u60 Z2259 60),Z6867,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R (R Z5156 u63 63) u100 100) u127 127),Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z276,(R (R Z4418 u63 63) u127 127),Z276,Z276⟩,⟨(R Z1038 u88 88),Z5292,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1843,(R Z6098 u64 64),Z1843,Z1843⟩,⟨Z2750,Z7698,Z2750,Z2750⟩⟩,⟨⟨Z465,(R (R Z4812 u63 63) u127 127),Z465,Z465⟩,⟨(R u24 Z1220 24),(R Z5435 u103 103),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u98 Z2179 98),Z6522,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z567,Z5006,Z567,Z567⟩,⟨Z1411,(R (R (R Z5583 u63 63) u120 120) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6987,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R Z5183 u120 120),Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,(R (R Z4559 u100 100) u103 103),Z310,Z310⟩,⟨(R u24 Z1108 24),Z5329,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2001,Z6210,Z2001,Z2001⟩,⟨Z2841,(R Z7732 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z498,(R (R Z4859 u100 100) u102 102),Z498,Z498⟩,⟨Z1328,(R Z5460 u120 120),Z1328,Z1328⟩,⟨Z2214,Z6772,Z2214,Z2214⟩,Z3327⟩,⟨⟨Z594,(R Z5043 u120 120),Z594,Z594⟩,⟨Z1427,(R (R Z5621 u102 102) u120 120),Z1427,Z1427⟩,⟨(R u109 Z2326 109),Z7139,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3593⟩⟩,⟨⟨⟨Z172,(R (R Z4119 u63 63) u127 127),Z172,Z172⟩,⟨Z984,(R Z5227 u103 103),Z984,Z984⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5853 u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4671 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1155 24),(R Z5364 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2046,(R (R Z6315 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u60 Z2950 60),Z7787,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z517,(R (R Z4897 u63 63) u127 127),Z517,Z517⟩,⟨Z1355,(R (R Z5498 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,Z3392⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5087 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,(R Z5680 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2384 45),Z7240,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z693 u16 16),Z5096,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5692 u63 63) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2409 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z181,(R (R Z4186 u63 63) u127 127),Z181,Z181⟩,⟨(R u24 Z990 24),(R (R Z5234 u63 63) u127 127),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5958,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1187,(R (R Z5372 u63 63) u127 127),Z1187,Z1187⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R Z6327 u16 16) u80 80),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R u126 Z2990 126),(R Z7802 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z529,(R Z4912 u102 102),Z529,Z529⟩,⟨Z1360,(R Z5512 u102 102),Z1360,Z1360⟩,⟨(R u60 Z2248 60),Z6850,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z5133,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5728 u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2475,(R (R Z7398 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z247,Z4326,Z247,Z247⟩,⟨Z1009,(R (R Z5269 u100 100) u103 103),Z1009,Z1009⟩,⟨Z1823,(R (R Z6042 u16 16) u80 80),Z1823,Z1823⟩,⟨(R (R Z2678 u100 100) u124 124),Z7553,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4777,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1209 24),(R (R Z5407 u63 63) u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2159,Z6386,Z2159,Z2159⟩,⟨(R u60 Z3056 60),(R Z7832 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z555,(R Z4969 u100 100),Z555,Z555⟩,⟨Z1393,(R Z5560 u103 103),Z1393,Z1393⟩,⟨Z2272,(R Z6873 u64 64),Z2272,Z2272⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,(R (R Z5161 u102 102) u120 120),Z907,Z907⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5770 u100 100) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2512 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,(R (R Z4467 u63 63) u127 127),Z290,Z290⟩,⟨(R u93 Z1070 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u34 34),Z6118,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2787,Z7708,Z2787,Z2787⟩⟩,⟨⟨Z475,Z4827,Z475,Z475⟩,⟨(R u93 Z1281 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6594,Z2197,Z2197⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z575,(R (R (R Z5020 u63 63) u100 100) u127 127),Z575,Z575⟩,⟨Z1416,Z5592,Z1416,Z1416⟩,⟨(R u45 Z2308 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3564⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z960,(R Z5200 u103 103),Z960,Z960⟩,⟨(R u93 Z1582 93),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,(R Z4603 u102 102),Z323,Z323⟩,⟨Z1131,Z5341,Z1131,Z1131⟩,⟨Z2034,Z6251,Z2034,Z2034⟩,⟨(R u24 Z2853 24),(R Z7775 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z503,(R (R Z4868 u102 102) u103 103),Z503,Z503⟩,⟨Z1335,(R (R Z5473 u102 102) u103 103),Z1335,Z1335⟩,⟨Z2223,(R (R Z6785 u16 16) u80 80),Z2223,Z2223⟩,Z3351⟩,⟨⟨Z605,Z5059,Z605,Z605⟩,⟨(R u60 Z1432 60),(R (R Z5642 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z7154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),(R Z5106 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1472 29),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R (R Z7305 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z190 u100 100),(R Z4215 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z995 24),(R Z5243 u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5974,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2614 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4741 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1196 u88 88),(R Z5385 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z6335 u16 16) u80 80),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2999,Z7806,Z2999,Z2999⟩⟩,⟨⟨Z539,Z4930,Z539,Z539⟩,⟨Z1375,Z5527,Z1375,Z1375⟩,⟨(R u60 Z2252 60),Z6856,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,Z5141,Z776,Z776⟩,⟨(R u93 Z1496 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2484 u80 80),(R (R Z7404 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z261,(R (R Z4367 u63 63) u127 127),Z261,Z261⟩,⟨Z1024,(R (R Z5281 u102 102) u120 120),Z1024,Z1024⟩,⟨Z1827,Z6066,Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z7603,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4788,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1213 24),Z5418,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2165,Z6414,Z2165,Z2165⟩,⟨(R u60 Z3066 60),(R Z7839 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z559,Z4980,Z559,Z559⟩,⟨Z1400,Z5567,Z1400,Z1400⟩,⟨(R Z2291 u124 124),(R (R Z6938 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,(R (R (R Z5171 u63 63) u103 103) u127 127),Z926,Z926⟩,⟨(R u93 Z1534 93),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4510 u63 63) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1083 93),Z5313,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1950 u34 34),Z6154,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2809 u63 63),Z7715,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z486,(R Z4840 u102 102),Z486,Z486⟩,⟨(R u93 Z1293 93),Z5448,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2204,Z6690,Z2204,Z2204⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z585,(R (R (R Z5028 u63 63) u102 102) u127 127),Z585,Z585⟩,⟨(R u60 Z1420 60),(R Z5599 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2315 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩,⟨⟨⟨Z160,(R (R Z4046 u63 63) u127 127),Z160,Z160⟩,⟨Z969,(R (R Z5207 u63 63) u127 127),Z969,Z969⟩,⟨(R Z1604 u127 127),(R (R Z5828 u103 103) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2557 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,(R Z4623 u103 103),Z332,Z332⟩,⟨(R Z1143 u88 88),(R Z5348 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,Z6286,Z2038,Z2038⟩,⟨(R u113 Z2921 113),Z7779,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z507,(R (R (R Z4875 u63 63) u102 102) u127 127),Z507,Z507⟩,⟨Z1343,(R (R Z5484 u103 103) u120 120),Z1343,Z1343⟩,⟨Z2235,(R (R Z6790 u16 16) u80 80),Z2235,Z2235⟩,Z3359⟩,⟨⟨(R Z613 u80 80),Z5068,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1442,(R Z5654 u102 102),Z1442,Z1442⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7191 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,(R Z5111 u120 120),Z722,Z722⟩,⟨(R u29 Z1476 29),(R (R Z5717 u102 102) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7351,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4257,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1001 24),(R Z5258 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2626,Z7490,Z2626,Z2626⟩⟩,⟨⟨Z380,(R (R Z4750 u63 63) u127 127),Z380,Z380⟩,⟨Z1200,(R (R Z5393 u103 103) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,Z7818,Z3041,Z3041⟩⟩,⟨⟨Z544,Z4945,Z544,Z544⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R u60 Z2256 60),(R Z6862 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5147 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z267,(R Z4386 u102 102),Z267,Z267⟩,⟨Z1035,(R Z5287 u103 103),Z1035,Z1035⟩,⟨Z1837,Z6086,Z1837,Z1837⟩,⟨(R Z2731 u125 125),Z7616,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z459,Z4802,Z459,Z459⟩,⟨(R u24 Z1217 24),(R (R Z5430 u63 63) u127 127),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u98 Z2176 98),Z6442,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7845 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z563,(R (R Z5001 u63 63) u127 127),Z563,Z563⟩,⟨Z1408,(R (R Z5576 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3856,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,(R (R Z5177 u63 63) u127 127),Z931,Z931⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z304,(R Z4538 u120 120),Z304,Z304⟩,⟨Z1101,Z5322,Z1101,Z1101⟩,⟨Z1996,(R (R Z6174 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R Z2836 u103 103) u120 120),Z7721,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,Z4852,Z492,Z492⟩,⟨Z1321,(R Z5455 u102 102),Z1321,Z1321⟩,⟨Z2211,(R (R Z6733 u16 16) u80 80),Z2211,Z2211⟩,Z3321⟩,⟨⟨(R Z590 u16 16),Z5036,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1424,(R (R Z5613 u100 100) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2321 109),(R Z7106 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3579⟩⟩,⟨⟨⟨Z165,Z4099,Z165,Z165⟩,⟨Z979,(R Z5218 u120 120),Z979,Z979⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5843 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z347,Z4651,Z347,Z347⟩,⟨(R Z1147 u88 88),(R Z5359 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,(R (R Z6306 u16 16) u80 80),Z2042,Z2042⟩,⟨(R u113 Z2939 113),Z7783,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z511,(R (R Z4888 u63 63) u127 127),Z511,Z511⟩,⟨Z1349,(R Z5490 u120 120),Z1349,Z1349⟩,⟨Z2239,Z6800,Z2239,Z2239⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5077,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,(R (R Z5672 u102 102) u103 103),Z1450,Z1450⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3719,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z747 u16 16),(R (R Z5126 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2466,Z7381,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4310 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,Z5263,Z1005,Z1005⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z6026 u64 64),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u60 Z2648 60),Z7517,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4764 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1205 24),(R Z5399 u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2133 u97 97),Z6366,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7822 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z548,(R Z4958 u103 103),Z548,Z548⟩,⟨Z1389,(R Z5545 u100 100),Z1389,Z1389⟩,⟨Z2260,(R Z6868 u64 64),Z2260,Z2260⟩,Z3455⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3774,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z894,(R (R Z5157 u102 102) u103 103),Z894,Z894⟩,⟨(R u29 Z1508 29),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z281,(R (R Z4419 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1040 u88 88),Z5293,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R Z2756 u62 62),Z7703,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z466,Z4815,Z466,Z466⟩,⟨(R u24 Z1221 24),Z5436,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u98 Z2180 98),Z6574,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u126 Z3195 126)⟩,⟨⟨Z568,Z5007,Z568,Z568⟩,⟨Z1412,Z5587,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z7004,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R (R Z5186 u63 63) u127 127),Z936,Z936⟩,⟨(R u29 Z1565 29),(R Z5802 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,(R Z4567 u100 100),Z314,Z314⟩,⟨(R u24 Z1111 24),Z5334,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,(R (R Z6234 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u24 Z2844 24),Z7769,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z499,(R (R Z4860 u100 100) u103 103),Z499,Z499⟩,⟨Z1329,(R (R Z5463 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2217,(R (R Z6779 u16 16) u80 80),Z2217,Z2217⟩,Z3333⟩,⟨⟨Z595,(R (R Z5046 u63 63) u127 127),Z595,Z595⟩,⟨(R u60 Z1428 60),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7145,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3594⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,⟨Z985,Z5228,Z985,Z985⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5856 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4691 u63 63) u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1158 24),Z5366,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2047,(R (R Z6318 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u60 Z2961 60),Z7792,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z518,(R (R (R Z4900 u63 63) u120 120) u127 127),Z518,Z518⟩,⟨Z1356,(R Z5499 u120 120),Z1356,Z1356⟩,⟨Z2243,Z6832,Z2243,Z2243⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5090,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),(R Z5681 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2386 45),Z7274,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R Z5101 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z5693,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z184,(R (R Z4187 u63 63) u127 127),Z184,Z184⟩,⟨Z992,(R Z5237 u100 100),Z992,Z992⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z5962,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4733,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1192,(R Z5376 u100 100),Z1192,Z1192⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z6330 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u126 Z2991 126),Z7803,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z530,(R Z4917 u120 120),Z530,Z530⟩,⟨Z1368,(R (R Z5520 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2249,Z6851,Z2249,Z2249⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z5137 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2478,(R (R Z7400 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z251,(R Z4354 u120 120),Z251,Z251⟩,⟨Z1017,(R (R (R Z5276 u63 63) u100 100) u127 127),Z1017,Z1017⟩,⟨Z1824,Z6046,Z1824,Z1824⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7581,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4783 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1210 24),(R Z5408 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2160 u34 34),Z6390,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u60 Z3060 60),Z7833,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4972,Z556,Z556⟩,⟨Z1394,(R Z5561 u103 103),Z1394,Z1394⟩,⟨Z2275,Z6879,Z2275,Z2275⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z920,(R (R (R Z5164 u63 63) u102 102) u127 127),Z920,Z920⟩,⟨(R u93 Z1531 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z294,Z4469,Z294,Z294⟩,⟨(R u93 Z1076 93),(R Z5303 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u34 34),Z6134,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2790,Z7709,Z2790,Z2790⟩⟩,⟨⟨Z477,(R Z4828 u100 100),Z477,Z477⟩,⟨(R u93 Z1286 93),Z5443,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z6599 u64 64),Z2198,Z2198⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z579,(R (R Z5021 u102 102) u103 103),Z579,Z579⟩,⟨(R u60 Z1417 60),Z5593,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3566⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,⟨Z962,Z5201,Z962,Z962⟩,⟨(R u93 Z1590 93),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7464 u16 16) u80 80),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z328,(R (R Z4606 u102 102) u120 120),Z328,Z328⟩,⟨Z1139,(R Z5342 u100 100),Z1139,Z1139⟩,⟨Z2035,Z6258,Z2035,Z2035⟩,⟨(R u24 Z2856 24),Z7776,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z504,(R Z4869 u102 102),Z504,Z504⟩,⟨Z1336,(R Z5474 u102 102),Z1336,Z1336⟩,⟨Z2224,(R (R Z6786 u16 16) u80 80),Z2224,Z2224⟩,Z3352⟩,⟨⟨Z607,Z5060,Z607,Z607⟩,⟨(R u60 Z1433 60),(R (R Z5646 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2336 45),(R Z7169 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z5108,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5710 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2446,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4250 u63 63) u127 127),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z996 24),(R (R Z5246 u63 63) u127 127),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5978,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4744,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1197 u88 88),(R (R (R Z5389 u63 63) u102 102) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z6341 u16 16) u80 80),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u60 Z3007 60),(R Z7807 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z541,(R (R Z4936 u63 63) u127 127),Z541,Z541⟩,⟨Z1377,(R (R Z5531 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2253,Z6857,Z2253,Z2253⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5142,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5739 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2485 u80 80),(R (R Z7405 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z262,Z4374,Z262,Z262⟩,⟨Z1025,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1025,Z1025⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z7606,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4789 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1214 24),Z5420,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u98 Z2170 98),Z6426,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u60 Z3067 60),Z7840,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,(R (R Z4990 u63 63) u127 127),Z560,Z560⟩,⟨Z1402,(R Z5568 u120 120),Z1402,Z1402⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z6939 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,Z5172,Z927,Z927⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5789 u102 102) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R Z7442 u16 16) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4511 u63 63) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1091,Z5314,Z1091,Z1091⟩,⟨Z1983,Z6155,Z1983,Z1983⟩,⟨Z2810,Z7716,Z2810,Z2810⟩⟩,⟨⟨Z488,(R (R Z4848 u63 63) u127 127),Z488,Z488⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,Z6694,Z2205,Z2205⟩,Z3317⟩,⟨⟨(R Z586 u16 16),(R Z5030 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1421,(R (R Z5607 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3574⟩⟩,⟨⟨⟨Z161,(R (R Z4047 u63 63) u127 127),Z161,Z161⟩,⟨Z970,Z5208,Z970,Z970⟩,⟨Z1606,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z334,(R Z4627 u103 103),Z334,Z334⟩,⟨(R Z1144 u88 88),(R (R Z5351 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2039,(R (R Z6294 u16 16) u80 80),Z2039,Z2039⟩,⟨(R u113 Z2927 113),Z7780,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z508,(R Z4876 u103 103),Z508,Z508⟩,⟨Z1344,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1344,Z1344⟩,⟨Z2236,(R (R Z6791 u16 16) u80 80),Z2236,Z2236⟩,Z3363⟩,⟨⟨(R Z614 u80 80),(R Z5069 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1444,Z5658,Z1444,Z1444⟩,⟨(R u109 Z2359 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,(R (R Z5114 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1479 29),(R Z5718 u102 102),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7364,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z218,Z4258,Z218,Z218⟩,⟨(R u24 Z1002 24),(R Z5259 u102 102),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨Z2628,Z7494,Z2628,Z2628⟩⟩,⟨⟨Z383,Z4755,Z383,Z383⟩,⟨(R u24 Z1202 24),(R (R (R Z5396 u63 63) u103 103) u127 127),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,Z7819,Z3045,Z3045⟩⟩,⟨⟨Z545,Z4946,Z545,Z545⟩,⟨Z1384,(R Z5538 u120 120),Z1384,Z1384⟩,⟨Z2257,Z6863,Z2257,Z2257⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5148 u100 100) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z268,(R Z4387 u102 102),Z268,Z268⟩,⟨(R Z1036 u88 88),(R (R Z5288 u103 103) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,Z6090,Z1838,Z1838⟩,⟨Z2734,Z7628,Z2734,Z2734⟩⟩,⟨⟨Z460,(R Z4803 u100 100),Z460,Z460⟩,⟨(R u24 Z1218 24),(R Z5433 u100 100),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u98 Z2177 98),(R Z6446 u64 64),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7851 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z564,(R Z5004 u103 103),Z564,Z564⟩,⟨Z1409,(R Z5577 u120 120),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6948,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R Z5179 u120 120),Z932,Z932⟩,⟨(R u29 Z1555 29),(R Z5796 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,(R (R Z4550 u63 63) u127 127),Z308,Z308⟩,⟨(R u24 Z1106 24),(R Z5323 u120 120),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1998,Z6178,Z1998,Z1998⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7722 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,(R Z4855 u120 120),Z496,Z496⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨Z2212,(R (R Z6749 u16 16) u80 80),Z2212,Z2212⟩,Z3323⟩,⟨⟨(R Z591 u16 16),(R Z5038 u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1425,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2322 109),Z7137,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩⟩,⟨⟨⟨Z166,(R (R Z4117 u63 63) u127 127),Z166,Z166⟩,⟨Z980,(R (R Z5221 u63 63) u127 127),Z980,Z980⟩,⟨(R Z1654 u88 88),(R (R Z5846 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4655,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1148,(R (R Z5362 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2044,(R (R Z6307 u16 16) u80 80),Z2044,Z2044⟩,⟨(R Z2942 u125 125),Z7785,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z512,(R (R Z4893 u63 63) u127 127),Z512,Z512⟩,⟨Z1353,(R (R Z5493 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2240,Z6810,Z2240,Z2240⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5083,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5674 u102 102),Z1451,Z1451⟩,⟨Z2382,(R (R Z7200 u16 16) u80 80),Z2382,Z2382⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨(R Z748 u16 16),Z5127,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5725 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,Z7386,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z232 65),Z4313,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1006 24),(R Z5264 u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6030,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2651,Z7533,Z2651,Z2651⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4767 u63 63) u127 127),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1206 24),(R (R Z5402 u63 63) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨(R (R Z3050 u124 124) u127 127),Z7828,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4959,Z550,Z550⟩,⟨Z1390,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1390,Z1390⟩,⟨(R u60 Z2261 60),Z6869,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3458⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3793,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z904,(R Z5158 u102 102),Z904,Z904⟩,⟨(R u93 Z1527 93),(R (R Z5761 u100 100) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z284,Z4447,Z284,Z284⟩,⟨(R Z1041 u88 88),(R Z5294 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),Z6106,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u126 Z2769 126),(R Z7704 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z471,(R Z4816 u100 100),Z471,Z471⟩,⟨(R u24 Z1224 24),Z5437,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u98 Z2182 98),Z6578,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u126 Z3198 126)⟩,⟨⟨Z569,(R Z5008 u120 120),Z569,Z569⟩,⟨Z1413,(R Z5588 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2304 45),Z7009,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,(R (R (R Z5189 u63 63) u120 120) u127 127),Z941,Z941⟩,⟨(R u29 Z1567 29),(R (R Z5803 u102 102) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,(R (R (R Z4586 u63 63) u100 100) u127 127),Z315,Z315⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨Z2031,(R (R Z6235 u16 16) u80 80),Z2031,Z2031⟩,⟨Z2846,Z7770,Z2846,Z2846⟩⟩,⟨⟨Z500,(R Z4861 u100 100),Z500,Z500⟩,⟨Z1330,(R (R Z5465 u100 100) u103 103),Z1330,Z1330⟩,⟨Z2219,(R (R Z6780 u16 16) u80 80),Z2219,Z2219⟩,Z3335⟩,⟨⟨Z599,(R Z5047 u120 120),Z599,Z599⟩,⟨(R u60 Z1429 60),(R Z5626 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2330 45),Z7146,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩⟩,⟨⟨⟨Z175,Z4134,Z175,Z175⟩,⟨Z986,Z5229,Z986,Z986⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5859 u63 63) u120 120) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4707 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1160,Z5367,Z1160,Z1160⟩,⟨Z2048,(R (R Z6322 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z2962 60),Z7797,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨Z1357,(R (R Z5502 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2244,(R Z6838 u64 64),Z2244,Z2244⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5091,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5683 u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2393 45),Z7288,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28678 ok28678)
