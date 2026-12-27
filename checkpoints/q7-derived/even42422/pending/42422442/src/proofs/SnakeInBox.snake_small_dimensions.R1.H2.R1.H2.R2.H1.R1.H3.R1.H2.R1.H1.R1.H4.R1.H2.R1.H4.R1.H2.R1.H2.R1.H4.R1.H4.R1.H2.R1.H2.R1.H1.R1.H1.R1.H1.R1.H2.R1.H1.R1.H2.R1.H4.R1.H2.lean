import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 90169885884436) (lf 57349)) (node (lf 12282355879) (lf 864786795630952494) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 8855256909476329340980) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 2056272) (lf 15906676901) (lf 15906676901))) (node (node (lf 7305658333200028598407) (lf 107212988088350) (lf 108862657576996) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 783712105525526556) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756680) (lf 7896161332227578953792) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980484269) (lf 140754334187576) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731948684) (lf 810742501865848876) (lf 134156257230956) (lf 9731948684)) (node (lf 101717107859607) (lf 7822230222052832739358) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1130494775062216712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162423) (lf 8707493781512778776584) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155849) (lf 13423108168) (lf 8781623064364780814404) (lf 5973155849)) (node (lf 16980091037) (lf 7084369473998944649260) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 1153040260990173192) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3490145) (lf 1153022669609173012) (lf 1335435)) (node (lf 12416491657) (lf 1135012668878323776) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 7896161325630509187124) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 2097403) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 131951059927107) (lf 130853024677926) (lf 11476787339)) (node (lf 3691421747) (lf 7379562406379015110684) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 12885934144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 140750642962500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 1080959579020197934) (lf 9003056033251550101540) (lf 5704491029)) (node (lf 106115288719541) (lf 7822284265248361283614) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374647496) (lf 1107970729612066824) (lf 119311374647496) (lf 119311374647496)) (node (lf 14020088513050675347516) (lf 101164197019656) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478164998020038606860) (lf 1080981571400237142) (lf 1153040265150922822) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 9298167914032467279916) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474265) (lf 1130511268542185492) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195173) (lf 129751768203276) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9003074038853966594068) (lf 9463472261)) (node (lf 11745452171) (lf 131951060041840) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 1135006070600597556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551784008) (lf 1130504672680280102) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9731940485) (lf 864776894858919964) (lf 129755526299716) (lf 9731940485)) (node (lf 93091568025198314593337364) (lf 8855392004271011168284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406084) (lf 963886876946251860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541480) (lf 138004279394384) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 954862087049461892) (lf 1008905283517022260) (lf 1153040263003439142) (lf 954862087049461892)) (node (lf 2056381) (lf 9298113863140357341214) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 891797947766325260) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 747672310303211528) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552459926) (lf 16912769148) (lf 1099005860212703312) (lf 999903581552459926)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 7969669057857863204878) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 7305739397988488773654) (lf 1543626759)) (node (lf 1062944631225090188) (lf 6420241642551826022428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129755929673868) (lf 8855401025763917086774) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727060930667) (lf 1107976778201088038) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96216999387275) (lf 107212853723164) (lf 15972810832) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 1134992876461064220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 138553498501216) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101521842143284) (lf 1071984265065775208) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118209782210711) (lf 13087719478) (lf 1153055657374416952) (lf 118209782210711)) (node (lf 8389140541) (lf 6715398563727063498796) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 10403037198) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 7969885227341442498568) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 85771571675164) (lf 1153056759033544792) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 8855401021365870575662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1098963531296833558) (lf 7315726437) (lf 7315726437)) (node (lf 3178821) (lf 882783597659455502) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 108861583835156) (lf 548883)) (node (lf 15503646887) (lf 11678122030) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 7379562419573154644020) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 15570526312) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499207) (lf 95668451541038) (lf 129753378816036) (lf 110510650499207)) (node (lf 1071961176664260750) (lf 7896017197248293535772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 954868682575216704) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 138001863278660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 900814494413422636) (lf 135255903092846) (lf 1543675923)) (node (lf 135801968320663) (lf 98966650126366) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1130511267736879112) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259798) (lf 666607517010395144) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 237595) (lf 109962102554696) (lf 1153052359644790852) (lf 237595)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130538755930636302) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 9003074032256896827400) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 1153029266679037972) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 1008916277358231624) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147973) (lf 954862085505450036) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130504672546062372) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 1597584) (lf 108863999754296) (lf 24740957888523)) (node (lf 16308936883) (lf 8855301932278463594524) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 117661166649416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211025) (lf 1130522267014070342) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 13087653934) (lf 882796791798988838) (lf 46732801187861)) (node (lf 105565532897460) (lf 105563719991326) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 698139315498287116) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 118756383326216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990895282651873428) (lf 1135024764781297750) (lf 1153051260267364422) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 137998642053140) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326245) (lf 738667310071709708) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3195253) (lf 101165136543766) (lf 10000375941)) (node (lf 3020251173) (lf 6346391615862070296604) (lf 3020251173) (lf 3020251173)) (node (lf 614411) (lf 8855301946572114755638) (lf 614411) (lf 614411)) (node (lf 132506789388489) (lf 1130512369261789222) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 954848888547205148) (lf 17181474884) (lf 95118293049477)) (node (lf 134702322573461) (lf 8265105201110486532124) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 138552693194836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896979) (lf 134150821412944) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080563219) (lf 12080144436) (lf 882806687403638840) (lf 2080563219)) (node (lf 2056383) (lf 9298122870339612098590) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 972862741059141644) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 828737103596027912) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 303139) (lf 1032259) (lf 1099008059235991632) (lf 303139)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 107761669537806) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 882787995705966614) (lf 4764917767)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 6376005703) (lf 123157516910646) (lf 6376005703) (lf 6376005703)) (node (lf 13429788193594314408036) (lf 882806692436803640) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 127557845188696) (lf 96217938911371)) (node (lf 65424767508519) (lf 7822194193255813709854) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 16107159664) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461525) (lf 1108013062084804712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386419851410) (lf 954868679756505152) (lf 8560181070686570725444) (lf 963870386419851410)) (node (lf 4094009373) (lf 8855220876281263800364) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 9002902895471056437256) (lf 3178761) (lf 3178761))) (node (node (lf 15369347237) (lf 900806796556959774) (lf 1153055660595642472) (lf 15369347237)) (node (lf 127008023060679) (lf 8855446057362144362542) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 16845668388) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 1153030365788028942) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 129752305074196) (lf 1204357)) (node (lf 127005338427527) (lf 98965711208500) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 8855301945472603127860) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 15973179502) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 105564056191040) (lf 17181212708) (lf 13490004101)) (node (lf 7583686701) (lf 810733703289798684) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 963875881829974080) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 1130531062973005892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 13087637548) (lf 17181884534) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 137997836746760) (lf 5973385289) (lf 5973385289)) (node (lf 135805122822326) (lf 6124994647185017716744) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302683) (lf 14228414548) (lf 1071965570347958342) (lf 1302683)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 53332690018385) (lf 10403086356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 1153056753664835592) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 1153030366190682132) (lf 2483101701)) (node (lf 127555698213000) (lf 109960827486280) (lf 127555698213000) (lf 127555698213000)) (node (lf 128106595147913) (lf 963869284760207412) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1130522264732368932) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988891270258692) (lf 10939924606) (lf 129754720993336) (lf 1206988891270258692)) (node (lf 8929043885775664726162) (lf 7896107269240841109532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 131954818023496) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161873) (lf 1071965573368102982) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283283) (lf 107214061682734) (lf 1153030367398641702) (lf 117110136283283)) (node (lf 516147) (lf 7896107270340352737310) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 16845471756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 134149546344456) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 1044953867785797712) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 7379517380278345973806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1071941933398343700) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 1062926485121794060) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3162487) (lf 118757322850326) (lf 13221666949)) (node (lf 7315234853) (lf 7379409283991684235292) (lf 7315234853) (lf 7315234853)) (node (lf 13624713357) (lf 7896107283534492270646) (lf 13624713357) (lf 13624713357)) (node (lf 1080992019110461640) (lf 1130522264866586662) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6346382602072256233604) (lf 1080953531236483100) (lf 129755660517446) (lf 6346382602072256233604)) (node (lf 134702591025317) (lf 963856090620674076) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 131955757547606) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 17181925456) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 98964502765620) (lf 972878680488017976) (lf 5838921751)) (node (lf 1400987) (lf 1008893186406088734) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 138551552360572) (lf 140753863868496) (lf 1351843)) (node (lf 11953940559313576148996) (lf 9298059828740921819182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 137998776270870) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 127552879132686) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 1062931982679932950) (lf 11208302727)) (node (lf 7449468967) (lf 6715398554930970476572) (lf 7449468967) (lf 7449468967)) (node (lf 7449698319) (lf 138550679928886) (lf 7449698319) (lf 7449698319)) (node (lf 15906726061) (lf 138001057972280) (lf 15906726061) (lf 15906726061))) (node (node (lf 783705509597364358) (lf 1080953531370700830) (lf 135254426697816) (lf 783705509597364358)) (node (lf 93694038668630720082395158) (lf 9297933719155262193694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 698136016694919176) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1130537662727225452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825393685) (lf 12885450816) (lf 972885277557784644) (lf 3825393685)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 891797947900542990) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 1062924286098538504) (lf 3326217) (lf 3326217))) (node (node (lf 125906229502117) (lf 819749699845537836) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 131953073193006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 16845832248) (lf 7852564517) (lf 7852564517)) (node (lf 3457359) (lf 8781623034677966864398) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 17181081620) (lf 1204359)) (node (lf 15637733541) (lf 100065222836278) (lf 15637733541) (lf 15637733541)) (node (lf 48933166948361) (lf 8265042163909842763828) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 16510050422) (lf 7986798663) (lf 7986798663))) (node (node (lf 80396297311661228071944203) (lf 116557896908867) (lf 11140726822) (lf 80396297311661228071944203)) (node (lf 167133283991596) (lf 8264961085922410414108) (lf 167133283991596) (lf 167133283991596)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268718) (lf 1098986071620747332) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1946329107) (lf 864786796906020910) (lf 9002902910864219226148) (lf 1946329107)) (node (lf 35737953558581) (lf 100066161770526) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1130533257969762312) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 8707538817509052563464) (lf 2072827) (lf 2072827))) (node (node (lf 33537050976269) (lf 1135023662652096579) (lf 8560262136579375169606) (lf 33537050976269)) (node (lf 12953575607) (lf 954857687458938924) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1130494775867523092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 107761535320076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 140747421122580) (lf 4630618117)) (node (lf 3154468875) (lf 116557897252948) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906121) (lf 9298239976024551850036) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551800420) (lf 1071946881670430756) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10537246859) (lf 878296495806578716) (lf 108864805060676) (lf 10537246859)) (node (lf 64325255864341) (lf 9298059818845317169180) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 13422805064) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363561) (lf 1130538759688732742) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283269) (lf 954862087988478004) (lf 1107976775717748774) (lf 117110136283269)) (node (lf 1564861) (lf 9298059819944828796958) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 7969732104954111623176) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014031999119) (lf 16107044931) (lf 1108004263508508752) (lf 105014031999119)) (node (lf 140750441906360) (lf 100067235512366) (lf 140750441906360) (lf 140750441906360)) (node (lf 843843) (lf 10403102742) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 9003056020057410568204) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3342711) (lf 134150485868566) (lf 1006706695)) (node (lf 130304812884133) (lf 8855148809891132719132) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906414733) (lf 900819989488533558) (lf 15906414733) (lf 15906414733)) (node (lf 16040943819) (lf 1071947981182058534) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080497671) (lf 13087506460) (lf 17181491270) (lf 2080497671)) (node (lf 9002857885867424759972) (lf 9298239962830412316700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 14362329174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415221) (lf 1071975468972752984) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532435) (lf 954863187500105782) (lf 9076770962947600744504) (lf 118208171532435)) (node (lf 1548349) (lf 138549069316126) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1107970729880502284) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 8781532959386884407304) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 954848892573876252) (lf 9076843038133824847960) (lf 1351717)) (node (lf 15369576645) (lf 116559910174766) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 1130531059885998102) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 135249460641806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 1153049058022850582) (lf 13355835527)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223433) (lf 8265042170506912530496) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091565) (lf 1071957876786708536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 134155988795496) (lf 79724190736521)) (node (lf 101717107957911) (lf 95668115193886) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 16845438984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 1130538762373087342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5973155863) (lf 105561572532288) (lf 1098986069003206724) (lf 5973155863)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 972862741193359374) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 140746615816200) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912193109418018) (lf 1080958478233501740) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 1135002772065714222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 13288128539) (lf 15638241477) (lf 15638241477)) (node (lf 3244369) (lf 1153052356020912142) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 91269397528596) (lf 548869)) (node (lf 11745419399) (lf 900815592649981998) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 14496235547) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 94568939913260) (lf 11006509092) (lf 1122313)) (node (lf 855780147877691534) (lf 6715425576528734748700) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 891820488761327684) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731948680) (lf 864785697394393132) (lf 135255768875116) (lf 9731948680)) (node (lf 135802102669479) (lf 7896017198347805163550) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056277933637652) (lf 13422362691) (lf 1153040265016705092) (lf 1261056277933637652)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 1130534357884059662) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 8707908112678497615880) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3514795) (lf 882786896194338836) (lf 1597579)) (node (lf 15637880997) (lf 105562780975168) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 8265096207105371308084) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 747687708499165220) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 131954482741360) (lf 135251071254566) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 7822284264148849655836) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 1135012667670364224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211053) (lf 108862053679174) (lf 7584211053) (lf 7584211053))) (node (node (lf 5704425477) (lf 1080971124630487086) (lf 1153049058962374692) (lf 5704425477)) (node (lf 12416639157) (lf 7896071241543333707806) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687688) (lf 1130538755527983112) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675216444) (lf 107761266884616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85837127663780156267462668) (lf 14362632278) (lf 8707908146763358076998) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1008900882987483180) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 891797948303196180) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227941) (lf 135249326424076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 1153051256911921172) (lf 10000343173)) (node (lf 15772016811) (lf 16912613500) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258696) (lf 7822284278442500816950) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789404873) (lf 882796796832153638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293082253) (lf 878307490923020316) (lf 130855037943876) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 116558702215196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 123159530176596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663525096) (lf 138004547862608) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7822230220957683957892) (lf 1080962877555081268) (lf 8707908129171172032550) (lf 7822230220957683957892)) (node (lf 1564851) (lf 954849990877544478) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1130512367516958732) (lf 1826971) (lf 1826971)) (node (lf 141304157569248) (lf 8707610875103090622472) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 999903581552459918) (lf 16912449603) (lf 1108013059601662032) (lf 999903581552459918)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1130494776001740822) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9076473702282449567758) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 828744800177422358) (lf 2617368583)) (node (lf 1062952877763674252) (lf 7379472334386467536924) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137682572) (lf 117659958689846) (lf 129757137682572) (lf 129757137682572)) (node (lf 68726792478765) (lf 1130538757541249062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365063) (lf 810737553727979550) (lf 16375513168) (lf 87420906365063)) (node (lf 1499191) (lf 6641602572536254922782) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 15033417824) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576213) (lf 1130534363923857512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 1135007172595253302) (lf 1153056756886061112) (lf 118209782145159)) (node (lf 4094074925) (lf 7379481350381815316524) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 16845488142) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 8560181037701221892104) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 774706006990356510) (lf 8781713156148537688168) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1130537656955863062) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 1153029266276384782) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 9932767252) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 95667176325166) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745223) (lf 7822284277342989189172) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 16846225512) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 107214061830190) (lf 130852890460196) (lf 13490004103)) (node (lf 1071961176664227982) (lf 8264952078723155656732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 8265105220901695832128) (lf 16309199059) (lf 16309199059)) (node (lf 7584210991) (lf 972885282054144068) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 17181818990) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 891797947497889800) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259766) (lf 7969660047360073564168) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253979) (lf 109964250038344) (lf 972886377069412422) (lf 253979)) (node (lf 8523358271) (lf 9298023798844391161900) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 698140415546802196) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 1153051256106614792) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3260771) (lf 891794095449096212) (lf 1089541)) (node (lf 127555698213028) (lf 1080973871396290632) (lf 127555698213028) (lf 127555698213028)) (node (lf 110514274869385) (lf 8855401024664405458996) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 882795697320525860) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094170578948) (lf 138549405024380) (lf 12348686392) (lf 1206980094170578948)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 123158724870216) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722695761) (lf 1044943975603830854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371454885892) (lf 1135002774548742190) (lf 1153029267886997542) (lf 83418980840616371454885892)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1130484879725854732) (lf 761931) (lf 761931)) (node (lf 9445872513900345131228) (lf 127552476479496) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282651873420) (lf 117660831432790) (lf 1153052359779008582) (lf 990895282651873420)) (node (lf 141300197744825) (lf 11543756844) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 972862741596012564) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162407) (lf 9002749775282748817420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3228021) (lf 107762206408726) (lf 11074117765)) (node (lf 7315234859) (lf 6641539521041959993372) (lf 7315234859) (lf 7315234859)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 16175145189) (lf 91269867634726) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 13288210502) (lf 10537246853)) (node (lf 103916265447573) (lf 8855401011470265925660) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 14228111444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 138005084799056) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 1135006073083625524) (lf 1153029269094957112) (lf 2080563207)) (node (lf 1466539) (lf 963857190132301854) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1130522263121756172) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 7969822176946659196936) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 319523) (lf 1597566) (lf 140753326932048) (lf 319523)) (node (lf 1613893) (lf 864786794422992942) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 108861181181966) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 7969885235038023893014) (lf 4765048839)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 7449747527) (lf 1008906380545622070) (lf 7449747527) (lf 7449747527)) (node (lf 13429734148749317144620) (lf 1130511270958104632) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96217938911367) (lf 954852741804097566) (lf 129756868477016) (lf 96217938911367)) (node (lf 65424767508503) (lf 8264916051025648255006) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 16912466044) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 1130538761970434152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870385950048390) (lf 963875879145463872) (lf 9002902928456405270596) (lf 963870385950048390)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1130494775464869902) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 1153030365385375752) (lf 3211529) (lf 3211529))) (node (node (lf 12148056197) (lf 10604380190) (lf 1153056760107286632) (lf 12148056197)) (node (lf 118210990497927) (lf 123156980039726) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 11141341222) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 972855590743834638) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 130851816718356) (lf 1335429)) (node (lf 8486322024707295297670) (lf 864791193677463606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 16846274670) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490069641) (lf 105562780491840) (lf 101166210285606) (lf 13490069641)) (node (lf 7583834159) (lf 7084369465202851627036) (lf 7583834159) (lf 7583834159)) (node (lf 16309182611) (lf 123158187999296) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268774) (lf 1130533261996294212) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 1153029267752779812) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 7896026205547059920926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 1130522262853320712) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 7305586267904576503816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269907) (lf 14227767363) (lf 1098987168514834502) (lf 1269907)) (node (lf 4228243487) (lf 900814491930394668) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 16845537300) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359007) (lf 81373255860236) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 1062930883168305172) (lf 4630585349)) (node (lf 127555698196616) (lf 1080980468466057300) (lf 127555698196616) (lf 127555698196616)) (node (lf 128107668906181) (lf 123157382692916) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1044925283906158628) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 13087408254) (lf 130854232637496) (lf 86321394720907)) (node (lf 1482805) (lf 8265042150715703230492) (lf 1482805) (lf 1482805)) (node (lf 134705007239381) (lf 9298239987019668127816) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510992464) (lf 1130534361642156102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516339626117) (lf 819754099167117364) (lf 972868784883367974) (lf 99516339626117)) (node (lf 516123) (lf 8265042151815214858270) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 135249057988616) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960965571011592206) (lf 1135030262339436640) (lf 1062968266563715152) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 7896026214343152943150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827459) (lf 1130534358286712852) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 1098955282677628940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3211639) (lf 127553416003606) (lf 13221798021)) (node (lf 7315234829) (lf 7822131141761518780444) (lf 7315234829) (lf 7315234829)) (node (lf 15906463885) (lf 8265042165009354391606) (lf 15906463885) (lf 15906463885)) (node (lf 7449976939) (lf 1044926383417786406) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 130855172161606) (lf 1171471)) (node (lf 134702591025301) (lf 123155772080156) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 9298239994716249522262) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 1044953871208480856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327059) (lf 864791188308672547) (lf 1062950674377605176) (lf 30238650327059)) (node (lf 2056363) (lf 131951999451166) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 783712106733486108) (lf 140753998102608) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 900815591442022446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 972862741730230294) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 1098960780235767830) (lf 13355786375)) (node (lf 7449468943) (lf 7084333436405832597532) (lf 7449468943) (lf 7449468943)) (node (lf 7449665551) (lf 12214845494) (lf 7449665551) (lf 7449665551)) (node (lf 16175177957) (lf 972878684984377400) (lf 16175177957) (lf 16175177957))) (node (node (lf 783713206245908618) (lf 10603487262) (lf 17181638744) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 774706005782396958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 1130481580922486792) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 1099009161364930670) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972877333) (lf 13087801408) (lf 1044942872669454404) (lf 5972877333)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1130512367651176462) (lf 1826911) (lf 1826911)) (node (lf 3522827) (lf 1071931485487497224) (lf 3522827) (lf 3522827))) (node (node (lf 8412526040113556504708) (lf 864785696119324716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1080959576537169966) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 13153894427) (lf 6778560549) (lf 6778560549)) (node (lf 3539279) (lf 9076770939857856561166) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 8707601874500905631764) (lf 1335431)) (node (lf 12416508041) (lf 954868683783176256) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 16509788278) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 117657408553027) (lf 118758396592166) (lf 9597722763)) (node (lf 167133284139054) (lf 100066027552796) (lf 167133284139054) (lf 167133284139054)) (node (lf 48933972254741) (lf 9298239982621621616704) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436235950) (lf 1130537660042870852) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29139004465171) (lf 900815593925050414) (lf 1153030367264423972) (lf 29139004465171)) (node (lf 3825655861) (lf 9297978755151535980574) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 1071941932593037320) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 1153003977105915912) (lf 2056435) (lf 2056435))) (node (node (lf 51129237020685) (lf 1135023667417153620) (lf 8707836089169320017990) (lf 51129237020685)) (node (lf 12953575599) (lf 8855401020266358947884) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 828747553519894548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490079) (lf 108861046964236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 9002983966861419020308) (lf 2483200005)) (node (lf 11745468587) (lf 14362476630) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 1080962875072053300) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040712) (lf 1130534359360454692) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11610988683) (lf 783715955829489692) (lf 13153992772) (lf 11610988683)) (node (lf 64324987297813) (lf 900805695837372444) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1135017065716875336) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 118757658394704) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 810733704834072708) (lf 954862082686738484) (lf 140748629082150) (lf 810733704834072708)) (node (lf 1548467) (lf 7896161313535881281566) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 828747552983023628) (lf 1810587) (lf 1810587)) (node (lf 141304224686305) (lf 8707601867903835865096) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 122606218043535) (lf 16107724912) (lf 140751984590928) (lf 122606218043535)) (node (lf 565315) (lf 819750798149206062) (lf 565315) (lf 565315)) (node (lf 942187) (lf 10067337238) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 1153049057351761932) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 135249997512726) (lf 1543577607)) (node (lf 130303739076749) (lf 86871887822876) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611341) (lf 7896161326730020814902) (lf 15906611341) (lf 15906611341)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 1134996726765027356) (lf 14496235600) (lf 3154370575)) (node (lf 9002857885867424759956) (lf 1080949680932519964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1135024762298269782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 1130534362850115672) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 954863182198366262) (lf 1153040264211398712) (lf 118209782145171)) (node (lf 4362575925) (lf 10604232734) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1130538755796418572) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 9002893888271801679880) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418740527108) (lf 1080949682140479516) (lf 1153049062452035672) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 9298113871936450363438) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 1130533258909286422) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 17181032462) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 1335363) (lf 91270471270436) (lf 11208417415)) (node (lf 131403384971407) (lf 8855220867485170778140) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 8855337980866691924032) (lf 7583965257) (lf 7583965257)) (node (lf 16175177901) (lf 1130534360702631992) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724123619464) (lf 1135014319085289502) (lf 135255500439656) (lf 79724123619464)) (node (lf 135802102669491) (lf 783713205037154334) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 738675560167014408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 140754334629998) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 963880284506996808) (lf 1107993268392165444) (lf 3825377289)) (node (lf 16980091061) (lf 98967589650476) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 8560262102494514708488) (lf 3162383) (lf 3162383))) (node (node (lf 10847144907794593103878) (lf 11543904300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 7084369478396991160372) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 13288824902) (lf 15638241445) (lf 15638241445)) (node (lf 3293521) (lf 82473304375316) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 101165002326036) (lf 90119)) (node (lf 15503581351) (lf 963865987433283630) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 9297978767246163886132) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 14496784472) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989884648439812) (lf 94567664214060) (lf 118758262374436) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 7084360458003596869660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 116561118134336) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999))) (node (node (lf 9731932296) (lf 864785690951942188) (lf 17181802604) (lf 9731932296)) (node (lf 135802102669463) (lf 8264952079822667284510) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1130504670667014152) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 8707502788712033533960) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933637640) (lf 13423370312) (lf 9076843027138708570180) (lf 1261056277933637640)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 1098963530759962638) (lf 778271) (lf 778271)) (node (lf 3490073) (lf 1153049057083326472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3539297) (lf 7969876226739257507860) (lf 1335443)) (node (lf 15637717129) (lf 954873081829687368) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527523827993837576) (lf 116560312827956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 1130494776941264932) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 1335440) (lf 17181229094) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 7896071240443822080028) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 138001997496390) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 11678277678) (lf 1153052357497307172) (lf 5704687637)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 123159866671304) (lf 140747891343368) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050138345532) (lf 108860778528776) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 846763051944411276) (lf 14362001475) (lf 9076843028238220197958) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 131952938975276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 1130512368053829652) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 17181016076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 90170020102166) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1179774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 7896071254737473241142) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145191) (lf 1130511269750145062) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537279629) (lf 900827138327379996) (lf 134153572876356) (lf 10537279629)) (node (lf 101716973740197) (lf 9298113862040845713436) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 131955623329876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 130852286480464) (lf 1990771) (lf 1990771))) (node (node (lf 954862087519248516) (lf 12080021539) (lf 1153049059096592422) (lf 954862087519248516)) (node (lf 1564843) (lf 8855401012569777553438) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 85221547048972) (lf 1728715) (lf 1728715)) (node (lf 141304157569216) (lf 1153012773199069192) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 8191210140077751713934) (lf 16913031292) (lf 140753058463824) (lf 8191210140077751713934)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1130504671606538262) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 90169483231246) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 9076626829067826954262) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970471896088716) (lf 9298122883533751631926) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727060930661) (lf 140748629696550) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96216999387271) (lf 864780749256523806) (lf 16509747280) (lf 96216999387271)) (node (lf 31339772796967) (lf 7084324430306089467934) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1135030259856408672) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 1099005862830047336) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 100066497904694) (lf 891820483728162884) (lf 819742003734659206)) (node (lf 4094074909) (lf 7895990184446622285868) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 738675560569667598) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 8707754990291166740488) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 783713206245113886) (lf 9003074085033454960744) (lf 12148121765)) (node (lf 5839069255) (lf 9298122879135705120814) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 1130538756467507222) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 7969885230639977381902) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 118757188632596) (lf 1106053)) (node (lf 100617059360903) (lf 954862086713409588) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 7896071253637961613364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 15838961772) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 98965710725172) (lf 134151425392676) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 117660629778496) (lf 14295916691) (lf 14295916691)) (node (lf 8523735087) (lf 1130522266879852612) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 11544059948) (lf 135256305746036) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 810734802801426462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1130512367248523272) (lf 5973401673) (lf 5973401673)) (node (lf 135805928128694) (lf 1153002877594271752) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 221195) (lf 963886874261880899) (lf 1044943972181082182) (lf 221195)) (node (lf 4228309039) (lf 7822320301741961707564) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 1130485979774369812) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 1153052355618258952) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3342691) (lf 7969885233938512265236) (lf 872488965)) (node (lf 127554490237064) (lf 13422952520) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906183) (lf 117659824472116) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 891802896575283236) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206988890263601156) (lf 138548129792067) (lf 118759604551736) (lf 1206988890263601156)) (node (lf 16308953267) (lf 9298023790048298139676) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 9298167929425630068808) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194665) (lf 1130531063107223622) (lf 7584194665) (lf 7584194665))) (node (node (lf 99516339626131) (lf 1135014320159031342) (lf 891803991053746214) (lf 99516339626131)) (node (lf 499739) (lf 864777998329970718) (lf 499739) (lf 499739)) (node (lf 761883) (lf 698140415009931276) (lf 761883) (lf 761883)) (node (lf 9445872513900345000124) (lf 129751499767816) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 1153055658313941062) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 98967723868206) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 1044920335634071572) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211559) (lf 8707754992490189996044) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 108861718052886) (lf 13221601413)) (node (lf 59926403964941) (lf 6715326497336932417564) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663115) (lf 9298023804341949300790) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 137999850012710) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988677) (lf 963856087936163868) (lf 118760544075846) (lf 11610988677)) (node (lf 134702859493557) (lf 117658213859356) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 1135023662786642004) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 135250333057104) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 1135006070465912884) (lf 7969885253729721565240) (lf 3691241495)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1044920335097200652) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 1153022668803866632) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 352291) (lf 138549404876924) (lf 1108016358136594512) (lf 352291)) (node (lf 11953940565910847266882) (lf 8855337970971087274030) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 9530114062) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1153030366324899862) (lf 9597689991)) (node (lf 4228243495) (lf 9297933718055750565916) (lf 4228243495) (lf 4228243495)) (node (lf 5436399631) (lf 131953610063926) (lf 5436399631) (lf 5436399631)) (node (lf 16175177963) (lf 1130512370469748792) (lf 16175177963) (lf 16175177963))) (node (node (lf 6420178585566483398790) (lf 954849988058832926) (lf 130856380121176) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 8855211861385427648542) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441649815) (lf 698134917183275016) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 140753058881640) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851398) (lf 1080969474624847936) (lf 9076689904751377694788) (lf 963870386419851398)) (node (lf 8389107741) (lf 9297942734051098345516) (lf 8389107741) (lf 8389107741)) (node (lf 2072797) (lf 882790748645785614) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 972852292208951304) (lf 3227913) (lf 3227913))) (node (node (lf 15369412773) (lf 86871083302942) (lf 1153052362329145452) (lf 15369412773)) (node (lf 127007083520135) (lf 9298167915131978907694) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 16845684774) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 1062927584633421838) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 134150351650836) (lf 1597573)) (node (lf 12416508069) (lf 954863186225037366) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 9298023803242437673012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 16846323828) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 107215269789760) (lf 107763280150566) (lf 900799099506311300)) (node (lf 7583834157) (lf 7379517370382741323804) (lf 7583834157) (lf 7583834157)) (node (lf 8929188018558074372242) (lf 9298167925027583557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 1071964473856475204) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 94568939765804) (lf 7969885242734605287460) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 1044920334828765192) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 675614716265152520) (lf 1024123) (lf 1024123))) (node (node (lf 1269899) (lf 14228676692) (lf 1107994367903793222) (lf 1269899)) (node (lf 8523341871) (lf 116559775957036) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 1130493676355878932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 90169349013516) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1098959680724140052) (lf 1409392645)) (node (lf 1400875) (lf 14228258900) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1008905281033994292) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 734173611149213724) (lf 135252279214136) (lf 95117487743115)) (node (lf 31339638464533) (lf 8855337961075482624028) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237781) (lf 1080973870188331080) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107241) (lf 1130537660177088582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 864790088797028387) (lf 1062940778772955174) (lf 117108525670533)) (node (lf 1007679) (lf 8855337962174994251806) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 1130493675819008012) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 17180983304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 123156242088032) (lf 1071975465952673872) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 8264961095818015064110) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 1130537656821645332) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 1153040261258608652) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 129752439291926) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 7895918118056491204636) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 8855337975369133785142) (lf 15906611397) (lf 15906611397)) (node (lf 16040960235) (lf 1130531060959739942) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 10940022812) (lf 134153707094086) (lf 25840603750411)) (node (lf 134702322458773) (lf 1008892086894460956) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 1080981566769725526) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 864791194952532022) (lf 1071957873766563896) (lf 47832447049751)) (node (lf 2056347) (lf 9298239963929923944478) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 1098963530625744908) (lf 8389402717) (lf 8389402717)) (node (lf 3219847) (lf 8560172030501967134728) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 810733704497758236) (lf 8707908156658962727000) (lf 1400995)) (node (lf 11953940565910645915652) (lf 7896161322331974303790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 1130522263792844822) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 130851414065166) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 140747555340310) (lf 10134610055)) (node (lf 25841409253391) (lf 7822203199355556839452) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 1135007170112225334) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057823917) (lf 1130522266074546232) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783713206245908614) (lf 10940039198) (lf 129757942218856) (lf 783713206245908614)) (node (lf 93696104703966975552176150) (lf 8264925058224903012382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804653068439) (lf 698139315229851656) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135041812513849524) (lf 1130537662861443182) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 3825393673) (lf 1135012667535679552) (lf 1062957271447371844) (lf 3825393673)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 85221681266702) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 1098953083654373384) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 900814493138354220) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 138550143057966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 13154607172) (lf 15906709733) (lf 15906709733)) (node (lf 3178833) (lf 1153040261392826382) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 747678907372978196) (lf 1597575)) (node (lf 15637880999) (lf 1080969473349779520) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 9298059832039456702516) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 16846340214) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 131951059927075) (lf 127554489745446) (lf 11476770955)) (node (lf 167133284139052) (lf 9297978754052024352796) (lf 167133284139052) (lf 167133284139052)) (node (lf 64327403610133) (lf 1080969472141819968) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 1107993270875504708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1946329093) (lf 900827139535339566) (lf 1153040262869221412) (lf 1946329093)) (node (lf 4362543159) (lf 819742002056183838) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638600) (lf 1130534357481406472) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056427) (lf 90169080578056) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 116559172321364) (lf 8781623065464292442182) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 1130504671472320532) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522847) (lf 9395896332) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 11611234443) (lf 15033565280) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 138550545711156) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1621353597059760200) (lf 1130537657895387172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 118760409858116) (lf 86321394720901)) (node (lf 93089501971846011145191444) (lf 7896161312436369653788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 117661971955796) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 138003205521488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954848892909928580) (lf 963869287243235380) (lf 8781623047872106397734) (lf 954848892909928580)) (node (lf 1548459) (lf 8855392005370522796062) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130504670935449612) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 1153011673687425032) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 855771350710796430) (lf 1135039058432458864) (lf 1062977062656868432) (lf 855771350710796430)) (node (lf 581699) (lf 7379562416274619760686) (lf 581699) (lf 581699)) (node (lf 942147) (lf 16845553686) (lf 942147) (lf 942147)) (node (lf 3277107) (lf 82472901722126) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 17181098006) (lf 2617319431)) (node (lf 846771849111306380) (lf 9297870667660967264284) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129757137682628) (lf 116560447045686) (lf 129757137682628) (lf 129757137682628)) (node (lf 9224444023324234301610) (lf 1098969578946330662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 1135014318951071772) (lf 15570108496) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 138548935098396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 131956428636256) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724936101522781667380) (lf 1130538760896692312) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615985488007) (lf 12215148598) (lf 1153049060304551992) (lf 100615985488007)) (node (lf 4362575917) (lf 1134993975972691998) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 698140415144149006) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 1153029265873731592) (lf 3416479) (lf 3416479))) (node (node (lf 10773348927599370608674) (lf 10470162460) (lf 1153052360986968152) (lf 10773348927599370608674)) (node (lf 15369674949) (lf 954858786970566702) (lf 15369674949) (lf 15369674949)) (node (lf 8929278100447367282850) (lf 1071941933532561430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 7969741115451901263886) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 107212853870620) (lf 101166076067876) (lf 13355901063)) (node (lf 105015105872015) (lf 95667980976156) (lf 105015105872015) (lf 105015105872015)) (node (lf 7584096337) (lf 109964048269376) (lf 7584096337) (lf 7584096337)) (node (lf 16980484325) (lf 1130537659237564472) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724123619464) (lf 89620801896478) (lf 17181769832) (lf 79724123619464)) (node (lf 105015777091735) (lf 7084360459103108497438) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1130493675550572552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 1130538762775740532) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 1080973874818842696) (lf 140750642348100) (lf 5972860937)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 1130531059349127182) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 8707836055084459556872) (lf 3178773) (lf 3178773))) (node (node (lf 10847144912192639614982) (lf 1135001673762045996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 7896026217641687826484) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 16845946950) (lf 16443613413) (lf 16443613413)) (node (lf 3342675) (lf 675621313334919188) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 548875) (lf 3359063) (lf 107762072190996) (lf 548875)) (node (lf 12282290311) (lf 1080959577745129518) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 819754096684089396) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 16846094424) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731907719) (lf 107213927612460) (lf 127554355527716) (lf 9731907719)) (node (lf 1071952929991475342) (lf 7822230220953321111580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438002440724053245970) (lf 9298113881832055013440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8523751535) (lf 107762542051396) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 878307491996762156) (lf 134156391448686) (lf 1204243)) (node (lf 100617327796375) (lf 8855247890182446678046) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 882790748243132424) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 81372987424776) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1261056277933621256) (lf 1135017070347386952) (lf 1153049061109858372) (lf 1261056277933621256)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1107970730014720014) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 8781713103371979554824) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3162467) (lf 9002893894868871446548) (lf 1597587)) (node (lf 15637880969) (lf 963880281084444744) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125765) (lf 9298113875234985246772) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1179715) (lf 107764488110136) (lf 1155085)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 116561655005256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 972886381565771846) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465157) (lf 11677491246) (lf 1153022670817132582) (lf 29139004465157)) (node (lf 12953526453) (lf 8855301933377975222302) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 9127460872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990878240020267148) (lf 14362894422) (lf 1153049061244076102) (lf 990878240020267148)) (node (lf 1581121) (lf 9298239971626505338924) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 85222083919892) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 7305649320498383061004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 91269531746326) (lf 13221568645)) (node (lf 1417261) (lf 138548129808508) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 891803996086911014) (lf 15638257865) (lf 15638257865))) (node (node (lf 11611021453) (lf 954852741669879836) (lf 135253084520516) (lf 11611021453)) (node (lf 101716973740181) (lf 954848891365916700) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1080980467258097748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 138004682096720) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 12080930868) (lf 1153052357631524902) (lf 1237015)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 137998105182220) (lf 2056403) (lf 2056403)) (node (lf 141304157438144) (lf 7305739390291907379208) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1335331) (lf 1335422) (lf 1071986461069115472) (lf 1335331)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 882790749182656534) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 91268994875406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3441021) (lf 1153022669743390742) (lf 2617434119)) (node (lf 1062952877763625100) (lf 8264916049926136627228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137633420) (lf 963870384271835190) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 864777994370547742) (lf 2097232) (lf 96217938927759)) (node (lf 31339772698647) (lf 7379472335485979164702) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 138554572243056) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706483601589) (lf 1130537662458789992) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963857191810515078) (lf 100064014393398) (lf 7969885260326791331908) (lf 963857191810515078)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 1810645) (lf 1130493675953225742) (lf 1810645) (lf 1810645)) (node (lf 3383707) (lf 8781541966586139164680) (lf 3383707) (lf 3383707))) (node (node (lf 11611185285) (lf 864777999537930270) (lf 1153052362060709992) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 963865986225324078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 11007123492) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 9076689875064563744782) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 127553281785876) (lf 1138821)) (node (lf 127005875364007) (lf 12080775220) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 16846258284) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 100065222352950) (lf 135250937036836) (lf 110510650499205)) (node (lf 4362461229) (lf 9297969746852769595420) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 9298122889031309770816) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 1044942876092203076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 11543273516) (lf 17181868148) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 85221278613512) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 82472499068936) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286299) (lf 1008922875703066708) (lf 1062958370958999622) (lf 1286299)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 9932333076) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 1153055654153191432) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 1044936279761125512) (lf 1135017066924834888) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502125705) (lf 9298122882434240004148) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1130512369127571492) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 138551552508028) (lf 127555697705016) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 864776898818342940) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 1008916276150272072) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584194641) (lf 1130533262130511942) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108525670547) (lf 95668451393582) (lf 7969885243834116915238) (lf 117108525670547)) (node (lf 1007677) (lf 7822320294045380313118) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 10403020812) (lf 778323) (lf 778323)) (node (lf 9445872513899808129212) (lf 130851011411976) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302559) (lf 15033172035) (lf 1153056757825585222) (lf 1302559)) (node (lf 106115624304824) (lf 7084369475098456277038) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 1130531059751780372) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 9002902897670079692812) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3342709) (lf 10066984982) (lf 11074183301)) (node (lf 3020201997) (lf 7084261378811794538524) (lf 3020201997) (lf 3020201997)) (node (lf 15906463941) (lf 864791192469504054) (lf 15906463941) (lf 15906463941)) (node (lf 16175145161) (lf 972868789379727398) (lf 16175145161) (lf 16175145161))) (node (node (lf 11611119757) (lf 1008895937198424092) (lf 127556637229126) (lf 11611119757)) (node (lf 101716973625493) (lf 9298122869240100470812) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 123159664394326) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 138005219033168) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 98966986276916) (lf 1153030368606601272) (lf 5838725143)) (node (lf 2056371) (lf 9298167906335885885470) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1130531059214909452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 7305793433487435923464) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 138546921832515) (lf 140753461166160) (lf 417827)) (node (lf 11953868501719538221060) (lf 109962840309806) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892547) (lf 85222218137622) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 118756785979406) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 972859988790345750) (lf 10134560903)) (node (lf 3154436111) (lf 774704906270769180) (lf 3154436111) (lf 3154436111)) (node (lf 7449747471) (lf 1080963974583681078) (lf 7449747471) (lf 7449747471)) (node (lf 16980484331) (lf 101165472284728) (lf 16980484331) (lf 16980484331))) (node (node (lf 711647915559436422) (lf 963857187447791646) (lf 134154915053656) (lf 711647915559436422)) (node (lf 65424633159703) (lf 94568603549726) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1130480481410842632) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 1130534364192292972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675913) (lf 12886237248) (lf 1153030369411907652) (lf 1543675913)) (node (lf 12953559221) (lf 6715425585324827770924) (lf 12953559221) (lf 12953559221)) (node (lf 1810589) (lf 1130511268139532302) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 1044909887320621064) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499013) (lf 783720902826508332) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1008901982499110958) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 12349300792) (lf 7852564549) (lf 7852564549)) (node (lf 3375433) (lf 140747018469390) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 135249863294996) (lf 1138823)) (node (lf 11208532105) (lf 12214992950) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 864790092957876276) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 16509747227) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 109960827043907) (lf 108862791794726) (lf 1006739467)) (node (lf 1369155863667130412) (lf 7896026204447548293148) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1744981) (lf 1008911878103760960) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 1130534361507938372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 810743601377476654) (lf 8707755005684329529380) (lf 1220629)) (node (lf 1515577) (lf 8855256897381701435422) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 1130531058946473992) (lf 119311441764553) (lf 119311441764553)) (node (lf 1040507) (lf 7969669054559328321544) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 1135023665269669972) (lf 140750776565830) (lf 1286173)) (node (lf 8523341855) (lf 9298113870836938735660) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 747682760227078164) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 101164465455116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 1107966880113098772) (lf 2483134469)) (node (lf 3154485291) (lf 1135023663994601556) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 1130533259848810532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940491) (lf 878288799225069596) (lf 17181376568) (lf 9731940491)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 138551887888456) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363565) (lf 1107994370387132486) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136348821) (lf 864790095440904244) (lf 1071947978161913894) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 109961766567966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 7305649318299359805448) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 16107462768) (lf 1098997064119550032) (lf 10551960982613777399822)) (node (lf 140750441922744) (lf 8855256906177794457646) (lf 140750441922744) (lf 140750441922744)) (node (lf 942183) (lf 1130538756333289492) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 8707908114877520871436) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3277175) (lf 130851950936086) (lf 1105927)) (node (lf 130303739125901) (lf 8264852999531353325596) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832672909) (lf 109963377180726) (lf 14832672909) (lf 14832672909)) (node (lf 15906726059) (lf 1130533259983028262) (lf 15906726059) (lf 15906726059))) (node (node (lf 2080497675) (lf 10469531676) (lf 135253218738246) (lf 2080497675)) (node (lf 6936804533563976614036) (lf 131951865233436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 138552827412566) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415253) (lf 1130533263338471512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488019) (lf 900827140072210486) (lf 140749837041720) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 1080950780444147742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 1130537656284774412) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 8707745983091911983112) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 900805697045331996) (lf 8781695132953935151192) (lf 1466531)) (node (lf 14295834821) (lf 8855392014166615818286) (lf 14295834821) (lf 14295834821)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 134149948997646) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8707908120375079010326) (lf 11208351879)) (node (lf 61026049777679) (lf 7895990175650529263644) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879004368910) (lf 7822320312737077985344) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980517101) (lf 1130531062167699512) (lf 16980517101) (lf 16980517101))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 130857453863016) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 8855220868584682405918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 10402988040) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 1108016360619688046) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5972877321) (lf 105564056043584) (lf 1071964470836330564) (lf 5972877321)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 794719) (lf 137998239399950) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 1107960283043332104) (lf 3195149) (lf 3195149))) (node (node (lf 10846928735012479320070) (lf 954857688666898476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486466154191170060422) (lf 11677974574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 16845930564) (lf 16443580645) (lf 16443580645)) (node (lf 3211601) (lf 1153049057485979662) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 8707691946493453205524) (lf 1204363)) (node (lf 15637733513) (lf 12886081600) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852041) (lf 900818889976905780) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 2097307) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 131952335257712) (lf 129753513033766) (lf 13624254603)) (node (lf 1466419) (lf 819740902544556060) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 138551351017536) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 1008901984982138926) (lf 8707908128071660404772) (lf 3557007381)) (node (lf 4362543157) (lf 7379562407478526738462) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 1098963530357309448) (lf 123159866687700) (lf 123159866687700)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 1080981569252753494) (lf 9076770970644182138950) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490649) (lf 882790749048438804) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178789) (lf 127552744914956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 1153049057888632852) (lf 4630814725)) (node (lf 15772000427) (lf 16107307120) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 12080627764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621357445551800392) (lf 1107975678689460260) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 95117487743109) (lf 810737553593761820) (lf 127556503011396) (lf 95117487743109)) (node (lf 93091568025198314593337380) (lf 8265096193911231774748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 9298122900026426048596) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541484) (lf 127553751547984) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 954862087519248530) (lf 1008905279020367907) (lf 9002983976757023670310) (lf 954862087519248530)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 882790748511567884) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 7305658325498614562824) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 999886538786652302) (lf 1135039060579942512) (lf 1071984262045827152) (lf 999886538786652302)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 738675561106538518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375413) (lf 7305586271203111387150) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 7305658333195195957270) (lf 4764803079)) (node (lf 1062952877763674276) (lf 711654511487467548) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120959836651660) (lf 9298113876334496874550) (lf 120959836651660) (lf 120959836651660)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 89620667678748) (lf 15838576720) (lf 87420906365067)) (node (lf 9002857884217955877012) (lf 10470015004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 1080987064327864416) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724904574675183108148) (lf 1130533264412213352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532423) (lf 12214362166) (lf 1153052358839484472) (lf 118208171532423)) (node (lf 4362575901) (lf 6641611587432091074604) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1130485979371716622) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 891787498379329544) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 1134992877669023772) (lf 1153055659521900632) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 8265105211006091182126) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 86871082819614) (lf 107763145932836) (lf 13356032135)) (node (lf 131403384938639) (lf 9297942725255005323292) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 900825487046672448) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 1130538758749208632) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 783720904101576748) (lf 130857722298476) (lf 79724123619464)) (node (lf 135802505339063) (lf 7379508364282998194206) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 747682759421771784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162455) (lf 140754334695542) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5973155861) (lf 13422362659) (lf 8560262135479863541828) (lf 5973155861)) (node (lf 16980091053) (lf 810742499382820908) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 8781623031379431981064) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120685952352403462) (lf 819750799357165614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8264961099116549947444) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 1269840) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 1153003977911222292) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p37410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc9505375891213f29b9c6cb0c06177224dc49b07a54dc630184b725ed1f761e187dca6c70bbc9b148378fa620dc31c4fa9806200b47d4536f8c32135c1f3476f90321dba189c62d00e60fda188c31106860c4a971c1c925c54db6039862909ce0fda9b1c1cb26c54dae0e582e903fa4c1c31f536989da0fda9b3c011001a05929b2c00d02cd4d8e308806703f90fc61e283f085c301e41fa42dd85c20cec16e53618abe4d7e2c485a4a6bb13ac1f8535ba6b630541b58b70a6b70d841ad835d16f905b60b6900502fa42b20b6c17b030240320b4c16d003205a29acd10f21220aec80c4f319e0e3cc415d8f1ca6af042c09d53558abe1be628d85a48deb1be42e286f4a6a7007c05c9216a6a3158c39d85a8a69f1d142d5534d8c1e18f29a5c60703e54d26258854ea68f195434a5345813603429a1c6cb0de54d0634e86bc83870cfc19c858b0385084e1d083a304254cfe1cf830aa67b042c0b3533b8b82170c34a53398fa620da99bc10b02814cd609b82daa667026c07847118e321d1a386c70d0b9a1c42915c1912456153a997c12f265d4cc60e9862f042516b61cd92948b5716b429985aa8fa30cdc3ef87d085e70bcc43987c990b61f22997c56b035106ae0c781aaa65b162c2d2532b89161b4a994c8311093217c4245327813603ba992c1d5047a00a2991d1fb02754c8617481fca63f0e6c1d7531d8036177298dc3bd00d60f9a426c83f10994c661528356a62f074c31585dca62b1a643b45313886e1942988c4ab25ed4c3e04287a18f424c3642f876aa61720cc3ddc8550f754c2631d81fb260f1a6441747fb90321fea982c85d0f6d4c0e04293018fd621743b452ff8032007c07752fd8842101c68652fb84760a0a97cce7d056a36d2401c85b10054bde1e1843525eb011c1f046cf8bba1c6c367854ea5e710cc32841e3839249bc0f148638a361d323aec8630eba20742cb43d187760f42978c85d0fd54bbe29d854d08bd077e0e481de8e431c5439052ed80de0252975c2830d2d4ba630f8650a5cf0eec2f2841307a14b963bc87a2a5c70ad42f3803b03c14b862f284170c794b7e376872ca5bb042c09e52db8ace0f5c22f52d983160e3c0a681b4a5af062c1c980db036d4b5637486e30bb94b4e41088230fb507060c881c08eab136c397c75f0f2d12760c48597093a067a1dcc56d0e5d051623e8687239d04fe09f801102890ede1dc8339076d1d4e00587550ea50fe603e83f8a5a3166439b92cf90da206a3c1c85b0f050fe61e284f70c5a0fe2966c6a70c1618fa965c5e703bd4b2625d851ea58f0ab41ab52c58ace118a961c2a506194b060288140a57f007c0b352bd90ba20ba95dc10b02d54ae61e181d100a600a295bc429255d4ad611d825c9b03360c6c0854e8fcf20643f352b390be1e82387c6cb0e1d4ac61598328a55f188c95452ad821a0d5a955c10b0f53013c16a81408eb71d6c3d440a5832a0292407c0a301dd1e4e407879287e70f141f952a9878a0fd2953c6290c620a12950c3c525414a960f38028a5374a6c3c948458d0a0a223ccc7610f311fc642287f0a547195434952a18c620fd294fc1d304254a760858164a53721bc40d5299826a04bc01452978ba61bca94ac23b05114a4e2b384c2a52318b4947c3c507f14a3693a8598a5170f1431883f8a4e7063c939528983a618c4109528786e60ed2942c48909911de642a8778a5070dd41da5271831e49c241dc85510754a0636586f0a4ff158422f527d8ac60dec93dc7190e5d49e642f87e2900f21bc40352778f1620723b0c7610fe149d6905881c901f21bc430480b9046203a3afc75f101549860c79260a4e715bc938c373035549be3f388190f4d49b62b68464a4d70dc491e478f8ade1e3a934c7c310b61e32930c57124c1499e11d922ca4cb1f8c42f8830a4c706440ca80eea4c30e040d5525f8caa1a0a92ec7c310b6219a92dc23b05094966310865083d308ec33f81e904bd495e2fb86f30b9a194292ac5cd0ba61a4a929c5c10b861a4a928c76310d1493e053865f24794936313870aa4970e5c588522386d2488a924c86d10c1491e38b85830d0e1cca922c371075d490e18a834b0519490606581aaa47f07540eb8356a47b08ec131523b8f5621743f05239889a153a91bc33d050948d638c837f0d021cc290ac715242948ce03a80eea463486c1d4522f8fae1e2e432878aa45b07941bb825ca457044c0e047c190ca1f02914c3c70792153a913c48509b5489608b86d50989488e2ae86670e494886152921f84760ddc1ab521d831215740cf521ba4161f5a90cc0db13d1485e0d581a706f2050290ac55d0e45209e2fb86508fbb180c1f0469b8f3e1a6642e87aa81eb1a642e5869a81e703cc00b80f48ecb1d943ee47518ea2209c2df4845908a21d2909cc570632306a908c10b0051483e0c881c2a41b1224262520b90ca218a904c06d01dd480e38b9202a40f1f54902c86f0f25480e2c2818b0d0e0e5c39b81b7240321dc3cdc8230f3521b6437886ca3ff029c13151fd875e0cec186476790da21d43b3876110c21fc4392852b08e947ee19391f986de0eba8fbc37704bd47d6436886f0fa91e3e0c780cf06fa06aa3b1c7630f1d47ce23e85770b3106a60c781a8a3e306242ab835f033d47be0c5857b071206d22cec44b08b9166e2ce85270b35) (ReplayFast.packedGroup 6 0x53c58853c9a7923f12a29d3ed27060f9aa28c4b907c14f26a1793c92105513e19c8314a89b14fc2d4544b86e606a2a24c39d0379511e9be863ea88b0e840de5443854e0452a20c6b90ca150fe31093cca87b0aac08a543b8ade069aa1cc4c3286f151422f54358a7e16923dec7bd0fc91906417863f8c8216bc31f54338b1606faa18c109006a025c3a947dd897e1f72a17c07307e550b60398864a857113405254299c5a38bc2a75243873e490aa13c34b06291d5e3ab87b2a84b14fc22f5423a4ca5062a10d3072831507e2f18638a7cf018c9f3541d8c2207eaa0dc7fb106950662f2863aa82f18a41fb5415a7064e3a9fcc5f50ca14f262369080a75b178c32053738d621abc88f536f873e0c329b6c0b300514dae92992e8a6134954a0052f38e820eda96fc87124161f7a965c58b241d490630f92a2a44715940d3521785c605a2437c63107ed219631183f6893b155c24e47678e2a1d9a431c5fd10c5217e308936a90bb063c90b485b8c224c22416c5e11059215e30893f890ab102c9ef483f80b24f9a415c3c526d9208e1e19372904301ac9d64819877a4dba40bc06b279120560e492ca90271c6496f47fd8bf24bca0cfc189033d06c60c581b0836f062c0db47f98ade4902393c7150e4d07760e481dc83b707240ed41e1839207820d0c1890341068e0c481a2833b06240ce43cd87760f321e7c3bb079d0f561dd83d4836b062c0da41b3831606ca0ffc1cb03fd07de0e581f687cf0ef41f341fb839607ea0fcc1cb03f11ce638b87388e6b1c5c39a47338e2e1cca3efc71524451c8e38a87228e4b1c5439247378e2e1cda24dc417093502663ef80988f3b1f7c3ce47918fbe1e423c3c7df0f0d1f4e41188208f0b208c3c247598fa61d623b8c7d30ee11d5e40c87568fdb20643f647c390b61f0a3a7c8650e9d0cde43283368ee721bc3b947c590de1f12151c83f05451f3e41f88568f7b21543fc477790be1dda005c85d001516fe41585be8a63205c2984773902614c23a7c8150a61121e3fe8486866f1f3c19b42a38f7a0a8a04cc7730131002e3a7800a8eaf1d5c00547598eb2002a9bcc7290bfa4de2a09c5d30d054f160c793c4a82318a41f8540f8aca4cb29b0c51526c14e3e035938ea75310349d442e1878a0b82109c1d304254d2e0e8934aa6571c6c99543b98e320ee296bc58525ad50361cd9244822b064c08a46d38e361b4a122c1d5048906960c781a4834f063c0d341ad831e06b20f9c1d103e5197638e865c8e5b1c64396472b8e321caa1fbc3c507ed0ac60eb82b0892b0f2424a41bf832206fa0e2c191038906f60c881bc8e631c64398521586da48529ecc62d27b14a2603f9288a46b15b491a53fb86960d1418653f78d3e1a4a133c41727f507f630881cb27ee07f2130c261067a099aa05c42b25515026039928e893700f424d540780e64af631492a8862710bc1e284eb06251eae30787ab257a4d32910c39f24411fae31586b70d251eae0e583bd0f561fac0fe83e705c613340b5540582164b7401480c50ade500e2268462a803189c3845309839609c43539308a7ff4c1c31d53fd803e03c29fdc03d25c2499424d53f9a6424fde983863ca7eb17949a653538ade4d4a9aec62d26b94fce40e880190ca200224dc3bb0bca126a9f5c3bd27d51c3e31783030e1d4d2603f928a897b12f49a453f1839609dc0fd43d387760f4a9f7c5e30c794fb60e581fca777072c30893baa7d713441f3537b83964dea9f4c4b90a414f9e308938aa7cb027c2a753e380f24a3a9f0c5e50c161a9c31d53df8bc64d329eed26526994ce63b893390c754f6e99c8770905b1ab431d47b58f6a16fc3e9882ca6d301f49b444af895e153a9ecc3c500fa13dc1fb53d78ace13129eac62307eb0f1403983f4a5a315e4968483990be20e23bdc85d0ef54f4e9828298a783072c9e0538d8bf24e329e8c2410505213e3da86df0fa6213a9c6c4b927191f3643787cd066d4e7e311939ea717072c9c553cf819e04f29e6c6cb0e114f2e1bd82d6a7930b9c9c753c78086025242cc3c50c4610c41fa44cb8e0a21643da44c7898e14d4265461980d618621f0c3c307c14f162b581a6a787151429f84f8a78307ec14d9305a60a1eaa9dfc33d05054ef61cc830b06760eba9ddc2e703f94ee61828168a76f0b4c25d86f6858f0b2c16383568c3318649c1932183964c829dac2d3027d4ece266870ca6d3188c1e2842d26d14ec62e785d100514ebe13480f0a75b0ef4177936f271e4e0e9c187eca757115c228854ea73f17e49cf53a980be18629d3c7290e894d1e35a934690b31f4c42c482990be20a42df53a58d1633a2431c72910c61bc29d1c705108e214642e8850a743072c02e93218c364c829cfc4290ca14e761dd803307a54e6e35a861f0d2d4e6635a92a2a71b0f0c9c653978d6a1a5a9cac78b0f294c3612183568fc74c343f153938396186c17781fca723188c1e2842d07e94e36028938ca71f072c30e81fca71b10cc1f0538b84de07ea9c4c26901ed18661de8619099e0f9a41bc8370f694e1e006801d0c0612dc1f05385897204f29c1c8190f654e0629f845ca6ff189c38985d30d39139627484e50a9d4df6978882ea6f709c40fd53798d06174c3785377877617bc24c83d2a5eb28fc3438a448a030f1421592f489ff13fc29e8500a543)) (q (ReplayFast.packedGroup 6 0x9cc14c55fb84e2185c02e8299260a07eaafcd5f904e609bc72c55f98a9a150c29d85491ad257de1388d80abeb06540c880f6abe7390c1378d6cabe3024c327843eabdf06540c880f704d252d2af6d315010957ae1af95e987120ea2af3c5b50c7157962a6853b08c5578e049822cabc34acc41886389027053c0d946738ad20dec409466d8cda19cc2ee55df8aaa48c439255dd840a18ca32cc71d0cb2153aaedc1d503a60a0aaecc5572a3d575e93080492b2957560ac815f0051574e33b856d0912145c1eb95b70982167496a55d18af21c5c0c485570e9d573e27f850309121492ae6c4890a2e130aae5c2d5051557261208288ab8f0f0c1e3845cab8b1b9437585dcab870e842c68161038157062e685c10ded56fe222843d0c464a3a406c761101956f61d0815d037956ee94d859aab7306b43ee8460ab6f190c1f4843aab6b180c3ee83e12b67032c0d655b18a8a14fc27e55af836e56b694d8596ab5745cc7b78403231956a61008286ab4f021c08155a587021cb2ad1c4850a121292abcc5712af156562b89594aa930cf419c82032a910a2e30281f2850f0a2c1a28286ab4319dc22e559f84020c42acec39f0402566e9fd8284ab3317ec0f95597818a4982acac3810351564e06281a6ab0f158cac3559187360a12ac7c4910229563614f8356aaeb0dd439f83b490cf55d4433558b8d1256261cb85870e6d1d9e34387672a8954e608b9538ab0f1cfc93d424984920af2ac2c30100f64a72ac1c36f2a35211606988448b4f157c2d3558184020a12abfc73d076d55f630286010e6155ee0629272aaf30e0493d55778b1216a2abac803094955ce106933eaae30e2c39a55458b065512ab7c3670db61c8a26dc80b09b555b619283aeaad715842d240b5817e02d2ab4c585072e5512ab3c1e505ad55963128650aac71a2439b40b5816a00a2ab0c1e50451557e15282daaabb031c3409536aab714fc23155598bfe0f82aabc207061555562a28462aaa7031c082525d86ce497439147c98f921e5aaa1c37d2a8555464368736aa9f031c231554d891a0452aa5c20d2a93039414148058f222012aa3c73b0b5555163438736aa871594a86554186da157432f8724aa7f079416c553d86e2546aa9dc0c324c154e636a82daaa6f50d4231553590d21f4c2ca55338cf654c60638262aa5f0b4c37a47998f3211d2a96c3752a35544e1d19512aa570e5c39a9529a40206daa93c62d07e1549639f8ce6aa471a3439b55218e063342a8fc11f033d497692e82c08fe31cdc3f88474aa3b04dc0d4551b87360ed2256c4ad0a9d54662b2944aaa2f1c0c39a55158a7a13022d3c5890b4d544e07392ca8b4f14542d3551181ce0a22405c80b10ed543e31683f4aa1b030c0d5550b8f161e02934c399064247e2161d2690585542625d86f4aa0f051c37d830eaa0b080414155038aca06aa82fc07d07e53c4682f950300d601a47885503a0be3cfc0338f12a0bf016c02e805f20bd54062f994a6a85b10c4a16521180ea4842a7fc10b257153f630e81faa9f74c3ca5354f983e6033c09f54f780ee508aa7ac4bb0f5153ce018930f29ad53c62c681c0a9df508c13f816101ed53b630885e70c6d53ae03c92bca9d3012c0825455893e5152a29c4cd05c6514aa73d27929cb00cca6254e38c2218f2a70c373075d537e15a81daa993181ca6454dd8f660fec3b78084a9b716349075451884e5142a6cc4f3251d535e2f394a6a93302143b79498a9ab1f5c1d453398c1e103c01885e72671196e32d8244a9a7174c2e186f6a9a3179c30586a72936529aa67c02d299b016404254cb89da109c43754c980a60f8299cd3390109531e27384e10a9d53162f283d08fbb01443ee54c38be2529a9bdc61726f5530618a8328a97f0adc2f881e0a97b17cc1e854bb88961972a5cc2a5061d52de31182e0a96b0214a59d31503f552c635884070c7552be0058775015952b6031869b271551fe03680f9013651faa55c06d295303e404a54a7806e093c0ef54a580ce0b9c9f654a389da50ba985c299261618faa50c3772479527e0638460a93b0e6c8fd549ba56620c431d5499906a18faa4bc55f0986525629e85a4a9271fa43ad81e0a92301ac30e937aa91f018c13786112781510630f9440a91b17cc0ef926f07a5289e0a4800a93d3289c0a789e8a9170dc41d7834504c552260398858a90f0de4a42c56f0351520e01f85e7290318eca10c83124f20f42233c61128411186230853708cd51fe30e806b0d324ebc0fd547d8cf61af29eec5e527ba5162a11c27f0c564a7a9f5d42328b11b461d0830e896b124c3688114895f12d42574fc580d24faa320c6411f89095e12b8657251551ee1cc83b0a8f3165c3a7881ca8ef0a9416b54758a1628eaa2bc2430bb918de35886368c83515c32054738d6218faa38c65b251702741224641a1021904038928aa7930e741da46419f8a420c2368640a0f7142c6684641a0f64f24a388640a10f13040a04641a7920fec8418641210d51c62189080a8df1dec06e546d8ac61caaa35c78b23e151a6182870ca8cf0cf40d554658bc618da9ddc0672775518e314928ea8434f9c35894208c834f9c35886990c8151862f2863ca8bf158422e545d8caa208aa2dc1310229516601c92e6a8af11b484154558bde0f4a628d45516620534628545582a2) (q (ReplayFast.packedGroup 6 0x4acc058811f03b527d60768dab1a2a27d46a08193032a298c69992b91f5211ac6a8846d2c36349a531c05f2bca17d401880850ed649e4a5e8d3f08d6354435a95ff1a6e11b430e95ef1a4d27d62a6853b08be4c2cafa83c3067e0d440ec825d032606544fa8029020a220a4fac33f06a2076412e8dab031e01441ed83df13ea298c5c680ff284604846d15423805a06540c8805f08d653ec04285af0ed64acc0ed80f72bde04a46cb8db10402508aafac0ed1b563454af2854d0a8614ec2a49339285200b42fa846b1c721ad497795ff00be580a985c24f005a57940768dab1a2a17d4afa930b08d64ce471c86b525de57fcb01ce2308da1874af78d64abff0f0c30f8193032a074c01483db0ca14c2e127854d032614ec0ca930aabeb36ac2a681930a76065402f930ba61638b2a77cdcb02de368a68ac54d032614ec0ca8d4d1a2a093cafa4d159a9a345475f8eab0a9a064c29d819529de57d69858e32ab971f8c1e754ef80be10240168195032211ac04294fb1dc21dac2d787772c3e35ecaf780f704fe394a6d5c0ed1b56382295bd2b71d16105475d52b78832107c7434dab8a9a14ec95b845e9b3736ac0c08d9aa82f01446d353f79b4e05ec73753b59c96105472153a99d8a105474a53038d6a4e7a972c193031e013c167813aa5c311cc6b45297850a57d27d4c02d006634fa76ccdf5080637ea500ca011db227cc1488a1c9db30a3c14989f8940327bc5008a069c4f4a5c3414a01852a280267dc5f329f533c697280ac99db1a6c9bd4a27806200b46994885809e572a133c05f26064ea20e4c61f0d2503b6076826707f6064c0ca8d07257207246768cfb1a1e093c01b94d7080e1e8c685877929d6587c67841c9867e0d440ca819304ce341c95c825d01da0fec0c884230842103c75d8d451f52420c75181c9049e535ca7594170f3e03fc6ba84ed110a278c04b8059144e373a076c2670326065407692b91a0f341c20d84211d0d341e68784131a0d03b613381950322389c6768d1b19f61a9c12794d70f461eecafe829919e209a408280ec9c4f064c0ca8423083610842078e871d76351476290831d460f0c353824f29ae1e8c3dd829904e2392c0e994cb0052373c0288def82de369a6f0d5e129ad35e676c93e11d15347e34c883e9a071dac93c94c484cf33dc1338d791a9235143588de11c4e34cc2f380311bde1dbc41a863b0c12183468f8d029af3153429d819503264c2c6bc4e3fac52371a6bcccf704ce4fdc9da8de729ae53446bc87a71c7e1dbc35892e11d894fde01681950322183c02f94f3210611ac2368e391aca57bc07b827f1c454ed631a854d0a8614ec2a4942929e6534402e805900b63ac47238d711b96508c9bbc30104654ce62a681930a760654985d2b908bd35e6a7994d100ba016476c8e4f2c1a35e2054c0a900154b8601694cf010a017402d96291b8258346ae4e3f849e535ca7987a300b2016c3dd829904d258a4afa8d5c9bdf021402d8dee9c4f37841e28193032a0744014804f1a5205bc6f7d6291a5937860c981951a823784307805f257234fc01995ff283137866998d411bbb017c99c4dbf810a017c6fd4d1f89d64a3a387c4eb0e1d099e0c9819504ce347c6768d07257233eca6b92b3106218fc3588d0e9a3f347c6fa4d218c524a8a68fc193031e065495c8d1f1a66179c0188d2110624acc0f082b302ee05f46968d2900a24d5a690c63f0d62351268fcd1f032a064c95c8d210ede20d431f86b1210534860168193032202140c0817700ba389c6df96031c45347e016824f29ae53cc3d180050ef202b2681cd591c7e53cca68805d00b23bdc730960d1b0d099e13395e499ff33fc31586271cc133fe77b862f1cb133d602f83e684cf099c3b5876f24f220d431f962f25c1099e13393f70bca33d493c88310c7e4f849709627269a1a7c304861119fe340c6a08eb11d6e391ca67830329ee35c2681c5050a8615240ca928f1a06398427e8ef71ab253bca678d869a070fe495181771bb933fe9518e7899eb00cc2f283cb09360f4c9bb84971bde021467a805d031e39749da8d9699eb021402f8177032606540e9821519ea368c02a963299eb063c0c89585027e0b4c6f04267a7ee33b468182670c1218343088d2119fe0c0c94f821504d233ec12794d726161e9c3f3962e84cf00e42f28193031e18f4133883119ea49e495983d326ee540424b8d1f19f60b4c0278142a7ef17940c9818f27ee18f4133883124f24acc0c08ced19ea00e4a8083d326ee33ec24b8d1f009e0b540a153f78c12182cb1a88312c6218fc32a93f6ac6b18443078193032a49e4959849b030233b46858cff19ea54040e98cfb009e58ce1e28028ac63060468d562f8c1618242f2869f2c5e4a8c68d562f80660f42b16c655262d58ae1e183c5088158a60c9819109da059ab13c60d0c79589626b89a6a763064c0ca93b0ac470d441a381950322187c312828501ed58862fa86b50ca11a863508638ac3f025c056561d87f618fab0dc05f032a064407b827f1a6e586630e95eeac2f1ab4704561587f61084a758eaaac27584c751841f1d4d584e204840d1d7558461e8960f8fc60212b06c195032209fc07b560b8eee02b2b04d2b30f71581e1809366ac0b064c0c8817b02de389c6df960386020592b00c57b2b5d57fe9ed8084abfb) (ReplayFast.packedGroup 6 0x2a46a68e53005a1874a5a40a981da015c041818f1aaa34bca0e8d371b8253cc358802d1c4622744ed808504621da43b692e50f76365c14c8109015134be07680570f661dbc042802d1a5d35566a28e4b005a57b4a0e4d51ac2a3afc2078ea29a2b03b467f807500ee341c02b869f1b0a36b468a8d5104d258e407680571a0e33fc03b80750d3e34546f78d4d1a6e3564307941d0d961a646aa882f28c937be0768057005a02143b4869901da33fc03b80571c1250746f54dad81da006c00e866d1c19361634f86271aca3aac6a08e471b963a8c75b802d084257b49b14d659ab200b46b28ebb1ca6375c4108ee89acb103ca4c4d599a9a34b469b8d59081e20826a8ccff1a4f020caf94d159d563504751802d0842526267fcd0719fe3aac6b88d411b5a533c3b7883528e63a8a67fcd151a0e03b402b8d51081e3594693802d010a1da43b792f1106a37bca4d805700f6357440c8d870c1e3834300801d0d0a195467f93171b0a52c26f7c0ed00f611b42398dcf19ff015c00d881927ea07d467f8e0d1d0e3b14766865510464f7c7644d659aca00b4693cd2708da35126b2c08301da0204307840f00ae064404287690d324bc41f384cd1aca35a490b938e9acb103c0768057010a1da434c846d27ce392a6a8cd7b08da3afa68acd0701da015c1a88347144e37bc042876b2566354468a8203050535467558da3102a38b268ac0ed010608b410580571a0e37bc7708d151aca3774a7986a71aa1345670686550d2e1a7c6ee8d1521053b860768083045a082c03d8057144e38346838def010a1da4978876b2566006c7198d4d1af6375ca8094fb08e6206474785f11dc23ba4a2e8ee49bdf37bcb1cc40f1d77102475f4def9d5636b62108ea29acb35942398e389a0f03b4041807f1a0e08b268fce531cb24f847214d07810603b403f8231068e01e41a8828300fa003407f8d1f07f6020c7068dad0842341c2118dcf2ab23aec25c8dee9b5b375c972816f1b59347e03c807d00fe015c68f8d4d1bae35ec72992972c71347e02b807f00fa01e400581912c9e57e44f28a0307d6281468f814f1ab9347eb26846f0ed2347c72c400b9aea373c6a28e4b2c9a00b404b826f0015593e00d8e0d0caa180400e86290bba01e403e807f00ae1ac4b278d691aba349c308802d010a1da43b78699106a4d8c31d8d871b0b178c3658d84ac9f01fcb2687690d324f9c6f5564da99e34ba946d28d0e49592e725826f1ae959262d28742ac8f012407e5645a4c6590e07c80ecac83003402080ecac7f064c0ca85d50bae00a2b1ec67b01a158ee3138696ac7300b4a6780970017002c3b45315a62a07dab1bc69b03bd58d625b86f6ac67064c0ca81d300fe00a2987c42928811dee2f9803f02a74c3c0ef40dd8a9a063c29d819501a2013422e400b83961dec34c81fb03ee03742dc8153001558c69d892a8ac5f11b46fd56238b0e06dab0ac4092c29587e00680f6ac371ef41e856198bc218eab01c07701ed57fe762937b1c9557f62ae836d0e4957d690383a8abe7064408280f2abcb526c23794df88da3ac2a4dc54d0a8614ec2a48d751b0211ac6b84dd38a1a053c6e953858326063c9c24de18c223782a11d4d7282f582414c53f784e24f4c9bd539b84a61ab414c5339a4ca4fba989c03f0be64c4ca804ed3a6723b4c20084171d4d4ce67418e8f08163a2a769ceab07fe3b4a989d26f07a1346ea6b85e72935076e20384131d0503b60ed80ed0a9a14ec0e98d3f08bd076e68d8a631a36076c07692ef1bf64c2e21594ea9b4715342a1853b0a92350412794289a37076c1a893391bfe03b4af283470506346c6d195f91b5639bc01b824f252e535c3d187a70ef21f9c98594592be54c2eb0f8d71008e4ec4a0552979af609bc7294e6f9c4609bc6b24dab8caa4e6a6d1cd1b068e0d4414181db067e4ce412e80ed1b46174447f824f1c5a502c9774da381da4bbc69fc193032a0f0c02380289a370d1c1a8828303b603b46a08d371a4e09bc1e28193032a346c9d880292552024c4444d1b8a9a14ec023845e83b7076c6ff846d1ac134562368d6499f711b46b641db83b60cfc1a8933904ba37fc07695e50a9a14ec6978a6319f6117c0c98195008e00a468a8d1b1bce093c04988829a3724241278de69a2b0cfc1a683fb080e1014aac8e331da612dc25c824f1dca36b416f82bb120133eeaf280ed0bea588c35a931325dd298e1a88347252d076e2a6853b0786117a076c351068e06540c88dab03b63a8c68d8ec501da0a1407b84731ae903b60ed8d0f1b563a8c02f8a631a8a03b468a8193032a074c69f9083043a39bc9fb8da300520f0c743840319f5368e02f8da300a2100c7434da3849e0214a7d876b0be64acc74394df282d34fe0768dab04323452699cda702de373a68dcd1b2bca19540768dab1a2a1ad430f869703b6343c751805f14c60d441a38d33050658647254d33abca03b46d58d150d6a17d4aff92ee9a3736ac0768d152bca0fec3bb4a638326065451392b91f51076eaf280ed1b5634540ed8a63171b187c9cc4a639a1627d62358d1a8eef17d453141dbabca03b46d58d150bea15340c985430a7615240ca89f507f6102420a96131a823a0c9c692b91b4650a412781db0eee3ac4531c6b525d11dde0ca81910d5257f414c93891ae1076e01687b90eee)))) (q (q (ReplayFast.packedGroup 6 0x3b14758846d1b0120fe1a88347050a20fa44ec00b19ed1f9601f85f303bd1c3e00580ed0fca010438747e59c1a00ac2fa93b10ca11c3e68589f51a1d02a60c781952c7900ae70686bb1c3d002e706835103260d1c0ca8083015200ac005870f113a074c3128a270fca3b641e18459005201dc14480ff107d289e1fd9620913b3834054800b07f61ddc005870f2c263834005870f0fca0d441a382850152020c76c8459271a03b441f80ff00ea34cc20494ee907f064407995e5293611cc75147e59d621024762470f805602a47068351068e0f14b19870f01da01e41418a272bf20d1c1a88283010603fc504470f80160fec7068459078a00acb19835103260d1c0ca870f00f253ac9da93a900520a1413889248e1f38341e2802b2c6602a41a883470506289c0058e0d08b24ea46ff841508de35b2005c00b0e1e37ea1e7c351068e4baa005c00b005638341e2963308b20f3c3f28d511bea0f14b198195032600a40e8889d006602143b592792bde16bc1e847e5878a00acb1987e500ba01646b447e5868e0f14015963306a20a0c0ca8193079e00a40e8963f001602a470684590c464e5c3f243cf801602a47068459078a00acb198351068e015c03e80790506289cafc87e504b6088c6938033010a1dac3b492790d320f3c1e88a63092e16bc41f81fb1cc9349e6e381751cd1298e01983d10b5e17bc0fd8e5c944f188c9a347e58fca289c74395ff006657b23f2ce390fca3a52513c89d26f61ecc3b7808508de00cc6b6489d9c46390c3f2c0311139002e387802b01da1f9402b801d1d4658cc03e807900151f9697780ed003a00ac70680a901060d441a38a270fca58cc03c828301fe280c98195f88fcb03b402b870f015238346a08777005a02143b486990fc9289e97780ed00ae1c3c0548e0d0852350401680850ed21a645c687e580ae3ac49bd8e4700ee5792387c0a90e1e00b401787e51f52289c694938d044635240c08d3a8fcb383469b870f94c60f8c01580a90fca1c3ca4d95e51a3f11cc762470f8432074c0c9819500ee00a41e1870f00be02143b592791d0e52f484147e580be02143b486990fc9298e0548b8d1c19275600e931c8fcb38449bd8dea85370f4493781de80570a6c0158dfb1bfe1c3e2358e10805702a4015862527323832015c02b053638340548b8d001a391c72c8a6325c100ae14d8e0d01521c3c5c681f500560034531949b00ba07d404287690d324deca6f95fe8e1f0034076804d1db10a6e00680ed01521c3c9c886230092013400687e505352276042876b24f252f23f2c04d256e017401580850ed61da493c869926f60f440258e0d0b5e17cc0fd8e390eb709a49a3429b8536367a387c0a91bd61c3c3ad821d02fa1f9241fc6bb26f11f960bd8e728edb049409089d48eb7003407680491b211c3e0069390853705f43878e8a81533834054829b1c12108420d889c8e1f05bc71f449b83a2012c014429b9c1202a4706829b093600cc44e449b81520a6c697829b1a4e126c3ad805700f21c3c725475b89360a6c725805d0c2257bc387cd752bda20fa24dcd2701520a6c7068d2d078a58cc024804b0bca356403f8085093658349f08ec4893701646ba429b9a4e02a46a6876d001a0134024804b1a3e1ac46aa960d1aca17946ac93e1283238e46d8860d02f63bdc73c8303266209a424d87e50fd21eec3ad829b03c20e9c958449ba7c2515424d8ef30e1e35e26acc00d032220c441a927925661dbc1e9808500b635646c596072c52366a6accd592c0935960c88e2b1b3e179c74a860b0c7620c495992e302de39a4b038dc69aab1ac4026804b00920f147068d651c56367c6b685e700b202143b5876f256620d40f0863b057618343058e991d3a355474a4d658d624b9c0c887e924f21dc441880852832016402d860d1aba361c18493669ab304940f04d558caa1b2c2fe93169a3f02a43b68049001a35346938d1f010a017402d8d971b8258a40be8e4e9a3f02a43b6804b009201340098d4d1a4e1dbc41a8d551ab21dbc41a876b24f20f147068e431a3e365c35886550c525154a0c8e5d0c1a17f473086cb0bb935663b7883529d935567158e230bca1ac4308863a8edb353469383c5015238340c981952c6611646aa8d59010a1dac3b492790d324b9c7158e4303a220fc01480790ed935660c9819500ae017401481d11c4535560548d4d1a4e0f14b198d551c1a11643b5876f24f220d497394ed1c8535560428d5180ba37aa6a6cd27078a02a40418e0d005600cc018802f2c6611647158d9f0c02096c0f982cf0461349e0548e0d1a4e34de01984591be934be44e8e0c9a4f349c7068ea300be0214696c76b24f2531444e4d279a4e1dac6df4d27a4f2349c9738df49a4f11647064d158d623772683c00d24c533fe2f29420913b1164743476d88b235b2054ccff015203b41a8834700ee0a1469340a99a2a383432a80ed19fe01d403b8d071aa202a43b68eab1ca6375c410963b1dd11db66838cff1aa203b403a8057001a1db43d9876f0fda02147d4802d005e35046968d29270a183c7e28d488edb341c67f8d151aa202a4706865501da01d403b963b0eda391c6e593631d6d1db60768cff00ea01dc02b8d650d62392c6e788211d9902a6076807500ee015c13480e501523aac7238d2f283902a60768057077a) (q (ReplayFast.packedGroup 6 0xde499a52e5a40e06da57ac38707122bd2971d5d503814b862268ebaa5a301249e752b7814e349a958c3d91d614a5e1a5833d06a23b62941c0e90051498e0e0922b02d5492e15486d28f0b1e143ed5219854e00a27e0c56707ae3a0c2604fa98f1248140db4ef78daa0b7a779c12d00513ba6225844d04893b9629d854d01ba118a770c04d08893b6691f945706ad3b4e02593449d9b01e422047c98f920bd2764c2a906ad3b161e183c50875099613282de858b0ddc1624ebfabea4b6275dc1c1241e01d40784eb7803e05aa758c445281210ea755c3791a1d3a9e1eb845c858b097c16283569d471b7c42685be9d3b04dc0d64d8b8ad6362a74cc23f29753a561c292309d1f1d941d44e8b86fa033c1314e8787420d5a694c1e51a520b5a6e0c3791b813a0e2a2845c90530ddc09b80cf035909961a582648daf1b5c41446d1854a1b4273cc379035107c61bb81f11ce708ec12f468f8d1e1a442ee4e6f8ade56e2734c04929f1399638b92d085ef100417b4e618c22586272ec3612bbd099e20682669cb3158caae4e53880e4f72727c60f2961392e20993ea88cf104c2334e47801e4d4a721c3952ac5289e03f8a269c7f178cb13483f8be220fa71cc5f9261d38ce07295a6902716044094e2d8b0e54aa715c3652a3d388e1bb953e9c2300fca46448780c64e2a0c6c3c1090d02660c680988547073c15147358b0e1cd26b8c3911ae1349e1b68d269c0b00fca5e4def80d653f26ebc5592add374e01e94549b9f18a4a6c4dcb80de4cf26e3c37d2a1937062b5951c9b7f0144a284db180fa532a415c3c526b92066217882a80d301a440c4dad873a4b2a3fcc18f0ff1115630084549b4f0f14b194da386ea561a6cfc5712b4921be03f886e80a7014c9a54d97872e48144368d969b3755a496791f29b2f161c39a81b50df6051c27e4d8b835206ac04d92989b0f04d40d64d858b0e2184902886d036e360613995888e6b0e5c39a4d7b86da15743c5920b033e54e490a4d798ab204841b6819e9aeb080499f4d718afe545a6b6c45d08c2151405384c9022e06726b4c5610b4535962b795b49ac3161c902886d036a0bac39a4d5d8af2165a6acc2050d22496a6aac81b0b2d35462ba85570b2d352e23e8d449a93352c6a4854e8eab1d540da4d4d8b02053c0da4d458a16166a6a0c57b0e2e1664968881b0d0a48142d680d3036d34ee1c8924a9a6f1cf49414d338b161d042d44d2f8b2e4b3c39a4d2d873e5412694c34b0676079412f4d278aba068268fc4cf1f81343e2b781aa9a171a041dc4a638e0632a222ac04b04b607ca1e9c44f08aa153a17bc60f0bca4d340198831105e49e497883d30a1233d217ac2f706620bd2513c631251e1634502c2130381280e02e941c93eb10dc9ea49e9807e17cc1e9489d80de4aea445c14f02a22c6224dc193032a126a41fc2bb03c11dde9c392a88e1f0bbc4ae41fda7fe07ea054c2e703f900ae03a80f68017002c67b80a90056076e03696428057383401580a903b6021c1fd964101da4ec422c92a9079f37d470283ff1bf5076e05496410326065404380931ac237fc0ed8029078a58ba0edcd61068e074caed891b04de37aa054d6411c1a064c0ca877701da116405481d300520f1410f83ce81531ddc0768191264e1ddc07696411c1a342c0ca835103260d1c14180a91cde222444580288153076c1fd8e0d2c821ddc0768459032a063c06882470152064c387829b078a10c47478e8700521ac444f47778116076e01581db01da0d1c038835100da0a0c41f877700e6150c2a4806f09f6064494b889d13d237041378d5c913b592c203841d1d4d20fe03985430a9201bc27d8191140628146e989e48eef076c07680730a861524015806f09f638343bb822501da01cc036834700e20d4414195f913ea280c50283e51b45076eb20802b1c1a150c2a48d0b08b2076c9d8807300e201b403784fb0c821c3c769861f107d1c3e0ca818f01a2091c14d8a6283b759040ed8094879f38340ca818f01a219c41238d0b015200ac7698a271c663a3c14dc5f30535076eb208e0d032a063c0688671015201cc038806d079e20fa015c89d005601cc21796412c6100ae0058cf7005637ec6ff846d2c8a3582015d64100561c3c7068351067e0d1c1a6819100e201b41418d1f1c8e3a8c6b893e704de1ac43d78d0f0f76076c14c85ff26e24bdc22c82471b4612e40f9822105b5347e0368d610e1e00ac1a3807106a201b4141806f00ae064468783bd1c1a10042038e871c96373c2ff92f708b2072c9f384b91a8a1eb4a188da69a1f021c67dd219140500ae0158e088e1f00ac387889d086a590467d8eab1d7e343c23696451af5343e036846d1af533ee67d80931a1d342e0c781951a15343e706818f032a4bbc685c25b01a133ee97783fb1c1a0d440c78543068e15240ca809301a2091c3388a2700e201b4037883f050658ec28186410bce0a6c531ce8319f63a1a513c18f032a034412381932762289c0148d0b0bca0a6c53190829a173a1c531c6b11145289e9318a26853700fc14d4a2783a60f3caf2949b1a3e3a8a387c00b19ee1c3c04580ec8e1f38340208093015100ae005802b087233da015ce0d0bea00acab2802b1c1a17d4974870e93eb0d4419f89ef044a0972387c70f113a01b4043883f907e15342a1853b0a92) (ReplayFast.packedGroup 6 0x5a3e007800d01dd4b8e2c692e2a72f0df49cb4d8786e20e6cb4740c98ad60df40648d868e730e4439c4abf823e2afab77c58d26e95a461cf9690addb48146a656eb86b60b023dac1cb0f6a07e2b74c3610e491b3e31686cea5c314fc9704c6b871e0e5c63556e7846e0d8c19b56e58cf63a2ab71c11705815b8618d82c0adbf5654aeb8140ad4f034cb53541d873e08041cb85871aea507418656b7a4be1954b5b56dd86e64f22b54d6a918655b6e10a825ca00b047c18f9004ad9f079cb6756d986fe0d5ab6bc1130a9d5b5630186f6ada7159c2a7845109915b4632f8260ad9f033412e5663872e598ab66c201073e53f2b65c2012d930e7c92d564f8716593ab63c4930da51b7636e8c68ad8b1c6c1578356ad8717442eb8692908b48144368844a4bb1b6c2ac812524b95b0608f819cad7f1d0ca9e556d873255b239cc57f0e711c9e32f86d50e4d342e1bf8d0a957f049455f56bdad1649446eb56bb863e57347154cdf83a2074c1154be997d2337c5f756b983ce03341304be98d1a1a1c5f456b78b821a52b5ac15105e55ace155830ead630e542ae945110e21e2c71556af873a5ab61b883b48eaf0ef43ab56ab870a0e2c63554b5865252d2b54c31f19255a9e0a386fb0d0a490ab52c6cb0e155a8e1cc832507615a8631185dc99bf1a2c66f42bf8daa0afab4fc68b08e957ce1d095f2ad3b0e7469b569b8402490a3abc06b0eae37bab4cc39f04020c94b4c879b10ee1cd4ac486fb0d0a566ab4cc325072e161cb1181b501a6051cb4bcd2d069635d2b19d6330f195a5630d81faa43b0db490e40a184f60282b49c325076d47f6100839d23f90bce1c8870305e635c2713c5fd1c4d0c1e1838282ad23481443693ff06962112b47c23b249e21c43ca8844857f076415f568d8cbe118290ec78b2416487415c9214ad170d942ad8129033d5a261c283a8a49f0db42ae878b2416493a422c39710895a1e2e086f2a49f349c9278724ad0b0e44aa2568390da1becab856818f16067ab3fc5f70de559f61cd83b0aa7315741b695391a4d59eeb10874a8dc331a467186dd8e06333a2d8c6e10b621b72b3cc38b2a8959de3278232aceb4c9c03c806d087d59ce006813cace30a241428077264d59be3869162acdb008c00a80d0acd7161c1cb81b4acd30dec37685690e61588e1cb9622accf0f7c09c9292accb0fec702531da63a324ab31c3a9240e537ab30c36f263d597e1f48442acbb11bc39b565b848202e4a1556598bf617dc16e5209850a0a1c1209208acaf1a140698286acab145c244965387ae4a4ab28c5fd0d05593ea188736ac9b07540e98284aa5356241cb85872a51592e3008682ac8b081414347398e061ce2986c71d2619590e13c933eac83122428b856707ae13029fac33727e958fe2e58682846b21b411a82ed8d0a562211ac717071e062c902886d2c460bb406987cd046a0a220aec15d02ae00a2176c3910b0e1cd417681b49d931c6c76455db801a03c232dd5db1b3d0286050865aa6f315bc1bc9378ac7b1164264563b8922153aa2ac37902665152b1cc7972c671e0c0c14ef39b820de40c7856f0ff2391c7798e78ab471b5408b95a2ac63218439253ff8b0e0e5c902886d27fd58be16b860505b558a637d8502ac4f0e8418654fb874253ea743c2a51d0d3ba67748356ac4315b433b8730ac3315b439856158ada1cb2b09c60124bd57e6afc8724ac1b16340e25607a4364852b02c39d241d57fe2b3845cabf3149c39b55f38b1a05840e251f9873a47e2af7c76310ed54e63c89538abbf051c0c155db85a65652ae6d22f07511d562c08754aa17542c0c355a58ab65692adcc5712b2a0b4c39855b58c861af23f8c5830fe1569e2ad835f2b4b04840cf558780da01c414142c58e320ddc162825f0a760b44398556f8b9e175434943b3873a0ecaa0ec6fb028e5072ab1c73d077155761b6921caab71d0c1db5409872e161ca049588aaaf10047af54fd872e53f2a9fc2a50615541e0539506aa7321ac393552b838201d4907552384e24422999d3330379547e1a5825caa3b010404a48298ad620a2a8bc6210e1554360369332892b12542a741558b020e5c6b881552811201640295a2aa0f1d8c693550580de05aaa7ec23b0506496c06986852c464804ac454fb82ba555a90fc57f1c8519d61d1921e83e319d40f854f9819e0972913c509244d53be067945c9d3b15ac74e54ed828e0c52a6fc58725b153661c2831d07513bde08b8ef6a99f0d2c16f54cb86c21c8aa62c747216d52f63888e2094cf0d7c1ae8a66a96b1d2c85b54b18e960dec685549b8df61a1439c548d814e51760f28260a8af19ec130545583d60b5a7cbd0b120fa09547cb53df86ee4f7a1dcc677077151462c19522a8633a3c43c54218e8e1b0aa0ec735281348040da53ff8e6a541c0da53f58f2a06c29f5c1d724312116ac488452c454f7e0f293dd8cf6097a9e7d2511a4d4ed6299955aa7530d0c16b53998e3a08fc1ab4d619ac23a3a9cbc0cf03491c8632f8720a7231574392429f853e1f329c5d20b0e494e160c982a7243d4d762ae836d26ba067a941c0eb25054de609995b2a6bb494490a535387ae573275dd20f01363aea9a5cccf0a12330a9a3c6f105b54cd6096813300514cc637882dca63b0c74634530fa40e06c2981c5671d4d4bbe1eb8460a5d3))) (q (ReplayFast.packedGroup 6 0x24c4ff57c9842e518434c97c903f237b2be4c2170e3a09a4be48e6304e23be4be8c6290d395f2610b8ded042e0884a30827104d20d3c1a4830d00de2144be48093078a1c7438d81d101e23adc26683e90e0a177434e86c70c0a3bd2be4c21704420d3c1a4830d18ad528e21794a2a8c3089410b8221105e20b470554018b821c229d6c6270d394b3638e871b03a20f0c30385dc9cfb17a424c83cc9b5f09a434e47b584e2194c3da485f9caa0ba41a983490c520a14771827117620fa42178bb31daa134c0bf8dd9113a36ba42bc3c51caa39dc38e83530a961c6c1aa8541069214e41a781d10c0e10ac36785dd1dd60c3431482e9050a3b8c1388bb0905b1c7438d81d110ae0f1441686070bba18a4be3482d878a1c7438d81d1105a1774304862928c24b3474b482d8c02181441686111cae397c35693ac905b20b49f78ef090af5f1c73e97cf2f9a09a4be897c910ae3a14a0c86b11d49215e38d806b1bde1ecc3f6931b099a215cbe9885f28023a7abe9c6b11d11215e03585e52832393c42b869f26123b3abe8ce6d1cd617947278e70af9f183c3088e48af9b18fc34f80f4af933924bde8e449cfb1c7438d81d10786181c2ee86090c4e39f431f86b11c9939f673e97c90c7e1ac476786191d495f2631f8efd8d6239c273ed7c900d63bf473a8e7f26e238fc73e4efda7de3bf475e8edd0d62217a77ed3711dfa217cbe5c6b11d955f2675493ef26e23ad2be3d2cd28e63b1abe2c5e50bc63a6ab0dc5eb2c361202be1c06b03f95f0612881deaf7f018c13781fcac1309443f29609053928161808a04af7b1794200934caf770dcc0d257b98c3e18ac11654378ace50dc26441fd8c2207f2b23c0432c8d0c1e1a58306af6f0484b1995a4af6b1a2473257b38cf61afabd8c36b0cce4a32bd7c57b0aaa4a6abd6c58b073a0702bd5c14d25b20c6cb1c41e38be6078a2dbc5b70dbd5ea63bc87aeaf3b5e748cb916f08224682bced79d23060ff48dd579d87c61014bce5793818a118241ed79310795e9e0368094af4b00b404257a380620212bd0c05d01094c6e30e931aaf3f1044202916eaf3b45f41ff9196af370f5491d81feaf330adc8bc56fd86e65bf2bcbc5450a6e1302bcac53d0b455e4e3f383d4af23159c26041e383c60f52b39c0192ce55e3e0638260a4df49bc1ea52e3873a4b8abc6c14d071e56b2906c55f0a2a4832132c37703ca099293ac55d0b2a49d490a568d814e5a329cad55d272a06d2bc5ce2b272a3532b5ac2a12d695e262ab89dcaac70dd4ab157878c460fc2bc2d2cf0b3552ee33794baaf0719f437487308f33036c3cc48679bae1b6c433485390a61c128fec32523f9391e0c78e46aeb30d7cbac43b386e60ecaa28c39528a120fe01d883eabb30d94aec56c7855e5b1a6e7c07d1b9d5e061a8800b0cbe0cfc131577f8062420a3d5c06b0f5535061cb8d40a51b1554946577d86f24cd49f582de975f0e445d7577186be5dc2b62c1932d895dee2a995509b0b0e1c6c255518af255442cb43f789da0fda89ec38b070e0e145dd4f539ea6104c7bd4fdda27a3f741388ff0aef30dac391577786d20682bbad5ef23e15dce19c830eaeb30da4bac538b86c24e2a531ca6318ad5dc6ae681a0aea317e4ba849ed8af215ec4f6576f87123532bb6c07b267947fe6bd8d27069647fabb5c81d0b310fde03e83f6aed3005c00680d0aecf18c42ee57658a2632e2512c51314495d268b38f532e923deabb1c5450a6e1312bb0c369033d5d7e1bd8730aaa3554440d574b83a25d2abaec5710e615d6e1c58e64957315542ab8ab8aeb30db45c54e9d86f23a72a2dc51314594cae246945a85530aa49955757883645c2743c1911d0d5d5633c9668aea74cd40d4574384e25d0aba8c04d07c15d3e3858502ae9b0d7c0d05167a2ce45fc2019198ae97075412f574988023d828b3c40f0836459aba3d4c908c15d160a384fe9f6309441278fb0ae87185c9e057418bf20f82adcc37b2b715cfe1938746ae7b15542a98c86ae771c0c646573986be0d7453557378a1e142c65f573599b2141c665573386f657143984d2f8af234bab98c80b09b15cbe2b6845c892b0a9c1a782a909295cb61bc93eb05b60b640e89334ae5715bc22e571f83a25c7a02ac1eb00a95ca60608028a8b70a9ca2d572782d20452995c6e7265512ce2858513195112b625984ac958b15542ab855315895c963c581a0ae47024c081572186be0d8456e571f83a608a2b8ec32304655c6e8c591b1081e3db2b8cc34306720b7ab8bc35f06ba0d8453655ad8af656b40da52e587124b92054c06701515c562878513194d486691f921906ad5c4e0398102ae2309cc13790a0a27b09cc137913cae1f143c59f4d0f818a343ab86c9e3051e279294dc599253606dab85c50f190958beafa81b6ab5f15ec1c495aea68f58bc9a357098a16143c65e4a258a1e2892b83c50b19193ade00b8eb6a7230064006814283630e4c0c581b096a317642e386f68f8b0e2c1c48b5085e315a496a872c84eb0db43c5920b1a4e4e4405396d0836348143e287cd036209d41785705a4921c92b71c6d52dc55c0e15096e6ae0317d492f56ff8c0a1bcab7ec56b03555bee192832705615be603a8166adef18040f956f580a607cc300845ca127424c1779048ade705c481c56f1804a05aaaedc00f2bb5) (q (ReplayFast.packedGroup 6 0x188c1428503104239fc7318de51df20b9c42f482186920d3c185882113fe2ece1a98349050a39245d88eb293ff0d4c1a4828513fe370c72d82eb09ae2ee4633868918c127fe17489ff10be377a4ffc2e909ae318a410c35306920a141a7830b1c8237147368e7b05de135c5d946d983a20d3c1a4830b03da08c42fd83f90e3a1c6c96685dd04620f141a783490616208436c89ff17fa348c75c84031d3d2ff64b082e905de37124ffcd011c92100c7224821878a0d3c1a4830b07f6193c41089571cce3bfc4bdc2e912c1255e1a083490e3220de1d78744904339046e28e6d104239fa36cc5410a8e0f14281834f06920c2c4ab897b13161c0c73f8e6305ce379230cc6191a263aa42018e8c8c331864684840d1d0918661ff84191a190fe638d951683db085c11081ed07f60fe441b86d92a1e18623d8cdd91d1a104c75e46198c320d3c1a4830b0a82151c27d870c8c330fec18987b1259a532425c86191cda31946e6461986261ec425c9371080e20b4313834f06920c2c386920d2f9e1c644ff8699105e18e434f87430c3127fe5fe89ff1b8605c46cc4bfd9c8239ecbe4937a93ff01ac40b937b1bbd1ec61a7834906161ec42008dc91c8a39ac1738e4506a61c6c1a4924d050a217c74b47b1af9e0d3c1a4830b1cda39246e68e852776179434c882f0f6218e2427c4bb0de11ec638d86a7249a3aca36cc83707f207b41fd8221042e37544ff8d5f0a82151c281804506820d3c30394c926e2125c25c82db03e64e5c36c8e7f1bca05c46db46d986820d3c16d834906161b647208dc51cda367417784d717fa047c54b46d9af9e1b646e18e491b32397c17584d705722ff236cc2e90db2378c6c68dcd0bc60ae4363884f271d1b669dd87b10f9e1b6426b8c6582e2369236cc2e90e3205c46328bfd0e0a1b646da49ff8a82151c281834f06920c2c4ff8ea91cda39246e68eb905ce134c6314dd5906e07b41fd85410a8e375427e942e976709c45d94dd5906e0fe40f68221042e38046f88e1d1b7a37b420986b10c1a4eec6fb869926e220bca0f8e1490af31b418e8c98906f07b41fd8857106e374e276905e906f07b41fd885727b201bc1fc8221042e374c6ea869f1bb2394430892bd106d376620b8df69bab0fec6ec8417257a37526ecc34f06920c341fd8e511cea3b741748c6d0d4e501c76d4dd586a60d24142834f061a3a7c7228e6b1d2e0ba43538271176d20de7288e751dba3b6c74682e904e2179441b81f89ba70d3c1a48217044207b41fd885727b20c341a992cd0c520a146e98e511cea3b745d88eda9ba7085c42b92cd0c5207b41fd822127b20fe420e835306920a141a7830d1d9e39347388ec717630ba442fc2711771215e10b822103da0fe442f83fb008a215c6af94c925da13bc25c8bb090af0fec0228349069e215c186889d10be4bb45d88d5f9abe101c2098e849abf3a942008e8897635f3c1fd804506a60d041a7860729924dc424b82db03e654cc6af84071d9e20b47388bb11c9a36a476582e90d8e4fb415c884e9abf0d041a782db06920c347368e491d72369475a8ea505d20ae43588c0090af215c42fc85f13ff102c703485f9d52107475248579bfa0fec38d8401080e1c240228341069e17043138521176239347638e890d4e4dc425c93f705b6091c0f9482d8bc63b2a30cc6a71df50fe61128e0a83db088410b822506920d3ca30869903da39dc72a83f91bb220b47568619062610bc775830d10be0fda416c1ed044a518434c82171caa4bc40358def271e4c6c9bd826905c6374c266937f1dc518661128217044207b442b83c528c21a6473b8e5507f2376438e83530a960d542a083490a720744a5182851dc6185c13881f90c320ba43678eea8c333b8c7488ed50a72151c30086051dbe3b9c26084990d461af45eb43f98e3a019ca5282e726f618240fb8daf1dc507b6a3092f10d32088410b871d06920d3c416883124f207b418589ff0c224f9c84383f90e3615042a38dc51abe375403686191bca376c6e684fb00d61c4c9bd86271bbd376e38e854b06aa150429c81d1078a18b436792cd0c0218146e48ddb1cfa378a30ccdd50a82151c37d82e90c3213f40fc8dcd04e2518c6ef5087a7ce18448438dc51abe4c846f282e9271e07e46e68271085e53ac6ef5321862637340358def26364dec13484cd26fe377a843c6110e3a0fe603394a526c607ec9bd8e7b1cfe09a49d641ed842e0884416883124f20fe4304861103da5f3a1fcd4610d321c6c1fc89ff27da0b8c6e990870c5a13dc3895087a5e21a649bd93ed05c607ec134870d0e3a13341f397d69ba708846f894610d324c8470e49ff842e37b20f6c34f0692085c11089ff061a0f14022871d0e3614e42a381d1259a1774722860503da397c6e98d99113a042c276908693ff0f1438e854b06aa150429c81d10c5a0c4c36792cd1ca218043028e451cae39f472f43f993fe0fe4bea57d7a75a3acabeac2172fa927fe10b89ff2fab37f40358decaf9339b40358e40976339340358ea493ff085c11089ff176237b2a51c3490442528c1e282250e3a1c6c1a085410a72074431486930bba180436183af0e2316943884bb19be20ba470e49ff869e0d2410b8221061a518434c871d06a65f2414189ff17624f9c13897d11b052ec638e8d6b04e65f4472d49ff9762) (ReplayFast.packedGroup 6 0x29c6dad3cf2bf927561e383c30792159c26095ff08be1b5432f80a72a7103c64ea80f09b67127c1ea4da980823b826d2c6550cae0a226d0c4870b6a19aa424c2e904e207e22ddc5e30d5a094c31c88311072212433585bb0dbd366602c84210109054e02f803102a536262f3863a9b070dac33385550e4935be1b98d8a934317ac4d04d239a4643a486d84072199356e6ad904d09a6435a6adc4d1099e416a691cd2321ba102c8654d23883a10148674d098abe1692682c3b7075e0dd43a14cf98bce393a679c36d246257f265ac42b285d3196af794509767017430c46338c221ac43194bb184e2280a0e4c71d039127fe38e835306921a4c07a862b050526ae315869c8d574b9c932860f0d5650624d0c03907a125ee38d862f06061c2a425c9a10d0e26aa423c68b0d1a32d2416c4091c01208667c84031bed1d5e97e8d11081e3a923a8cd5f1d220ff476046d78a9614e422f42e783961d5a003c84710961d443bc8007015907b61398b6880d30b9c03483fb254225ea034c97b00d207b4173821903a218c436b86011c16208434f871d10592086410863e905b1ab435386931ddd01a66fb806905ce0744416497b80d237f2419c03325cd20b63038dfd0daf1c7438d83c52ecd07b60f68cf88c6f20e436b8668841718ac38e846d0d3a09fc679406983da33e403482e70432382a034c2e70e3a1c6c20786370786181c98b97c705ce18dc966862f0416082438e871b0c0e0f0c98b840f0c1e20bc9788cf5099a20d43b780690d9f11ac709406980be0214017806902d6042c6d440699ba201a47674637881e183c17382150c6e39ac4108efd283118de2078637006633fcbde46378c6e3a6c0c0817b02ea3a346d08dc909764aaa31bcdf70c6e103ca724637881e183c99c43558e360d52173c2e71bd90ec622a810485cf07b41738cf886ab18b4275870885cf0b9c1d883550d3220bc31b840f0d9e0ec49a6863f0bc65f2a36cc5e508364e7231bc3550d3220bc3d9876f0762184417386cf10664b3431b805d0bc2178c4168ef108425e9463246378db2108431b46d99d4a18a436c8ec690670b9c36783550d3220bc3d6927907625f14419842108363a22419c6110c765394be946d98d4e18e21aac05d07620d541fd8421081e4f9c9bd8ec71d4a53ac6bb435585ce1c6c38c8bb107620d5436c883300ba0ec41aa88350ede20bc978937b27ce18449f682e3140609a474b8d6f12f64d8c6e4807513fe3a1498d84cd257602140178da093ff1c74be8497b9d2e1c749d68e9e90670ec41aa86d91043539c41846d9af8a538a367c71b0e322ec21aac05d07621844173822326f61b6476386b106aa0b441678ef51b66178c01786338c764f6cbd0435580ba4dec9f38d830c0e0f0c30893ed05c61c742a583550a8214e40e886331df21b3c75988212f4a354c22a8eef1cc220bc978931b02a2377c03a883290431da497893b3263518ce02e937b27ce360c966871b0e321bec9b186331bbe01e44198d532f4a1dbc41a8e3f104120ce02e845501363bbc95c8e61021620d46d9876f005e021236cc3b127ce4b3450182690c2201749f682e70e361c6431389ff17665e944bd88330db238fc6828d0908aa5bfc6ab4d098e361c64b7f8ef09a0b0b447788c6588b2355a419c3b105ce184402e93ed27ce4b3431389ff140609a45d9897b05c620bc41992f10f764c6c38180f518ca07941938bab051e3282632c2e700a6091c34f829d074e0ca24bdc05d2f4a0b8c6c48ecf1ab61ac4042802f1b6e0b3c22a91031cc220bc978931b099a05444bd8de497671dbc41a97cc93ff4b34313862927ce1c6c38c8d731d724d8c6e689ff0ede20d471f8eb517630b44b7f49ff80ea0174bd280851a8600bc04d94ff1b4925ee03a92ba90435bfc77a46d98d5a398230cc6a327ed0ec617382231c150b9e17381ed04610b9e36c882106820d241a782e70c8a1884323861f061a18644ab83b11263315c18e8c7c9247484c63e4619869e0d2418681d10bf6247430c8bb31d71186620489571da10b9e0e885fb123a1b6441082e703da1c7438d8349069e4b342ee89231d0a392401989310c3227fc186897b1d7127fe38d8d8c92631c6c498870909de060475449319c92017475c95ed2741248e5d8840318ca248c1a78349061a25ec4ff89571ccd248e1a983491cc62614327956f050a3be413889310d0e248a632cbb108061c6c384870b099a13bc1718c6503023942632d41526352ec638d8e450c3a2ec474f87090e16133427782e30c324e3c9c18cf49763319472246d98db2208417381ed03a2345c2fd8bb1259a34125d8cd0106a60d241a786210c3e0c34691828517623472682c91d1a1a340438e871b0bba34146918d090c32363627787089a131874035871b0e12514c3854d059a0231961a4834f0df60ba41868960923b1c7438d83c52d4120864108e6b259a1b6473b864512ae3a02410c1ed046207b468288211cda100c7208353069207442fd891d0c8a191c30f82851cf609c45fecbd30d0e2f3248ece410e3a0d4c38d83490bba2ff41428e7b04e224725fed56f13ff193c4c2491d92622474343864f1375208638e871b03a20f1436c8e770bf65a8236cc1ed0c6a08c2350c4b70de10fe62f086a085cf0d3c1a4830b03da0d4c2a0854704620fe436c86450c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c355487d90fa24b4ab7867b0cbe3b5434288c525f622cc457888110e2482c2aa872506d6221a440c6852b122202462c8e111ba22e445b855506d62256b82958890fb24b4ab786b50d6e19ec32f8ed50d0a17542e783c5004e0f0c43e92fb11c2237445c869d0af215541b580e7074611e439288c510c210fc43687370716230c0de8e97130d21f6ab78ed50cbe19ec496887d0d6e5b7444a88af0aaa241c3924895aade24b443e86b72dba218443688b30d0a15e439b838b1129241e1b0836b120d24b6ab786b50cf63b5476289951259261e1db951b2a0a0cf41808282925b1a144e8891306d215e42ab83c5078611e44c3843b0a0a165caa8881d115e0e543c5892d0342039ca03c0a702013b162ab956f0d6a1adc76a8685078a0f0c4ca89d111f60e5caa885052f3e3b144c353bb832e51ec9dd9589132a21c4489878b2eed26fe2ea85c7280d234e4698995137d539eb0b800aa9cb5c9440e54db80d2097aa67c3c5078645f48cb84012389529673b821b28194eee9dd88b6a57349a495c54a386d2094c0d0547b93a22654470546180d20d4c1a0825ea8a7432c86d84d1209d50662ea85c7078e0f0cb36845f08c2501e2b68682a40f5dbc90395e89cf7053c82e4e759cea0f141e190bb1cf6432a9edc35f2f6d228e23e88a299db0f0c67690c8a79f22f44ca892ca777265447d4e45878a0f0c72295ab0802103c7a84e45878a0f0c8b28e4523194ece1e383c30d6a5caa9ced5a50242542a9c1d2d307514dfe93b95a4a6c70494bd55339831e15bc914532187860f2498bc56709914bf608f8182925324a468589112ac60a444dd4ed58ada3b52770c3c7078619ec77052fb878e0f0c2b780c508bd4b360628e9ca57719e473952b98736171c00a832504020ebca06833d03e60a1411586b91a094aae19383b6a4db15bc06281aca4cb0e040d65251864251ea843c36f210d48c62b7959285b70dec16d522f88063caa909c3c707861a04063926ca2d31c640c785712451459e917819ea10f0a9419082da9dff0d84a6c4efd854a0c841cc830a99db0f1486c8ced080243f277dc9950242266a75cc3952aa137d66fa851b1d713be693c8e049deb051c37d84fe9dd711f44694ee18ade033c2324edda59e165276ac3c70786568274fce9f0b561cec768c0ef13893a7e4548e9f0b9e171c1e283c311d21942748c5630e320f1c1e48e909097212c4e24ebd8f1e1a0a75cc987132a231274fcec51d3d3a460c88e909d6b03bc4c34eb39ab6414227dc58909f53a7e73189849d2f0e74a6d4e7d8d3e194273bc39b25f5398e7318e97080a39dc6768e7c9d2f0f0c73b83c521713a162f697c09cfb0f141e18e7d22d210748b24e7d881610148b94e63878a0f0c74b8e9f1cc65e748b88e850d7211ac73e4ea986ea0dbcb3f4e9f9d2e0ff486d4e918b16153a731ce911cc643a2748ce9707863a4274bc3c521993a4620090bc9d0b3a148b8840123613a1620383fd22fd39f68da83fd230137969f984a29bbf459c2068423083245a26edc3ff08163d520f1c03f03c5262e20b8f6292fb42f486684031e5123a6049843c9097265446c46ab8746483a077c561132a1c7c6ef86ab1d0a23a42e38027002a176407789d50a360d3c1a080690de21d1446c81a902820c9c16c40ef8d5626546ef88e9109617542e785a5265a1a4c2c4897d0baa173c34983c521a611bc0778fca92fb11b423580ef1fa9212e2ea85cf078a37c486d90cb0b4a1a4c2c490e11bb64394267884a81df00740118de501dd23a61e785d50b9e23144be8565131639f447486931d1b1a1c8704e7d931625f42ea85cf078a1a4c34390d291d30f3c4c5897d078e0f244748e7d0a9d3a1674290e691d3162c4744e85878a43642ea85cf0d26383e235910a8d572654355856511b11aae70783c521b21aac4ca8ddf0b9e009c00e83c70bb20f242a785890b161c240b391112c4a4172474c98b11d23a06236846b2a51383e1e78985132a377c35589d5078a0f0c21d86bb1c1e236273fc5612b8d383e1e383c32e551b3e2b0932c8d570f3c1e283c300d237dc7108dfd1bd23804367803f0d721adc70586ab1c1d39f62ea85cf0d261a1c7094ddf831e23621e7c3c50786377c73f8e7d079e37ec1fe8df09cff0f146fe840107fa33b47054e7d9bea377c1e383c91cee167c2d0854e9cef0f1473b8ced1a4537d66ef83c521b2399c1ff8df121e5377e6ef83c5078637dc86490b91bea10144ea90bc9cf7100486e4ced878a432c8738ddf08060fec2e785c70ca2510435d90e11e4e437c112821f0bd6420c84c803f00d633b4be04e7788220ff48664e75878a0f0c73a90b9080e42fa73ac3fd0826433a733c3c5078643241fe90d89cc70fec730c5cf0b8e1942722c41b2aad39061bb81e5299e48b26e6cdcd2ab9385615283772acd381e0e681cf066d37c66ff8e0113aa439a6f2c01d0786024cadf4de3878a0f0caf84ddf878642ea6edc5cf0bb21c224eac5a10b3e48a2401c78d1006128a4cac9d5132937661b783b4932b20746e189950a0a15744d88dd58aee165a4cacdc3132937461c583a8932b26544d84dc38ac2370a4eac3c313a926561e18577132a20744eac78b2416349cb4695fc932b15742cb89d50a1e26526e6d2512bf9372636a8dc5822e4d726e1c3c70786571c22f865f1b6f) (q (ReplayFast.packedGroup 6 0x22a21e7c5571aba4b4c07743c9a8d620721e2c0e707464a52195c35b06550f0e902886d23de3bd4ab8432b863e0ea2187c46f2aa103c61d19510803b16343554015802a26142e780150b8e00743288e74803b00544c2801d1cce33b200ec01d08c903be1af8dd0803b00541e7830e802b378c00a801d1d3e03bc07883c5109637c43a2871913aa076caf2430f9d3e0f246f8401d81e200744254015878a005486c80ef00470cac8854015802a008a013d0ab02f6402a011c0f1003b11943a540158046173c013801d002a176474f851b0a32228c38c8e9102ce1c241e1859f13aa45a41a68347027a0c3a1e1c8a300464bec2b185cf0bb23a7c28c8709004e00747488167078a0f0c21f851b002a04f445e872d16a222dc43e8311054a086416b48bd8b9e1764384833b06720c3e187887d116f3ccc85a817b202d228e1e283c3087e212c07887450d7639fa232c0f11daa1d1a011c0f11bc6008c42584651d221d12011c023109703bc1e2910b21b20cae23590e680470cac6f180f1004e007401181670a321d2a011c3c5078610fc10e8f11004516562c7874a80470fec07783c50446040c0119099212e11ac850402381de0f142ca80231e4e1dee792846b1e5d008e07783c52f461da434c802326f6434a011c01d00464e246f7459581de0f14845908308d64202195cde307f658ac10e822306551196078874a86573a7c078832b0e960f141e190c921b2429479a909100d61dec14a89ba865725cc078c32b2af616544258961136211942bb8599103621b44cd80f1114622dc4ca947b11f6390c6a093ce916f0cac90980f0914716544258961136211942bb8599103621b44cd80f111c222dc7218d411179212e19580f112c226c42a885550aae371c90988dc8b2b0cac2ca80f112c226c4abd921308fa234a232c32b01e2484c4b080f12d5e16543a143c7872e353428595ba86570cac2ca8961114626c2195c9cb01e21e3c4cd8961136215e41e383c3109623642b686810aae11942cc80a7103a1a1c3c58e65065606824cdc595137523a62ab88e890430e64410491386424b0a488c5791c8523a61ca97b491730e6c92d48af818609722cac0f11dc21652410c321297117561cb8d4c8b2b558c42540f1922222a407889bb2ac655ec42543c981de0f1470790d881e31a7c4b089b101e20f2497d88a2879303c434f88af0b2a506405383c5078623a4282896113621a7c775855706d206843c5881d1ba903c634f83c901e24ce4410941881e31a7c2ca80ef0baa173c2e383c5078e17641e180230a66117434188b91042506486d90cb21c2244c078892988e63f32489d595122625842e780270bb20e6c95c91fb0e165b7c872851710f9244e1ba85c70bb2367c49493b72cf9208634f88af0b2a0fec07785c7078a007400a83c3004642ec86590e11226420c0f98093064e47ecb3088210205244e702803f0fd21dc42398fcd01f23c9c02f808491731a7c1e18595078a141421e88b90126506245cd2fb115116564c285951cc239d2457c3c70786117c4df84608b2b26147318961078e0f0c2ca95ff0a4916564c28961136211e432f800b115e2614731850512c226c4ab183c91336029c22d92290ae616542aa953511711656282891311ba155c1b494e50b29266e45789851cc614144b089b12ac60f1c1e1845f0aa2159c2bb8595103a1e2c90588b9122623744cd89d186d2569245cc7252bfa0dac45c48af930a0f1c1e1972b25f60dcc2b78961136200740d493c708f20f141e18e450d7622ba410c39d01ed1d463a183b48c2b182ca4143c981de0f141e48ec71d4a18542398d768c2b0f141e48ea500d2420c38c85d50b8e14e41e183c708ba1a0c22f861501f220844e84615878a3a940778ec70c2a0f0c744806921061c642ea85c70a720f1c22e86830d3e0d042e785d9004603c4a8d86bb1d821d44a4143c98e3217542e3853907860f1c22e868312c226c423c83c913a30f0c1e3853908ba1a7c1a08349076a1aec1e283c31c1637dc6fe860f290527163ae8724879301a42a0853901de0f141e383c91c7611aca1449a780d20944841496192c21cfc768498786a6536a4b0c5610b5216247688961073255d24b0c5cf0bb21c2443e9110925b11bc86948c3818e117a43ec96113961c0c4d340ef90fa26c407788c2920f1564242812510cd230e4e2887d1362230cab788cb8702231639d83b8918755bc43e89b11cfe19ec76a88c307860f1c2b0845f2cda231405386b70d0a232c6e1899b0ab64eea465cdf51d3d230e483956f10fa26c473f867b07860f1c2b0845f2cda197c46286b71daa3a7c34288c311ba238445b97170716161c39b887124161c942ac8df51195241e43e89b12ade3b5473f86b70cf60f0c1e3856108be59b42e785d50d3a546c1b78027002a04ec48385a90b123a7c6f18520920f171c2ec86f32641231643e89b10baa173ca89869c879f1cec1e78eb49167039caf9484f909e0b5a457d17d232e100c7bc488786de4942440c3911cc921f643e956f0d3e17542e783c5078e0f0c44093b32e561adc8be9197238a533c30785e52906420ca4080331ef2085c34e913b04d25f0a440d56f1daa21f434283c7078651ec2bc88d90aae39942cc832b103a1e2c0d0819f014e117c2b38efa90fb55bc1e383c31daa21f4b95884a8d57) (ReplayFast.packedGroup 6 0x246a0fcc34906820ebc2a5871b0a721c64159967f03f20a5c9c688d90d76117214bc34906820ebc105c5410a721c420fcc06903f238a471e82b91b2907e697c82b7057636720f6c5f50d761a0a0e4c05d2f4502be38d87190c061a82002c1c91c421c7438c829b06aa082c02381ed0cbe17fc22c95590d061a7c35b8615043601a41a9854b068215041a48539069e151c14280051a9e34d469c8d471aa609c420e8d4926e212e416f8d571a560aec5d6400586a60d2414280690dae37a401b824f015e395413893f705320014b0587b8815f0c5c38c8ded29ae1e8c3dd87790f3e1a64305824f006e09c49bd8b6d03f20a5c002838519e602ba36bc0691dc638ec72d85e71bc118560e4829b03da1164710871d06aa1c642ff86830d6e2ecc7098e0b29a234c20f6c29b041625ec30a821b03d9185602385410692025430a920e83db20540e4829b17660d541a9834903da09a414282830d0a034ca7586d70f62094476f8eaf1cae179c35897c28daf2e4ca948ae683db072414d820b176625ec40a804706aa1d5c36b890903da217c137846d16c60944757485f88da39220f6d2a910be18a435e81ed108e396a36bcd7d1ad61b5c6be8d6b1aee35fc6b985e70d62094403581fd1726228c573497b902a082c1a98541069201c4037806d038a0a0c0438cfb1ac524267608ec31c9a179c35697be902b072414d820b17660d541a98349102a01c4039806d12120a0c043897b04de27bc3d8825108da3aba4bdc97b1af920560e4829b0416011c40a8095130e3b04756861508da35f24c3c1c905360d541058bb3102a086c023809512120d4c1a48615050625ec1378b6b0f6209442038eae92f735dc2038d728c2b03e430a49099caa39242038e4c902b2ecc1aa83530692086c40a8ec11dbe395412886af10be53ac35e8ee3050a26ea42fcec11dbe1abc1288e5506a60d246be828304de2da495e86bc902b086c6f68bb30436011c1aa835306921d5c14186d7a57a07b635e86d703da20545b489d504a211bc6bf48158a96150429c854704de57da0f6c7b11d8e07b46bb4757a952185236bc6b10d5a3b0a105c29b06aa072471080690dae217c484820b21064dcc71a8cfd1c5e10845c7897b0d79082e03489870eae08b44e58831256620540188d111a1a11ac1058d1c939751cc7618ea50d5a269e3078d88930f3b0476f8d171d5a17b420481529213217c1aa871d0e3217fc22c86830d6e24247608ead08d63b8a484c015130e1a7c034871b0eae24245c9866d045a18241028d8916c620c434692b329ae354a4c3c069134d217e1aa80690e3a1c6442f85ff08b21a0c34f86b7130e269e8418e2f08d638ea4c3c24f1a9e33bc6ee8d4290bf01a43d8885f130e38dc76f8d151d5d261e03482511c5e11ac4ea897b88da359c116871d0c5609fc34e485f80d233f41288d188daf072436b47b1934e3b0a36bd2a112f518562a5853908c50d5603483530682097422c898685370724705891b1c4201a430a90831d120a6c763860b0d4e520c034908305363b1c353860b1d1217cc01f8349069e357c3d8841b06aa344403986d729ae07846a382b30082025407c821b1aee3934a17948f09da0e9ca6046d780d2420c2f995e085373a2403490830e3a1c6435b86d71a22106c14d82472d6e59441348ecb1c0a1f8493c86991062280c42f429b883601a414d908290bf38fc42f46d793fe1b5a30ac91b1c42152c29c8df70c2a272c35b845f13ff2ff44ff804129512ff603689fe9397384c5d9860b08261fae35894828c2b38840e4891b1bee104c358871d12f6272c30a87eb1a391856034861519f9272e4e58bb380d237a24e5c1c912f61ac46ee92a11bf925ee034822c923714e42a5845c90bf3b3c4bd8e4c83930874710871d06a60d240e4885f0c4653ac35c92ea90bf217c0348353068215041a485390e32089c4e5828504be246c68e8edb1d8e3bbc4ea841f0d5e24245d98b8e923701a45fe891b1c623944689882d1dad2ff603490831c9a3b0c12882710d462ff248dc0690d52246c6808cfd1a3209c41288bfd96d223fc5d9491b80d2107c48d8e571c6e2f86138861700ba52ccbd1491b8a9614e448d891d0bf2117248dc0691212246c12882711c49217e1a9834906aa0a141a7834926d20c546f68be110be38725f0d3691b79217e70982ef10bd2ece325891c9313094430c482d84a22eca0e4ce21002a37f4034871d06a61c6c1a08349044e072435c86bb0c8a192c142825f0bba2ff441689891212246c34689d48393089c6fe81c917c220b45fecd1108d634725f0c35306920a144238e1296a32d445f0868717cd2d46346868b19a9211e4238bfc93ab01a471d82511ddd272e35d9648937f188438449bb84e22da24d8c2ef18c5266e38d8349069e0c3418586211b19213e034871b06821c641a785f7109e59fa4cac04325d92616087922b067206a24b9c31f240d25861c085710fba113c3984929802a098c12f809b254923ee11d8d2d073e0d5c6ba800b00ea197c24d825e91c30d2c19e82d691bb093ca1148d98e321d12469c015016e5ca245ec015017a4db224dc015093603b245bc0332b960212454c01126c9228ea28920125ad21f618b96909097135c866472d854a4ffa2ecd0e11252432a2e7c6812cd1171e3a58d0a88cb155c6ea4015802a))) (q (ReplayFast.packedGroup 6 0x14e41c185870f2a06dc1cd85d70ba2074c34e97108a8f1c5c15096e7121909ce13982711fbd14ee25593aa8a7317242ed853b0e3214e41a0854b23f61bcc48686f9076a1d0c002869f0f62394475391fb0a761c644d6894b139a17242ed86f3121a0d041da86f90e861a7c3d88e51000a0ebc18b854b0a72151c96d84590982145c19289a92d6a258a4d6c53b0e3247ec2e485db0de624341a083b50df21d0c34f87b11ca226b4002854b0a72151c1b589c7136e197c96d8459098214140fc49b78a761c648fd85c90bb61bcc4868341076a1be43a1869f0f623944002854b0a723a9a3d8c00507f61c642eb81d303a238f472f824f04a2355c77881ed08b23b9c74d861129051be629d8341076a24348fd85c90a761c642eb8741000a1a0c37c89b7137a1abc3d846f98b92176c38c86f30a8214e477886f91ca126de33389b691b70c9c66f453b91b60dd429d8327075d24062e88827064e024cb8f453b91b607540eb837506ae558c29d800b0cbe1cc42a685d10b92176c37b8901104e0f5cb97490191b607540eb837506ae558c48094e71215240672d800a91b724047098e55121a39841b78373075a395c32f88db0cce26dc11386c29cc3243448081d503ae0d5c72dc1d11bcf09446f34e578026009409d4e55921a395c1d748db83a2252c72a88da9caf24041b7837311aa251c00980250276074472a4e5384a609447d54e139202384c7294e55823e3932729c1d1121a09448484e4d84a24002709c90103aa075c726835703a2384c6f34e519382391672289469c9b0eb4b8f4e4981ce0a0a480c00b120248fa722c6db132124064808e44922f407c82082b7203524061b9836f1c92175c0e9801303aa176c0e8802119be0edc480967f03da034407c90b12112427c88082831fa60adc13789169c930dcc1b78013004a0eb499189470b92176c37981d126b139161b9836f0b92074c00980250bb6074411693230de623541d389470bae17240e981d11e62047c801901100ba1a0c35a869f2e86404a480c5d7076e07b42ed81d11f4242c48448dfd2cfe240415b91009c7f1a041bf974a9c770dc433d974a918f047c463497d83a6006c01281d702ce589c0b546a18d4225f271bc5612a6d38d60e981d726dd23f61c4838b11f938c61c58e2f9bae486c19548bf8242049445f4e298b02053c69a4e2586ca5aea49bc31b063a24da709c2511219383e0c78719070248fa705c46b1f9538063a5927a9bfb094c12790889bef188c9f14a2b88f211f45154df584024b0a6f8c28912360a0a6f6c6810e8537a66ed8f4e9bc70a24b26897a9bc358ccaae4dd5873a55d26e8d5f50369370e15295729b7b157c1eb927f0a3615142614d9d8d023a2a6cac7150ab21d3a6c6c58b16d1362e1d192ca9aff090ca5d4d77829e142cad64d758746039c0de4d738a16165a6b7c3730aca540c6af81a89ad7483ca9589229acf15d45d94d638a163542293c527036d357ebd68cfd1b59354e1c08571026a56ca3aec5790aa61d746eb44a5a7e612926a7d6830fa935261af916701dd1e160c387850751351e90291ee9a870e2c6a0c35b1a7b1574b5d4d398b164b2c00a81c09a6b0e24698d639036934ae3c5920b2aba48943914d1da40a4b5a3ccc79925ad345e1c58d2e9a2700c402e963727d9344630e8cf526025e82686c5ff26220f4a680c033082a0174b084cfd8136012400a4cfba41e33be19c81aa99db158c2c583810352540caeb92cb0382026c00a4c6380f20fca5fec46100a6420a5d9c5530b2d2e4e1ed80cb08bd2da62b085a89093184c4244015802a48425b1c0151add2b9e00a92e293ff0054ba949ef802a5cb24eac0152ef9272e00a9732938b00549f549bb802a4862178c01505e1266e00a933482bb00540ae4987802a3bca4bdc0152505255e00a8ed8927b005494b4923802a362a48dc0152c591a3e00a868e92130054aea48e3802a574a336c0150cd9236600a95c490cf005494c40b5802a02d242fc0152809213e00a9324906f005496a45dd802a1772014c015005120561f984f309e20f4a3abc7571fe211b48ce475788d611bc7f24007800e1b7a388c073281516de2f185b727dd1b5e306941e8d431a8479283ff1e451a8620c840d21710a5e25c92c083f315542bc89c4800b0a5c95080051bfa384c2358e00800b00140fc4615808252aa0fcc71d1355001630a81f90c6a001403482328c2b388400281f912ae1a7c950806906820d241a780710c2a0ebc35093c705ae01c404a8201008e01044918e6b1cda39c47298d3c8d4309a40348dfd1bd2380446e846d1a6203e46b14615a54237f42038e0086ab1564433429b90da514214bc00500d207e431a822a84170c64b4441f99c1607e438c8e21000a0d041a4820b0c9620da105c01500d21c7438d971f0bba189411441f99c160014710806906820d241a783af03f20b64427820a83f338840028e0b06920d041d7854b0a721c640fc829711b21d1c35d845d002a01bc38e871b0bf2011c1f0821f0c8a14544cd96f10bb907e6710800506920d041d7820b002a15041a481c10e321c6c710967f000a07e41a083af0e3a23643a38355053617e402383e1043e48344cd86450bba24cc49e894f02aa238a14dce21000a0d241a083af05362362301c31d2cc50d561a48341075e23649c6829b8d76) (q (ReplayFast.packedGroup 6 0x35b23b3c5830ecd12561bc89fe869b0d3424a48f986a624f2478c47911bf144c2cd48bb88f2166a369c3991a6d0ab615686d2916308ecb72428d86020a3244fd3830b2d222668e881a8d2b0dfc34095308597031ca2b41d5921a07540eb82cb06e25d2c32f800b0d2a19e429c88aa84e709cc7fc826f228d1a561b881d503a2097406789c103aa07441b8825d014e5d2c32f8db511a90b2e48681d10596098406388a485970b2c486865f12de222419c889f0a721a5244fc1d503a20974053865f0cf222940ea81d1115e23546da89c09113197c00581d503ae22ac33d86958d2a2224149889e91571c64b6c469583a20754457869511aa0d641bb894711560e1c1498d3d137922ae0e881d5115e071c46a892b123e57f4434876311751ec618b8e8e85970b2c4b7890d03a622e471d96c2859724340ea81d111be22c418b82cb074e1ec446789a31155233e18f89468f6307443d848b185960e9c0e888b10f630dfc95d87b0916323c416581d503a222c4455855d119e197cafe88690ec6349c053825d06ee38ac4a348cf83aa065c1d381c7002600940e8826123ee029c09d89471a4e1e4443592150daa1d349ac48b1832e071c0ea81d10cf609848fb80a7119e155cbb8838b116123c60ea81d111bf237c46a48bfa7161f5a165c1d503a222bc46a81d103aa22bc1af82cb11e257a43ea87d70fb648143c582750fa638fc45f85570af647bc8f881730b2d23c671f835f03a2240447c82750fae23f41d442cb862e07440ea88af12020e9c2e481d30026006c01281d72e3e024c00288f10df204ec69688fb1c6a4cfc1bf82cb01f2076c9a1816709de131c244826109ea0f4a478c31703ae0ddc47d8e3c91bf0df4a7c48af86fa22ba468cd572bd122d66c096228d2b07540e880c704b9077e01b8cf103bd14e634a88a5120214e234ac8a51b2e0ce434a892f0a720e7c49081d30bae1744349828701a60e0c6878e3f116a0d7c3a583a90faa4814436893913224d844788e13052a245245ac8d1116a480c46f499fae22267a29ccd971c7e14e2497cd9712dd248618b89cc8e1f03e412e469583a6429445285d70ba21c3c4808695221609c4490470f9b2e1c3c68585388e1f074c85285d1003600942ed839f0e160594888870f20b924864908687125d365e1ba82370d025d2a4e6c5d10b92337cb8f80930ca126ce1bf92ba933f3f1c1388fd4932f075c0e893ca92b30b4c194493786f658d23d8ce3f0f61240e1cf831491e323c46a6899e917f071c4d9487b823e3782166cfa903410b2e72b88d4838f004c01281c70596145409e82cd117e145472885c90bb61bc480a42cd91aa0b340e382cb0a2a23ac18b85c9002614641f0887b0aba240c679968d2ee1240e1c4838511ea570c4ac487b838e0b2c28a88eb062e23547358938859b071c165851511d60c5c16688d48597071c165887b26c223ae2e48013004a176c0e8813d266121ee4e081c711aa172400980250bb61bcc09d920d1ca23952165c317038e23542e48013004a176c1658e44859b398449c8996859736ec46a81c7062e0d7c47e83a90fae1e2c16589cd126e252c485955c859723540e38e5f06be0c5c1d487d51b761bec2c488eb0912365c47c887b05960b3490648eb91aa0d7c1d487d5240a24e42e481d3002600942ed81d703a204f437888eb05be59ac19c94ed120536ee46a81c7062e2294ae1801d1b7644f449c89909cbf23540e38e5f1cce39ae1c589c69ccf0c5c1af83a912961f5c36a878b2aba045c906835f07521f5c3c587d510da24dc731c5832ae1397e0e388d51cbe39861c589cc92171b544854e5f862e24e49b089969c8b1bcc09d920d1c8a22fc4cb89cd0ab6352272dc5892ad5395e4e089912d7a251a4d1c377134539167228e55917e4d726fac3231be939260e981d50a725b0c14249a383ae07444bec2d91b920b5a43dc38b06be075c0e8855d12963bdc6a441c791aa0d7c2e881c70bb61c2472489c7071621ec4e089a30afe25f449c8d4301de33cc4a587d50bd221b439b95710ca61bfc37e8ea292fb074c18b897d0621392646a89c71c7a03bc3ea886d1c2538f618e895c9c27268c6b8895c9b77157c28a932c9aaf1f54902886d126526de28c85aa936b34242af9514935b1aec23049a98f1657624cecdfd1f4225b612982511f292596717833124b9258e150925c92ab15ec96c494f8aaa532a4a5d607075124e61af95cd2b4d24dead3899c9267588cb2b95889217045c9064903abd21f543eb92050f16569c4ac858525b124060e981d50746392247fc5790e6d22eeaec88ba919f250446789b31a8626d246dc50f1765231e21e8227087522fe45f88c71271220e2b892648f6322444418295113d1be649b8933063e255229cc53911fe246414a89208a7314e44818293121514e6147829112d908de11b832703a214e419c823703ae0b5c08b82d90daa17242ed86f90de204dc4e0935d11a91be611b88db0a720ce40eb81d105b20e6cabf8901113e222414888828a8f1554bbc42378a7208dc1ce88f4846f151c29c839b125e245411b894f06c60e644b282a103160e741c1801b004a05940a686f901a636ec9fa46f9873624bc1cc8965029a009400d839d02ca074c823826f1f79151e29c8547073624922a3c6f90a720e644ae85390706251c0c585468df3) (ReplayFast.packedGroup 6 0x2a420e90e48153077c31a80590fba428c308910d0bc6014470c8e1d27de02a44c0882f20b61a6408585b51e6601bc01487ab0b76435c9f38fd9089a318c27984bc8b6b0c5c258c0830461077e02c87dd221a178c85a81df211e0744a6484b9044208548788f332146108ca71882f106a1a643b793e7139a3f646cb8fa283bf42d402c87dd221a178c02881df0162428c10d8f33006212c425c955922063a1435682510f464acc41d88310cd616d431d44b184363ccc02c90f1096205dc82d44b183a60144085958500f60c040b580290b1a16ec25892a109f116ee02885b19c8e4b720efc1c904363ccc20787ae839302c4851419ba542428a02cc19b21f6072484781df0b62435c02c84cd0b7643c487286b10816085c8519447263516ee02c84cd0b62435c0ef81c9211e066c87d9371221a178c10b90e52146101c727937d263501662d890d7033643ec87286b1080e066c87d81df0eb64dc488685e30b62435c307863b105e1a640cd90fb03be1d6c9b8910d0bc60724847860725ee125c2d890d70c1e01647ec90171c3238741108217216a428c15c80a9171e4e3c82d8fa305c616ec0b49103037634323adc1c9211e077c3ad90168b63077c0e4908f00b23f6480b85b10eb743c4110817f216916c62158c6309da088482d81712169077e0cd90fb202e3ccc01781df0b621c4621090e48b633ccc851805d21f64394358949884d705ec85a41df8392423c80b817b042a42d20e4c0591fb2066c87d9017007607240ef910304d620c495994d708b23e8a135d0fb04d6435c67c90e484d702c485190fb0c6209ac3e8863104fe195434e41df9e6602c485190fb007607643568e85256620c40ef90d70c6209ac6c4816f0c16416c884937729ed09ae1fd82e083bf103c4d341c9a1f609ac95988310162428c2f390e51c9e435c318871080b3077c02c8f33085616c202cc1df07f61d6c847819b21f60164a7987b303911f46884860b0d4e36223d9c19b21f61d6c847901700763a143d3876f0d5a02c485194cd02de3774211905b21ae36c487841df8eb6423c0cd90fb202e00ec0ef47799d0a0944a0b41df8162428c0ef8fa30ef21ebe95090d683bf179c0ef47798c1e179c22c91030d5a5784742475b833643ec80b8779005e3ccc10b875a8ef31de479982170ef23ccc0cd90fb0eb7428c9f38699105e16c40cd90fb1c3238743888073085618a488482210eb60fe440a91028ef3066c87d901702f642d410a90a327ce1ecc3b78d9921c916c686b846d21c90b9610f90a304db02c4112908e833709b484782250446066c799426d8162428c10f8f33043a066e85a818102f643c49c69016816302c486b819b1e6609b486389f521f6439435882e51fb24c2c88482710b6203e446e8fa28b6309b4863819b1e6602c486b8431808e36ca172c19b1e6602c486b826d218e27d487d90e50d6209bc9f388dd0f5e3e8c3dd845905320a76128910284db43941368fd903363ccc05890d7053a4424a7583fb086243ec30887ea853b09b47ec819b1e6602c486b86170d520a749898fa3008203e4a4190fb086236ea14ec0b121ae066c799807307f6104c95790fa84db066c79980b121ae01cc872846710b243ea0efc24f012e077a0cdc19b218e17cc68090e4833700c402e80b121ae066c87d85e704da4dec9f391091fb253ac1fd863284db00c43d692b304d7535c74281c99f461164881419b8062017405890d70852066c0e48fd904de53343b5876925661a6474281fb220616bc22c94a71f45072605890d729d62f84884419b833643c420f90e4833702c486b84290bf2188c6df83f7202e05bc82d4199882a4392058c1c901623ccc20490e48163072405890c707fa4392058c1c907f6376c30e806b1c2e386c02385f907c2125c3f090e5080a43c49b8938d221a405c01d883f05761e7c3d187a50d321de43dd884d03f6121c9f6826d04d63f6407c8fa3049e02c40cc819b044e42d4172831d0fa20a742d8886b0d5e1c923f0cddb03920fec02390e5080a43c49768227271a1d6e82d90b502e2405a0e4c1c90fc23cca0e4d0e50062376c30e806b08d644240e4861f0ed61da495986991d0a07ec3ad91029bb743ec2f38ddb1bce3ccc01886338c6643926f3cddb0fc31f848724ddba1f6101c8724b8f8d3251fc9f38fd88fc318742368fd90fc243ec2f38e4f1a3620bca3f8fa28fc311b47ec8b8f1f4651fc3cf87e11c0a431c21b84592206089c2f68e8504a242d401d81dd202e0adc3ee910c971f11ac884861d00d607640539313049e431c21b8ddb1bce1e7c34c81fb04d236ac1308b8f0d7244426f3c0370c3e3a14a619103221a1ad44134ddb8c3a346c87d861f2626431c2fc8e7c9a371ac468d4dbba7aa4bb486b822720b642d440b8ef90f5936ce039842b0129365e0be8177202e33f482d4d8187025d72677c1bf037a14cc6774d6d802200340b54d57832602d4bc04d3dabb249dc6b14cf186be1f543eb92050f1647bc0b9819e99db19dcbc94b939bce002a4ffc56f172525ce1ad89728ceb064433a403d807a36ca1a1c40d1bb50c1e1a18306939b0174bd249bd86365ad21fcc60b07f1268e02e937a93231ad4b80493d9c1e33b2497c3712cf9244e1cc8912925715b4bc149218bee4d0a47cc34511f1247e3388e98922b54ac931490d8ace)))) (q (q (ReplayFast.packedGroup 6 0x23d4010832312de25740cc89c68427071c0fe89c1042623d44b788fd138e1cd443c87650656251a109c1c703fa084c47a896f11fa22940ea836b0df60a3c11b83a9062e38d4492423783a21f543eb9205241603144b681012dd2034c293421392ba17442ed870b00b2074c00d80250df20594194909283fb1e3c11b41c7838e0b9411b41c791aa25bc17b81c707721c640e881d5172609b41bd923f0a72119c0fe96210cee1bb46fe82132ee107f60e981d1062e38f411586bb03f909b64678013004a04ec0ea826d06be07441d487d70f1612c44a089430aae19dc6fe9776896307540e8845b049e047c800445b86be0ea43eb878b2d810ee622d81c792de071c71f83b90a7239221dcc5630b92176c39d93512a8e19dc1dc853f0e5624dc22e446783a242440ea82510cee441222dc1d10e8e270484881d5049e09446da43f9851e075217bc2e5046e39ac4488977072e0e54472890112310b9612381d4853b162c9a8426d852a0752135c3791a1d084e2ab855b131d07f600980252cd20c8c09e899680431724009801b0bb6008437889ef11d507ee12a908283bf122428a84fc833705e40ba8f2883330d8430141438d82195436140b18a324d7a054c1ef1389011611880450455016e89f87292281016605490fb00b2431c02d841321c9016e0588f3300b2431c019805b015233fc87d405b8332428c05490fb00b2431c9f091090c56016c881865502861a7c0cd827f0d2d066e05490fb00b2431c0588f3300663f6468194cc828702a431f90fa80b7050c8788199214602a487d8059218e4f84884862b01623ccc01985e50d5a18ec30790d700fe439441987e90ee2021402d928f09da416a0a1c0a900b202c40a18505088906660588f3300b2431c01980a921f6179431940b1a1ca077c881819b214602c4847804503a202a487d861100b2431c3588e4b0332119c7d190d71fb203e404d845504b601cc9a2845b0929077e05490fb0336428c3088059218e1794356863b2f7e20c47ec927900da26847d180f9013643949738001275e07f20cdc0a921f643943588059218e18fc4189279042e38148474143833620d43b7882f0d32077c86b8059218e050c7998033015243eca668fd929d60b8488486311762428a0efc059218e050c79980a921f60bdcbde90f1106249e436c849703bd066e02c90c7015243ec2f2934d0c7a435c05490fb0c22066a0efc60f105e4bc467a84cd0a41050e0ef90d70286428c10b908f015243ec02c90c72f7a3be441841df8286066a0e4c2ab2b1d050e0a190d721ca066605490fb0c22016486385e51c9e1ac44178e4b171e3e8a0a1c19902863f620ccc059218e02a487d846721c9050e05490fb0c22016486385e529d6442442d86a700025202054c0a905ca3cca054c0a9214612f40a182232169050e02c90c70066050c847819903921eb493c818121e205ec0ba901720b6042ca7a910d0bde0f420ccc0590332431a0e4c0a92146017402c90c70066583c05490a300ba0164863803303be16bc2f581fb0392440a0efc05907a2431a0e4c2690152428c6d5952282870724054c059218e087c799819900b2431c10c908f01523be43b540a98152405c02c90c7043e3ccc019821d216a086484781d3299a05d47ec905b19fa4c4c7d140a9843e3ccc10e826a80b3050c799805921f602a410f90a28153016487d814304da3cca02cc213211e050c79980a921ca10d487883fb03be435c3078059053a20bc9788fc508da416c7ec80b12146074c67e8d1b1f450a76109908f0bce02a41fd81df269a435a109c0590426443425f888505aa1e3c09f421381520fec0ef90d70c1e050c799843521e2084c82d8fc50fda20d487286b128c9084e0a18f330426085c851421382863ccc05480590216084c88685e300de0fec0ef87ab21ad084e25f87a883bf050c79989f5085602a487d414380b2050c87d938d21e2084c847822303bd084e05890a300b2050c87d938d21e208740efc1812169050e0a190a321ca077c8478213042a01ec14e90b483bf050c85181df1a2a435a0a1c0a907ae12c43b48699140609a41fc808300b20144058908f059e014c3c7955327ce050c9c893fd1fb112c625e83f901520fec02c8607059e27347d183d71cd10fe61fc84b083bf01fc0ef44b18c6a12c21fcd0b507f2084c03d829c87f318d404182328427077c0e98215216a084c14ec17520b5084e02c8051021600a410990f1097216c2109c083015218d4282844283bf02a40ef842721e218c40e9805900a206040bb90b520b6042cac283010052084c94f897b2b91077e054842721e218c402c81df216a05dc82d95850602373c10994f7241d077e05484270b6902a602c80510fba44342f181df01520a7479985bb211e00c4a5f92b3106216dcaac910307f24424388934d21ae01fc95e45b78b76423c0ef80590fba443414e8f33006252fc95988310f4a213415b8497097216dc21190f08b770a74799805903be532425c85b5830243c214ec0a9053a085c847429d8b6a43c405481df00b21f7488685e30b7601643ee910d056e52fc0ee80371f46116414e45bba56620c442a87ae8b6b01643ee910d03be178c02884b92992556484791030d5a094415b81dd0f464acc41d88312bce19aa054d0a300b202a425c94c9097b02c484740a9a1e2) (q (ReplayFast.packedGroup 6 0x485223bc80d08ed077e2c481de86ab272445385610006260c1e088430a0a1e5c06292312b2e343c08b89c306720de44a483551326145409a84b91082117c47b844d0bad1e5e42185050006260c45383c1077a1e5c28a89a5108220dc2bf88f712be162ca8983a1124e0704a2881472e61210e2b0932d11ee000c4c185a50b1221064d28581107714344d2463d88a618f241bc2e3106d1fae38680588e5f0de4aaf45818b021fac397976e801304943c240038006002447b47979076235a004c6cf0012141428d87971077264c1dd83c11007156c09088032b4d1e5e3cb89c90a32000c4e188f7134a235c49e83a112be20de386870300b11e5e41b851b0f2e27244c9800907161464282871507760f041de83bf0ab2269446b857f1c5e15944a48e79022e128c3ff87731bf2109c6f947978a3614143cb8992906f000c36788f68eb70f5c3ad86d51f825e5c32f8db725b5027618e831f11ee235c4a4809d12bd20262ae855b13311e963d2880909b120ce36a87250cbe3f023cbc55d098f0eec1e08121100635e2095c3bb078204842514009898e25c44e187970256162c419956b0a3227242ae8197031226942bf8008906704ac2c59355132520563a096ac8f2f000c47b877d8b76235a390c58b0aca16a2263c9711baa04ae47b8003800604ac39f84c712e113f62ce81c6898f229c00184c7052a20cc72c890e898f000c095873b1371000e001812b906616aa004c71507820efc3b987891af2235a001c9c30b0a000c00488330e820e9c420883a8013216446b400390b2000c46b897106c220cc0c583c1077e00246ca84c7026e04ac0a7956b106e0f5c29f889b018a49fa263c5651132343c0588379131a25cc49d412b8712374418f894880130e2441987950fae06d442f817902ea0eec1de88428007216438a883303160f041df8003118225e41cb80090e9e21c43ca8735036e06d46a686fb01a6051c4b584ff0b120fac27e8491112616d4080400991821594419855912d2131c9a988612dda25aa001c859000620cc1dd812b0ab2002446483d7200d04ae1c4871503160f041df87730e9e1f543ca885f025606d2004c559132615642b2838910b200243cd8d4d10ce4d4c062889a82570eec1de817902ea40b4812842b1e1500261b088770fb63bfc4e4958913921a144af8dbd019e1ecc487828f124d000e42c8833031616f40048003078216e41df811710aa205442d87950f2e48143cd920b1b2a1d7c3ea8877098e0d841c48eff1ba20cac0bf812b0fd61df442887052ae22722263c8c112d221941eb9653019e131c2a289050daa4c0c1b58720902b045c42c881490ab20cc42a48679b7a069c46448659b7a25a242fc3612bd1216638a883303160f041df855d06da1dcc3a787890faa21843ca955d2b4a38ac39192d9022e1b5442c885b029e05c4af48969241a25aa42dd66b036a0e244bc4859822e2154b358951210e259a42ac3bb077a05cc0b78843a17a43342158f2890831e3cab5853f1b820f5c9818e27136920ee0c583c1077e264c4b887410b0a26e44e48d9510e255a241bc565016120ce28c8505134a2724418c58110471fac408879d0ba92056a8c88d68fdb224cacb88c08fd70f041de814f09b112a61b79318894f129c29484a88fd30bbc689409d9d3a04dc15283790646515416b80691d0e02743f0815d26551f86152832328aa53ec01447d18646557a3d9c39f04020a14468834b062e50723d7c56b03ae13223d5d20510da22d216dc2a505b51e961df83c10e9d1dc6ae6819c8edf0db4946475b8ace4d7490a811710d2541ca1c47318a1e375c1aa88690a5e1f4c46d471186fa030c91e470b86c23a54a6546f986360c7460946d980f2219236bc5630e611a5e2da946701491a3e6198cc30db63382336c58b0cd705740e04067807e019a31fc0c5070215c433b962119da4ed42318e6f0a8a56c421385028c7b063c4c2854e8c6719ec935462ba1a6133c876461181ce0a1a307c841108621b490595f883ef09bc03181f68bbb14d4aaa40138026355a2edc01319f9175e0098d388ba3004c6af45c9802635aa2ddc0131add16de00989288b6b004c45e45b18026234a00ac013002916be0098b628a73004c57345278026247224ac013092912f600989d48963004c4e542f180260bc2233c01313350576009815c87f3004c4c343b9802625ea17bc01312450b96009868e85b3004c69f426d8026242211bc01311c5084e009866c83fb004c46c41d78026219a05ac01301690756009885e83a7004c41141d1802620da0e3c0130bb900a6009802883331b7c99486d680cf27a42f99492804b019c9c9401b8a660702009c1c7002622940fe801a8043193caf1401b92020662009c1c703fa175c2e480130f1e006c341874503a24414848825103a9006e29c8e0e802700840e380251b8207f411b801319be0ca40eb8e0e8027071c930869f03a6004c00d864f012a03e413686bb0d6a3f6c852910b050e018cb88861704264f02136c3810ae207f40e9927b0d720a1c0cc4237804a37040fe8e0f03a60744114832903af0e7c0ccc21312dd00960e9802503a25b7c0cc8229045a56e435d865a83330094b6f95950702074c009801b03ae07440cc822b05b2193c3ee8ced0129084e1fc8924833319dcadc4021838e07f41098dc11382) (ReplayFast.packedGroup 6 0x57a2467c5c528250f6e1ed8460919b49246eb48c98f1647fa460c39d29c122fe18f8c2c909b160cb2746df8bd21b7c42685be90cf1c6c96347cf83ca47da382c7050f9e16fa31bc38910cd000e00186368f6b000c3da475980061d622dfc0030b7d1d4e0018752917b481445ad2d717c522b6497821d1171229e08f8121184107c61d181910cf60ddc11d81f129423b24a3080cd05ca4e146f148a5871e05340909394887710ec3168eb090b70de442d48a18aba38aa44ec2ab0771226e9c2922102d522661c38e24912f49cc3fc932f017205741d9489387ae148cbb1488f8aae2b3a43fc31d1d7d219e1c28b12906720cc391475186e60e6c3a8485b8aca540c0d48049074219b404d92ca90ab0e6419294e090870ddc0f282a512f920ee28f90f29047158469941118222208a418c68d2c9d208e03d816a8edf1dbc408c6a32eb51df623e86872eb5035623e97b080c3018406a878b0ef91e961c9847d01b65eba3bec00306da1574aae81a1021200d4a57472d854a0c8ca0e45318aba1e2443084a1a94657f21e0c23b1b390efe097965286ab0e64190872c8007272429883550af2000c2ab83c1077e574440e8717031251e428285130942260c8f989b90eb6558c4e1453192e20d542bc80030aae0f041df95d10e2e0624a3c85310f221f5c1af838b075205fc8f842d185a247da3a7c6490d8514c600183550aae06241e083bf0e2e15e4298472f848205722e4c4c7241d0276247924a8007000c04e89ae8b7b0e742c688231d2d16e62bf964e8b670df406181ac894705740de43bd8b1a09b40e24183917e0caa04ec8d7013a060c25043bb8702219c6b2883b1105032e05c80cb00510d261eb979708bd060e0c189c3013a0d24289898307020eec1de9261265e0f5c85c83eb0b6a229a250c50f1325060e4e4809d03060d2628589a48307027428789930e3e000c6e0818311ee1634ae185c912be1d1c4b88329063a42da0c1c5790aaa1c541e083bf03160e5c3b9874f103621c43ca81830b310cce2c684890ad6063c0df920f19f609b41a493e48307210c39b409d813a235c4e483550306128a196c58d098e06fc4088cfa830726942aa85790e2e0f041df87a5030651e4abd832d106223da196c11710b60eec6f98e03097222620c1c32d12e215541e083bb0af2165c40e880109421b54412876510b6045c0c18eff062e48c443f872f111d0cb6199832d12d10cce2b587170aaa1e944d2832d11ce163444980c5101233ea196c55507820efc38b857928f20cb42cb881d24161c8c4128765066634bc2de85b90b661df477f93a30dbd128e04e89a511ae2154251488d88fa2196bc295688947270c4e483550af2235c1c08865022e25c4251885b1a1e226442c887f0faa21b4b3c8479114208dc44b44a3894621642cd88250eca2244acb888c91230e2c195487f87160cac44644a38b36045c40e880113260eec1e085530945219e02887dd2ab23602432d59511ad216e1dd83c10aa637945d9412b897604aa42cc4890ad61bb4b3481372c7a3a7241dc4591b0120c62c683bb077a3a5c1ce97bb0136070429c804d217a13b485c48238bb60702408c0b304d91fb675d92728f4b0f041df818b0af651e23cec49102b204b4a21478799de131e07180df00510ece1d183b903790cd619783a10ad606f490781570a7e16d434b880c865f038cade409d813a235a0c1c3c1077e165c19a881b065e0cb43b9409d813a053c1aa85750fda13341d98971098e264c47b8151028e270c4af81832889131e1dd83c1077e1c542aa836128f20cd42638df31c0605c425c8d8e83070e04aca82f700f2060a3bec35b063e0cd22d7c681246a12fca4f433587820efc44f8333066a51e21d9c373029e051c1d981a90ad61df447643b3828e053c2d7957b076516be1b98135009223b40d5839d00350ece0a3814f074e05441d994490f390ece1d985af11310ece0a3801900f201dc0c181411dfa256a0c1c3bb077a42e425c90cc825712fc85e409d86aa235c09583bd078215d426c875f103e165c2aa809d030625d4abd88ac83071e742ba83bd078213643af881f0b3620443c389712b2a045c0c1831707661cf423e89b88f3b239cabd887e813b1fb44c983550aea0ef41e084d90ebe207c2cb855511ae20443b2809d139e0e2c1958dc1129902761aa8575077a0f0426c88d7025620443c38381013a060c08b926d114d16062aa859682570ef41e0857509b220443c3879d031616040da83350f4a15442aa88d7036a0e0c095944b022e060c18b94e0901b075c9e2480981c620322e4c373073a17223f6c7ed06a91ffe0ae889c8fdb27243f685530afe1c5c1e083bf28f11fb624b84cd098f000c1dd83bd1c0637e42638df28efb0e7400d944a898f109c28e4355800626ba095c7ed12e9000e4e4812b134a0d543be84c70ffe000c4c1850d104623da3bec4c70efa0d523ffc12b0afe161c46685bb11dd131e1aa81890e2e04ac0018983134a20ec2bf883111ee5eb46ea8147138615743d2412b8b122da472d85151326216472d851506aa1cfc40481890a0a0f041df84c70256273c3ff87170b061dca42cc8d706aa2156abd88a68257156c72d850502552146ac4884388de588a420c44b038d0d561aa89708f4b0f041de87a4901b037c0eb92308f2f482c3c5955d1216))) (q (ReplayFast.packedGroup 6 0x6fa066c58d0f3a06943c3826d098e03320f7cedd28a106961bc8133034903369078345124a33ea027c4671105012e0f9804f0096220a05dc1ef017654f40f780bb293a03320f4c61d278103360f780bb056207a41b8823b0cf6097ca308633019a1cf41cd8a450e622324b38827f29fa27aa464c489032216341dc8357055e269cb7f96d283d30dc431980cd073616b40f48e76856307bc05d88fd03de02ec2c788c905625032490c687110123260f780bb06e22eba3b6c8a313a5054e905815289ff0eac4f540bb938207bc1ce80bb0cf62752139c27313d50eae06d8a0884e74b5c5044153aa822322064c6891d7102ee0f783710756337c3b683fb03de0dc41d596a3048e02ecbc483b7138e2794944821b042a087479a909121fa43642f38152817707bc1d592ab0eda03d468593970e6204bcb20851701920f5c05d83eb011611044908a0909fe01ec13943ab99ea07bc1d5837119f90eae0f78cf50eda0eac07981ef064e1e3c2c681c102b2576c4ea8be10d021bd467749cb86e255b23b6ccf503de0dc467e8cf50f1e00140f7832728b61db42b395db145603cc4e590da99fb0ebc1ce80f299f311f451f4cf583de3a5c4e049e581ea267c4f24cefac821cc24f2ca0713ca366c50547e98c361fa266fd3c901e530862b383dd0985301e7bc907502de40e25f0d6412caa0b4c09d48f591ea419a427c513179d1bde427825c8a87192c0e342c58d363a120f4c23b03d2080c17296c501750ac65c9926b04760e6cb38837104be1d0c92a9253246a0b1492686f7042a122473b92ff264e0ac403c80751156150c28142b1873608ec1b882b124aa22e4b3896da97671554bc64bb19a7655125d7c23b2d9e242a5c9c67b1bd92e3e2878c5c96c705d48374b1d8a664e02247c48f07a52c4e35390e084c7098c35e823f27592b9e2e285c12e9d27b628b89ec944b1c1c1884a11827e12d2506c1e511c248b24fac0470086130a4f7c5550aae2b724f6c1d107d2191c2204081840e058c04583eb010127a635191b48393056c0e449d586e2163474b952b03820564aed884f0b6d273e20c8e10939b143c56049cb873a16340c881c10a72028c272416d82da3c1c790817f1e51271e74b81ee938726cc8de86a7238d26ce35186ad237d269e0c992ac8c03098c300825c928f3704b85492386ce0d9455648898542047cb7047cf8846105c7a841ef83de287a16ad79105aa4a4a302c8db24ee35e22cac88923e507be30287cf04764f7c0f789c903de342c30287cf1c42387c910878f2f12251c28b89a683df1f3c30283770f1e163c2ca87472eaa26cc49181ef014e242c4f689412f12165c40e878b2e9a27724bec5351d051f3e30289c7138614143c7897d0cf61634a2e87cf068a3aea4e4ca2b21cd25f6bc4897c938f163c3a580f525ea442a4e1c78f2f1218142c789a713861d1cbaa894112fa18144d389c30b1e1d1cbaa89410f1e5e24ae1913d0aee165c40e878b148a28d4aa8868d2b4e274a4e1c6050b2a269e159824721e6516c4a0850f2c820f5c4d39654938327ac4a88a4493730ddc69449b58262594a494c6ef125126be24484f900fa4dd24d3c2d52192078c84849a587160e1458e49998cf651724cbc5052b62118a4c1c56d0961181650f89970c0a163c4d289830c0a265c4d08a4293071e3c4ee46058f1e283c4ee89990c0a1e3c2bb8a0f13ba5e242cc89eb071228d4b458789240a21b40db965d148918163c78a0f13ba260c4cc978923e628d4b458789147e21b43028a0928a229124c1c9dd130628d24d2cd0b046e1d2a4d0d6411b9259524cbc99708f228b24cdc47913ad265e507878f132e27724ccc81d0f165a2c51a4997af1215dc2cc8993935220722e3c58f0b8d263e2a98ac2921324245ac498d8aaa155c55649878aae154c551498587be0334230476d8b1e14943b64983ad7a290a4c0c981130610049174983a19e106c7924981a17242fc2078f22924f064cb1d476d827e28943b6900c8177249c05d80288edb1db44ec811f141925f650f89eb12f728244bcc0db2b5d25de19486f9215925d61be81a892e315ec94d4967829a34d237cc9670df2312a4b7c50f17b125ae4ae91de92cf1be44b3496982c6056c0144967863e300a4b1c31d18e1257e18e8bb892bb304c64f86db1909256e1ad8687063e593a4a8c8a3141125361c5881b1ac220924a4c50f1471251e4a08a450af2165c4128765143e290c77f8a16928728d452186db141d1d7629290f28e631cc43ae89418a1e28d2398ca3914220494398475d9486283c3ae8a348e63291c51c8731142119fe15283148ce319fc33881c6924f249c014493d8aaa154c51b493b87160e545d74937863a0c7c603492f824a1cc2494c3dd2f21249e427942a924b14dc052430b85560c2a105c35b0415248e33c923c923f143c665491d855622aa48cc31f121f143c44f490b8b1a0e8c90781c102b20ee2484cb3f0db62c22482c3eb0879240e18d896292031bec8fe48fd864a503247bc019001a050247ac16f204123beb848cce91db1a1c3f848eb85ca1afa473c2a511cb083c48148e387ae146c21e411182220a0a366d7091075181691a89b30c0a08ec0c883a31156356436682e5123e071a1dfc48d077d2366984828491af0e7cac047138c5e1c4a46accd52a423182469c361243a) (q (ReplayFast.packedGroup 6 0x48d43a596a9293e4ed423196b90a8a330c97781d10b5e12dc32288ab038a098c635815d065218f2661d5c129921a74327947c98d739fc66749278492342c3a5880b86fe54cc11e80c70d0248f439cc1050202021c07b4335866a202c39c48ab832222ac0e2823d04d9071608a84c7038920160ae81c48e571a040638261291615a6110810484932e7c63595631926092463586772ac615a498e8ce32cd20e2cacb8ad31272330a2b4cc6b2ac6324c635824906f6588436a86772cd215a4acb95c315a6330c3958cce8ad3338c124828f0ad11cae4e881210ab62012374c0c102090cd62bf83348dbb087c081416382c6056c6db4569969a1cb45f543378ad20cda369c1d12c41116e2b4872b0d7e1ba437182e4865b249c2d8424998d6558c5cf8c3319260cb422d831f06c631a41c282a115a6062408f8ce30e2e0924a6a43378cee3a52124c3630f82092419b432d865a2e7a31ecce30dba4562196cc3308b6012c98e8329065a0d8c6718c93169a180c634432d8ae21c6493095d720fa073c128858d065a18f4858445b98d61b4c22d4e9181ce0cbc6ba8d2d02ae0904014808d0205116e22d8c9295d71184029899c94cf0e5c74c445bab2e299c74882012d52338c22d86110d0a213222dcce318d63a4410095972d5230cc33b838b14ce23445758a5708b637f60538e8f1bf93a66902886d2c4659ac06981472b52526c6a34e958b6239e2744c3a1065e06f474481009d23324c5f5828f173d3a3e029846098d731ac66e4885910a08a2635cc6b173d3a2e1ce91fa9d0f1a1c3458bee9cef5694af7968498d731ac74383751cee0074ab681cf839e338a251c3a109453a260ab85b098d72e7c5a68e8918d6338c63494df0f3621dcaa24e899d0e39dcb4c8ce29d0f324c66e8295173d3a0e37696409cff14346554e0186f6380273ec3d72b7d39e6230846307be11340144e7785222faa33ec67d1305351e1cf8d4680970e042b8957d0095073e38686dd00b107360e681cf0f9939d62b1873f0b5139c604d80f69cdb1a2444a41a58b1a0692735c32525e534ae1b68d2a85db0bb435f47ab8f561e2272ace5507e116d61bc8e79025a16d40d54e69a86255c2733c73f2a59398635490f69cbf45cc8d884191edd395e95482e12e2539566318e54923b08ec1cf891c9bd35d246ef8de89cab18a495082869c6b051c0ef4e2b863638d47154e518aaa5ba2727c50b0af20e4438184db0a5234ba725c0bd1bf235d2724c5571be5136e6b8815109b539163b288909c7f21cc3af922692cf0c744b34e3d863e4bf271dcd6f188938d608f96329c5f05440a78b0e866b05443819226817b0cbc19a80df05ee20340eb833b017a16d40ae954c91131b54444487b863621ea70ec6852b3935ce2ba8d729c370c8ca9f4e19852a2962534c29314d1385e1c3832a8d9b163c36648a7914e2a240928abc9c2757644ee4d978f16365a66fccdf06552386285889e8d2f039c355832f1aea14cc29f81570d2e1252397c2a50646079416b95a31c45030e061832303ca48b4470823d08ce021c10395608b7f1cbc74342a3854616fa708d5a713b9383e339883a9c0b1bec2f744db8e06136a48dd269175916b60738371281a16b473b925524a6246c10a8e729c075cec62541a78742483c0de8533065e0cd40ab85b510ba03ec02181a69bf3575c6fc451d8a3a43ca6fcd3372b2937d65948df3872e35da158c86d05622f1a6f6cd711631379e5e58b2d1bcb0e4c6bb4de38642054a429c68d15f1000e363800310a53776343940899e30e2443f43c986be155c2bd838919e2165c44f83c92b59376e93b91f2861f0e5c18796009ba30c7450b4dc9812604126ddc21701f536de2da804e9b671a44b224db1873e4c6268dc6911a3536761c58b5a826b04d40978d9981c203940144d478402509c69647d18e32063c1c0839f054a0d5c120930d041e08340fe84670fa118061cf818f06fa08ec061871110ce18046f848fd873e15ac902886d108a24cc19e8241041a075c47e81ac99e30d7c6cc8cf12bd21e240bc8d469b3347c41af8cf102fe57a26cbd5d9155536562878c249b1f0dccb7e932f0b6935be2bd8d6e93a705341c789d29b131d0cb574d6f8a1e4d8a6b5c78b13a1359e1ca87172e05359646d927713a1358634684791cc9357e2878b949ab3144c5e94d57a5425d1269fc513166d34ee8708d3984e2426269ad2d714bd34a62878cc69a37190c3604d159b362fda57dc68715f5344e3438bf0966b5e3459a43c982e20f22456c6bb11590d262b3834888b70c7c22d4cf18aae33c24b2c31f12c926ce35789b291130d944444d0d8a0e359a06ac57701a9340e2f381e089530e64254466d874219b241bc4cd106d3406284890692470d6c49149a58712269267fc0bb147533f611d8d2c8bdf0e7c6fa403d8bde00f2001c5e90005252e1af894a99f70e246e843c38af20f0a3dac6170f6933d6356960899df1a24287977a99bf0e1c1c5838915f52ebe2aa8bae97c3036cb004baf86c2227a4f2c55706be227a4eac31f06b6227a398c31d0e61274e08f9394938f11f45544925863e0d6cb2748fd839216d2464c50f15851e1e1478baa8e630d7cb444333903621b4158d451194106fe0908c0a834b09b40e040cd8ad6163419980bd19f502ce2c6879d019a02f405984c704da) (ReplayFast.packedGroup 6 0x202c062926d0fba4ed423182c90a8a1134225854b009e260c1d283eb0e0e058c2814eb581765c32447c555111d35962a980c8990f228c6634b8b8aaa154c5a04aad9716321c6b28aac9cdb199c1b58e6c9cf33ad41aa8e791daa228c6744ed585260d5273ccc9906aa3ad473c826b1556155c2ca4ed1a5ae11f4add4eb582c20d54594829316a52bb675a8293051e2bb275acb2705222b9274dc47d164d3a2e1478aee9cf328ec05d8a009a5711f45a94d158ace34aa5d6c6a90d5e22525c9c3771d361602393c5570aa629d2331cd9b17950d561aa8bac89fb029c27e417f82fe05e49ca40038cc6000a27ec3d725de1c9ca1b435582c213f468a8a092af6558c57c8a7d17ea15ec2ab8bf70c0a0d545c98bd89a2b058427e8a092af62be45f88a7d0aae34521aac57b2f1a165c5dc8355103535ae2aa855317b513f60b084fd14112e4e282875b109d13f61358bc709fa2be2530ca61052a29ea494c47d178913f61e48a7c8667159c1eb84892c8256dc49486e7042613f20b0c33302c23a2c5d64161866605845e345698b9a5a1a199ce79066635ac75a8ed106e20e741d796af0b1e031c5c985692f1d3b4661b829116f53b2e16582212aa53ad673c969d0666163c75a8ecb151a30b42ba8ed11882358c302881d112630a2768c3950aae142c767c68d2aa13b2e6b58e79073a163474b81c12a563b2606f815904da3aee2d88ec49d6b35acabd8e78825f02f4404812f037a541407e41a580a2069273cc33302c2304a6b5c333141d2ede99b88f7266523d647a817b02ea3ffa3ffc7ff2a1a51225b9c22b008a5bda550cf1b1e9a05c478646498c924ac2544cb8113a2310a449c5670f16482caae8d27242a57f408b80a70daa197c23185451125257e9bf88da9127159c44984c8921f11e4550433382c20ccc4878e8b12bd2a1e3818a9a946f0dac535495f84d62aaa487c1611d16287a398c5550aa6370464347238e06285a368c91115ad16f62b7944b0b7a06aa199c1610da215dc2ab858f0e463abcb8583330b2d1c8e2ab969d0e460e5434695511cca143c285851308fa33146688e8319611c8eb4e872308fa33a2391d69d01ea4e9487046d182c21b422a5c54b1dd11b462ab8e8b0da20e543469551193e1414289970b0eb631f2368ce8b19410996693955d0e461c9405381170daa197c132457194765cdc6a8881d1ad628da0b0c57102c22eb21a4c0a7069115c636881610ae21cc4acb8a8c8e631cc44878a910f1e0a3c5bf490f8af20a3ca28887710f21f4c3b283a711b6257c487878f017a4d6ca6c8b6e921f2a3c544850b0b011cc61c3873115223104066855506c215dcae18c29126e243a398c5790e620a3ca2888770fa6236c4afca870f1e2dca398c0cd15191b460b0835f070e3ad461f45c78a26165a232c0c70cf65d1c165433797ee2f8c41b8bb882c315c413585c714fa171c2b881610aae0cdc5fb877d17e10cde1af855717ee2f8c2bc838b1ac6142c72789e5103a345c5dc83170f16482c37d82a50342569c36894fb014e2f640ab8567066e39e45fa865f1ca105862e381612b860d7c89e87311d921192398c73123e2045c4b79655109d1cc62ab878b0fae20748f98731176d05862ab85c712be05845fb8ebb1a2e0f3c37d83170da13aee4b7884f134208dc5fa495f8b8e16340c88ecf08ca3b2c08b8ebb12be155c76785770b3211e4282913d06be0ea43eb920b17ea25bc4198bce9d9f44f41af8ec9904a1d947644ebb8e323aec4b74ecba27a0d7c8f8878b0fae3b264af83a89d8f11f45604ebb8ada3aea762c08d02091a76361823f0c3e1a7275dc6ed2cd212241e9928494d30a3c5344ba7851e0a4c5d343db81c6131c2d883da975716c4082467982ae4caa2e3c571175619e475d83a70b8d19e675d8679018e5172760c91118da35c45654ebb8f0e3b04acb8eba9d830e1c1af8eb497573b045d585711d860a4c6744ec386ee0e9c2c7867b2a6608fc761869d0c3e5082761c7472f653b062b88bab074e163c4cc874901ea3afe346910a9333031c4cc4bab8ae209ac5d58ebb851e29aa5d5d717051e2eac1c38eb58d1a3a9e2ab85792aa2593c47f817f2ee915c62b88a089c1f045c05382648ae3283c2b88ea69c035234ba64571874e3ab42c78e011d6a15c2700c0bb28ea0e9c2c78e0f0e9602eca3a8a3b0aea5e242cb881d0f165d544ee95a7146927de14789f690b3250442c94748ae315c47004eb58cf253ba700c6811c01010602093449d5f0dec376967b0ce5263e2ab898e9d4f3a9c75680bb14760de452185551ae62384414881d142e28d4400872e9d4f290c1c38ead19fe02ec2ba837728ea16045d7881d062e3a9a756c28f13f53a9e0a989dc9d4b135c86c4ea39c9e31c274fc58f0966148c8794e9b82a6207274cc67b29dd23862ba838506c2155418e88e09cff591c9ab429f853e4ffa6dbc0c50201333e2b78dc6819b2024066466b874219aa420c461258a0f7442042638f9e098a661c33b289d1f3e66187cf1cbd330e208841d083e3d52493d0eb1e5a05f480848ab80ea4afc015472ba01a3fec0bb8f068c7b3dbcb8d840b1ebd098e7a98f6c8493437c87a84132181003e007961e8113023c044802883a3092439582490d02031ca2e82490d2a08f411f83450696031c3408261124e0dfc91e856d1a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9401143e98bd6194c41e86688643163c3a3858d0746070487984ed21b2570c8738a4506422b142bc846b13ba5544302839114290c862bc80bb155a5c5c1c5846b1d4e277216bc58f1d5e25041bd96210566013c37586e505ca35fc0fe858f1d5e19dc19082d721da11e423590cd07d228b2190d0db05af56d429242458912599a0dbc58f0e9633e4873416388fa29020a9c3a30f3a4de41dc965b077904de0a98b40809f058c027835502c204da0a9cb3d1b062ba209bc50b06de13342c785d30726053c6a68de50f3614a42aa855710ee1d5437d824507320a9419081b71042244caaf82d7115201ec0348167003e064c4dd81530dda221c3a18add105204da0a9c321054a154c2ab855106de054cab1944b0da22b1a0a9c551158a4e5c0a942458ba637942aa82452ac63a8c6754245848a37041c98d4d0f3621dc6f28557099a3b0456f4245872635343cd88771bca154c662921f199504de19082a506de063c74e813725d202e4a3b8069095251c412b82450b964f3448982190d79174e93483a59632393c5ad4153835a4d1c2e9928a809f054c0b1835502c2013c32183a51bca0f242aa828f0e5e37044bd81e50596277a397cde5116a3a6456243a5809e190c1c3850b0aea1cbc6e08eb51ae620743c587310cf61e941d28a5a8f4b380452e472f809e190c1c3850b0aea2e2c6b9881d0f162004398878f0e5e2d041d28a528e5f0ddcad38a5d11c21cbc5264731809e3a2c321cb291bca1cc44c6404f86f65884376804f0f1e190c4c78de48c87142c2a5864316b5013e1bd96210dda1e940278de50aa60a3c5ca404f86f6588437687a50a16013c2a58ed516b5013e1bd96210dda1e94266858f009e5c323d2cb291bca09962a98c8482a7058c1aa816111d21e94132878f02a637941e4855505262b620a9c3871d6a35cc1498a5902a62d52132c78f131a37946b98b2b149e20741b6878b24160992474c16306aa05843d288e911de15545d3898c91df379457648e995da370445ac3931a9a481440d8de51a1a1554b9e828f172d21665938b211aca2cb23d2c163099a11fe2c7874b08fd173e02f88b686932b9459089d1149d06de08b83930aea13346f2814f0a5234c43aa83170df652e4bb692c282c70d540b08163036e0d242e78b472ac621643d887a490b306dc56685cf82c606dc34e434986aa05840b181b70692173c5a3885919a61a7456587b10aaa15ec1b785972f1a20746f18c6090b3173c5a3869d111e16522e7cb4719fe54ec2e788b516a227dc42c8eb919a9216645a8ed0869305841aa8163036e0d245a3469daaf628ea1a4c69d06921ec42ab8e6e8f63163c28288ef09661d6c66b43498d3a155c1a4859517350d2634e855707260d2483d8be08693155c2c78cd912220324438850511de12cc3c586ed06925dda34eca3b2af62b2c1488a6488ff19cc36643ed85222b6a0dbc35502c60fb434e957b036e558c23f87a50a2621644518cb913422b7a3d2c3930f4a15545f047a59cde155c4518ae088ff11fc4fb8e6e836f0d54abd81b70f6214142aa88a325ae1e9456d87951a52122468a47b18aaa39ba0dbc7b1036d22d62e7847e8f631ec442cc8a319d506deabd80db036d1ec623f8e8311465d9223fc8a3123d06de2bd8393036e1e6c43b920510361ec4b00859b0aae27dc3688e83157611fc56d47b18af606dc902881b2c02166c2ab847d15b11a760b1835502c21a743d8476d88f228ba34ec3552ac61a744bc85551cde516cb2a89a1026e1db44f0469d86aa558c34e8355072625041d596008f631ec42c780f30e86036c7ed47b181e61ec47418a2b01b63f323d8c7b113ee39bc45189488f6315ec3d8852b0aa6321c345847d0f311ec642c8e6e893b1a343458b5683df15e423c81ee87db058c1aa816107da1272199c5052e1e0ccc69f43ed87da558cabd8eb516b62d6452d85790c0a2cfc4d08d3f0c87214c75c449d82c227aa1f6c49d16a60fb445a957b1d6a190c5ac89a11a7e1ec245ad57b14b5190eb8787b087db2d4c1f6957b0c86173c23e8a4911d22bca321d57b2e1e190c2ab87b181922d6a321c57714be294c23e855303dd127605d8aef07db0a445a9415386ee0d8440e88250f62054a1d2c9e5062e2e4a0b1c163074a39e41aa81611d8628ec1f68643093a190c447857b19ae0d8476c8505116a1e54902920b103620cc2cc847919513b664478e6f87262f8224eca3b25ae266424e46438726163c96688ef17c215542a98cbe87db28ec4058ed8809f0decb10856d0cee49b4062851f025a118c737844d08960224027898307da190c221497b879229b24bcc8a3148d1a762aa8553114633320b1cec3074a39e41aa81610b1e058c3a3869d12f23b6a34ec3770d3a33fa4bcc58f0e8e0de46e0897b12f21a7633d95330d3a5eca24ed7170af61e54902878b2416206c1478ba9129e29ac24e8b949db70a3c1e48a6a92f325e42aa855319913b66451878693ef155c2a988a3158d058e2c78eaf12f6058c405898f12f327dc4bc497b817625ec4fbc28f1abd25ee4bd855313ed3b0e1d28355114632821d2ce7906aa05841d28b469d6b15542ab8a5c874b0e945948eb51d863a2a76bc23d0e713b561c38ece874b0e94594454b8aae154c52943a59d6a202c74542c98aa62cfa0b1c18f06f658842b6867719da) (ReplayFast.packedGroup 6 0x5e346f980548273056c693824d2bf9015613e81b7002a0acc0278139031e0de46e09487025a154cb9e8c4319021c64b1081630fa20e7c15286e505a601544ab412da90e04b49bc83970566013cad696011a5e051c06986fb2cb600a40f8820d873e083433f41f183fa313209cc27d072e06dc2c781391d5e07c44c696012aa211bc873413984fa0e5c2bd81b7002a0acc0278aad130e19dc2cb95ad2aa234bc40e81470d0a1bec3c58d7f0272239c4c1427d80462d6c13e81b70aaa15e42cb88250eca008c159804f1652345c77f86fb0bde2c6213ec02316b6008c13e8dc1059215e401181b704fa521c08b8dc1002a0acc0278597104a1d941518b2b15e2345c1ae86fb29b217bc58d42a3903a20041bc9621167e1b5425383cb19da27aa13ec27d00462d6a13ec1b70046163c13e8eaf16b109f62bc854b0b2e20743c5834914b6569c59f41b38f2620ca0adc61324164854363920b0e2a0db4afe92151c0e1f342f48653054504e65448a9280ab1c1c961401585ae04e474f80150566013c05280232b06056c28297151a7e159c33984890af609f40438055265604c40e481470986439c15380d3036648143ea851308fa315463d8eff19650a9e8738e1f1c423f6c08093ab09e611b486c427d827200540ad82d72e2a0acc02780a51e6a38cc02a813102fa40620adc2b3009e0b5c09c8e9f1c3e388400a826b014a008c2c790f30eba159c339815b21ce38cc02a932b0262072427684e521b2112c13c861504fa43f411382252cb20b7434184b708c109f6358840718aa2ae459a4279a1ce11b47ed415b85ae04e474f858f002a0acc027875d0912125c8798e1f1c423cd408180e521ce04142d8932b09d213b49d590d9219210242e7413985ae0054873826b0566013c05280232b0604e40ad850504f25c3c6af970b06ba0e2404985930b22040c08280d3014e11f416689cc84f312344da415b802a024c159804f002a029409c801905ae439c13580231e6a040c13c839f0402386c191815b267a12a485b4279a1e6008c2c782790a3e05a499542799e6a43cc1fd80230566013c266851705aa09e4219842d21924364019846b1a22442c13f90a484f33cd41538e1f1c42051cac783eb045a08cc13e8279058d0fae1678175216d0f7e35888dc81575ea405542d585aa34acad68397071e11f463740a58482038422680b7014904e60448103020a03942d840558b6200a41ef8139011a015216ac5570aa63b1a0d5c47d14b1058e2e085c30cf9019e2ce8692802b005424b82b302c606ac282850b147612244e483fb07ae432416a8067212106ae0b1801521e606ac01182b3009e0fac100839f1c36190c1fcd2ff2df10fae51d816911164172101c1691cf506ae28b89c882c70fe400ac9410b1e008c0db874b21e614941f58203214a00541fd86cd099a058c1bc856f290e06ac1679327212201b403c8f3521b200c468842038b1e06dc3a580230566013c1018163264e3aaa00ac58f004606dc3a590b721e60fac0b1968f25fe521c7238029002a01b482e81751e690fae2c78525036e1d2c3668fdb02c6521c723846707d6436423690e682c725040b190e68ceb0e2c7534669ad0220721a1d7491bd2377c1a1898a8ae346ec83a84d1232d154695393e2899310248cc415381ce0e8cb06815f02b20ef42d8815289630a1c141861f11f107ae47a8aa082231a1c64440238222008c26682b3009e07ac74f86cd0aa219e41eb8567074612c4373848b0552132409c83b30772057418493d08aa3133438682a90963346c109874f11d507ae0f583f98b1e06dc0f8ceaf0e8d07ae2c782b3009e04440f5874706f619dcb10856d0dd61b941728d7f0d7a191425841eb80461334159804f0aa203ac1fc80e72e1204440f885750e7a2b142cb881d0f16482c4ee81eb2bfa528c4fd45518566013c08883a30b1e06dc3a3837b2c421bac372847f85ca0a246d988f883d715c44fe41bbade6455a088c2d7022206ec01184cd0566013c74f86cd07f60f5c24b932b21920ee403381eb212106ee159804f05ae560c08880eb01d2039c01184cd074606440dd855108fe3a7c3668e2107f60f5c24b85671136432403390911da607ac1dc8015022648ac264844b2ca21182088c5510566013c16b95830046133423f8e9f0d9a190cb9181108c8717bc1009309050d04461fd82b3009e0e8c907853f1c4206f42668d6d1d6e044433a80d107ae4b147d290c91b4a592c98990908ba7191c32681c68aa30b5c01184cd1b821b32254c17b20310b5e2c781b70e9509166868d511d8e166a088c34b0221008e01181b785665274027416382c615e4bc48597103a1e2c23e89f9146627444ed40238566013c011824501ce163c13581f1003a07f444787470aee2b343d897590b2e20743c5819f0342045c05380ff05ae3fd48dd832100e606da16bc51f0a4610d468d92ef286e1b9c10941fd86f619dcb1086eb0dca0b946bf82870d7a18940fe41b7836e4a3a122c023048a12a42c7874d05ae439a254c2b3003a013a190cff5234211b48dd42d788fa3342122c0230566013c00e847e836f11bc23691dd0c5246820a9c2412855008e159804f1476242c0db80230a0a143c1228a348047163c159804f02a60b5c485858d074607043a390f309da4364190856702720f7c94286ef0dce)) (q (ReplayFast.packedGroup 6 0x15d415385550b2e207400184cd0b1e2a34449860518490a9e1538149000630fc0628149038a000c18c8553187a30941e7c67719da360425f88828633000c6f98b08854f05240e28003054e558c5858a8f1c923102153c149038a000c1538afd182e392454242a7829207140018a8d03df0f2458441c58292058400180e70f3a142c2ba81c50aaa165c40d881d10da1e2c7448101256e0a9a0e2c14902c2000c07381c52ac631047448837180907160e28149063107160a481610f4a000c3ce850b151a30fcb9c85571c9e0f3c33a8d1718060c5c3214149838a34042aa850b0aea13342cb88250eca0524abd81ef0b5e1ec23d9c50b0aea165c412876519be379a3d8cb5b12e632822d7c4cd0a16071468085550aea165c4128765029207bcabd8df311222ca21a4cfb117f907be3ce812f03de2244195838717b905260e285550a1615d42cb881b240a34f40a48a5b0baa2b7a0a4c1c50aaa142c2ba8597103621b469e814915be2a6ca288e8901ce29f216ac31f0cb907beabd80c50aaa1e740978c89177e07bc6e48c76825f343c19c9231018a04ba105c6f50a3e25aa0a4c9bd15bd03f668783592462045c3c780c5063e19741c58785010603f44048d6b051e05220e2c1c5041655ec3ce95970d29082e69e8349038a34f42a2820b0cee2b72105cd3d15be34f43d28a6b06c6039c1d180a5155634f42858575063e2244105838b113e1f6c4c787d30f620b546a241c59a7a0714ab1957b15b90716266858f038a0314acb87470b5d1a5664f897316b116be6e48e9e838b34f456e8d3d038a151652d89731555071656f82b31c9e29f42a28a6b038a082c5494545851e2aaa11ece45155507161d0856d0cee031cb5c8695276a118c1a5823d0a8a05740e285af027d1ec697783d701822c7440247a581ce0e8c11d80c7059636ec141479d81ce36da3ccc0c51b6e01b408246cd818e19ec765948a80df038ca24806f0205127624e86cd15ed1dbe1cf8c5e8ebb11e423e8cb28eb311e423e8bcc8eab2f5ca288cc6871b24ec5e5838d189d0fb61f68c488d93165461d418d9796165464e40d991462f3a06bc47101b2035c3b9875909aa1b240c645c38b82170c9a0472f8a561cba337c3610aaa15ec337881125191d3e2b38e948e7b0e7cacd46978d2e392a26dc57f09b51cc62668e028e5f16143cc4707ae124d2a382c5050f9d1bbe35a88ac8c930e2432445bd86e616f2376c1931239013e159804e8dd7155c3b746e79f62420a372c33d108904a61b281288d9b127457d467fa5ea5622094c553025219a62bd86690b2d19f65ad8ded168d19e66028c2f02aa31022fec5fd0de519762bc865c8ce70c5cb4b466f8aaa2eb2178c3812af219bc178465d8716227a324c39707262f2a321c6fb1c391856ac486850f65184e3c4878b0a8e5daa2e7cbcb07d631fa2c8c3951ac1151e902886d10a113a623c8c7e895311e460d44a795022aec570855507d5119e96b8bc487db366c62743eb8726036c23c8970874b20748f941a18f16501c0d04379a3e62b5a18cc00318250bce150831905e50d26ab18adc8417082c54d4333aac6290a16bc25122a50b5623c8ab685a31a343438a06859b170432442c9870e0e2c54042a7952235c4541420b9ae247d410542a3950e2b7a13ec291172909965cc8291198d09365348a60841b030404780fc840723e432e41fd87da29ba0f8c65f00160f4a0dbcb1b16ba35c45a441ad819606b20adc38906ba15ec2cb889f02b6058e43e881a82b70d742bd8597129a0a5463641498aaa154c5cb412d8e6a59ac49986fb1aad04462aa855714d902ee25583d280ab0444641402384761a52001c0030566013c11d93df00060ddc159804f0476008c2c780550e8654f40a4812d19fe02eca5e82031c3e36c20a4c58f0566013c011800300aa1d0ca9e8377047604b467f94bd1c3e36c41d2412d8566013c001823b018e48b202ac23b296248d434082d12cc10056aa88d2f2c025a9cad64003804604b46e080550006142c00a82b3009e05246af857b07120d7443f8b8f0e5a247a096c05500060054b9c80230a160acc02781490af60f241c4887f025905261998b4680ab000c0db8947036e000c285850f0a26163c5558c85191a31f475789a1193d000e159804f04fa062c2bd800307920e2402a87150aaa0d842c08baf2f1a56bc6bb95ad103a0c5c06981472416381c728894f027204b4a43965b08ce370c63941398bd2345caa886130d8e194c382412d95361cb456f405584fa000c1e480150566013c02a8adf1b82521c0968553199504b61e48adf06f25e34ad780d32cb6119c2bd83892b5a051cad780d3025a0a94ab9831705a6227cb10835d17510156001827d036e0acc02780551b8204e42a98b9506ba180c3968c5c827306dc159804f002a09f40018055290e0e24bc68d172b5e56b437d80d3028e596c233820d025b07f463840558792163c02a898f1d5e2b7202ac3c92f1a1cb454d4003800606dc650400384fa15ec02a85550b2e2074905881b240a5e340c581b7002a1a7c159804f072e37ccaa88d2f2cd6588c37d8613028e0524069812d1b82521cb2d8467041a2e044a98c4306d6151c00181f8825b482c3c582b3155604e45c44055836e328413e81b7002a01546e082652f1a04b202ac1b700aa155c555405584fa) (q (ReplayFast.packedGroup 6 0x5e241aa41ab8356013c097ca45019b033409741ab809e05840d583932bb21e2c3eb881d1c2e32241e3c57711b50e4e408804f02c22b1c55783870aee07521aac9e11132288a0d5c04f02c20d54acb857703550d5602781610aee0d520d5cca3035633321aaca23147206ae1c3818d8aa60752027c18d15f206344e0804f06aa0e4c1e381ab0aaa129c5258595160626841f545958292142c0648b06894f06ac1aa96b1078e063452d41ab831a013c58483c706aa15e40c681ab077e129a0d5c3c706aa06342ca880903551656233883c83570f1c1aa8395031a127447f8e6510e226a40d544a7949e119e63295d887d7164457f43c7809e063458489c12af60d542bc818d07d60d9c1e38b2887d70e4c1aa8579031a27041df957b16560f3ca288e9b10ee1f4c2cd850b0a262c8c0448b1e878f0c7c418439386aa15e40c689c1009e0e4c1e383eb1602181452543eb925e5ac452943c78aaa0e541f5957b0af224bc1e3439386aa0e540c6804f0726152c23384a707d70fac58044a7872a15e4aec8e250f121e2c436881d1222236c59e8b212ac62d02233c54b072a15e45258a530a1e07540648a4f107a29621c9c355072a06344e0804f07262c042a983eb8a1e3b3a1c9d57b072a15e41e385530a1e07541c9885903a62caa1e3cb21077f1a344924393872a15e41c98b3b03aa2c8a1c9c3950af2052428588590192075459e435596b606362bd818d06aa0e4c1df85551042063453e89c1031a0e4c1df83c70ace0d542bd957b018a0fac5e38cdf1a9e0af21f5c18d07260efc2aa83971aee2f8a1e3c355125e2f621dfc393031a0d542bd83bf0aae20821dfc3bf031a29f21dfc9c1031a0e4c1f583550af655ec1e384670112129c1ad8cdf063e1f543ed964f240a1f4c2ca83cf17a20efc46f4595908e144c3ac859a894f15ecabd83c708ce02245e48bbd079e1d6428988651789119eabd835517ca2f041e7835b063e2d44b2743c786aa05244b98929078d0fae1cb83550af6013c1f584670aa61c9c6b58bd52af6074c5df895b17ad119e1cb83550af6119c53f8a7503aa366c539956314f5119e1cb83eb0af6013cabd84a708ce2f6c0e98d9b17ad119e2bd83eb2af6129c1aa804f11b6075440d85070cc648140e98466894f0d545ea81d517810fae1aa8d7712e6154c393957b177d0e4e0c6835507262fe42aa8367125e2f741f58a811052047c5f38669134235621f5c18d06aa27041c98bf9125e2f742aa857b2af619245e587b3063e2ebc5f3851301122f4a1c9c18d06aa0e4c5408557079257645e5878b2ac620748f98bf2872706344e083550af655ec5e5897319be2f9c3ed87d311b62f741e780890eb2237c5e9418d914606320d9c81b0b8d06363c385551382013c0c6814903660e4c44d8c3113420faa1c9c89b0b2906ce4e0818d02921e1c2aa871f009e1b241c98a9115a2129c69a83670a2e06ca1c9c1490aaa013c2e78393186202241f5c3eb183d0e4e1c9857b06ce21f22e7d57b192202242e746c9809e1e1c2aa88510b2b0e4c3978c28831b1e1c2aa804f031a226c364418d8f0e15540c6859515b521464978cca8f0f228c428804f115a224c3c38c4111375764405cd1d0f111e1e4e081490aae558c66c880b046e1e1c2e748939126558c1e4889a915b155c2ca8ce891273104666850f02512146451885090ff2b2c6778abc90a32b7c45188508c7f020c07f41d586b624620e9c0c50cee33b41c088832c4223dc02895c129a607540e9863e90a32704abd83930af6013c0c6814910a2224c1e7887f18810f3e06283ce912703146518c910cee33b4441823712c24b12428c9c12af60e4c027889b11262144614489b87263224428c5530e5f143c5f0418d938255ec0278851031902260628088831b3274345818d08fa1cba428c85111270e4c2bd887f86b621f618f80db2c5d21461498c3a907b558c52e482986aa34f454048218c2657621f4c03f07d120462ab8553158d20262ab8a5a8a0f0d545e4892f177d12961b38832857b0c7c2aa835b0af60e2467d8183175e051c32f899683b3154c68684850a0e1292067c5550aea0d6c18f850b1ae64e5c0678baf103a045c19887c124160af439281d92da11806510892f143511362a9835b11b6227c40e83310f825baa044d2db089a02221dfc47917a24b5c59c4089acaa145c1eb83bf011224140eb45b38b6604d43004805800603545ba4801abb21e2c40e855723e6339a3e8c14918591f3e10984628f4b1e94b8347cd85462b32391c72314891ec61ce94f08f4b08dc2898c7c8e63293c5498d6f154513f619d97728953155c5bd84a9187a0da4bb089d12eee045c27e8c24837f0dd40df46438e6232822d7c3f320be01e40de4375823e0494551431982a238aa126c003182907160a480f504c211f40e281611a7a163c18c824d15c21d0c0a24319899a1c3418c868b0546473218cca81137a29c2126c14901ea09840b08d3d049a0b261ba956c849b05242c78aaf0e9605120e2c14902c234f40e28d4b04c107161ad831f103a20943e0876506560cc41c3824d14fe031c0e242bf82c2098469e82c906561f6c3e98d4a854f1a04a4f426182c234f40a48ad6838b1a0413082bf246905260a481c5054e0c64abd850b0aea15542cb881b240a000c60980032ede2c2218cc1490a16) (ReplayFast.packedGroup 6 0x28d44f585531b35015602a892f026a287c0558c84826b013c09a805506ce05842aa871f0af2165c0fc881b0cbe21b450f879d0289071602789552cd624cc39a8c45028e4a84b1441458b1e1d1c1768b28826b01541b38161125e013c64c8c85143e031405581f90cbe199c5c4837d2479015664f8135009e0154458869f00060e0433b9621009624ac37182e50f4a04aeaca84bb092e04ac84290eb07d243b209ac055038a327c02780030702588409a81450f3a287a0a2c1450192082a0e2cc9f00aa0e04b1086d5009e05840e281d32e16000c0ff80c9190208f459141ffae16286c11e89e6838b05240ec8a34826b1b540ec8c8480ab013c0e2805503fe287a02ac055026a058450f825719363134595814d1bb9095e00180c51106163c3a583290df202ac6cf84bb22b5015609a81c502c2013c02a825703ff565c0ff4257943a284c50d83910aa6143c343955080ab04d40b08055161e2c9c5908e9b0d0e154c440405584ae35bc0a6805484af310c2a983ec8417320471d8b22828b279c5098d6f143504d60e281610006013c09a820b144228ecaf980eb01d205146a981d703920ee2105c69703ff007464741458b1e1d2cb8581450d2e007410541458b1e1d2c5108a1d1b3e534cae08693028904d612b804f0b1e1d2c50f80ab193e031405282e3032e09a41788d9f2af2220c304820f0daa12fc25d813503ae015c02d40ab8a265c1c0448c7c80b7460c7da805b1fea025c01c80ab03fd095e59481612e16321411ec397009e154c1008014838b05844de81c5189a565c50941c5838a074c02741c5838a125c0b089bd0a161334001804f04d2163c3a586951b3e55e468582f10702012c36a8609041e287c05280c524da075c96484bf00ae3ed488e805b230600e42f9979a841b48ec1ea41c5809e074c0e241fd8a161334027858f014a039c34b84a30e92083428e41d3943e1a5c64f41c582c20714590814f00ab0154a0441c582c2154c6fa416187263282097c373112d044632a859c81fb20dc58c40c9879e074a027c0c9009e05840e28bf5125e2f640888a7d01fa04bc504814917c61ec4ae1814717722684427887a825f0714064858f01ea04bc3a18d132215071607e9563019228240e2847d17e1071602780c9022203f4ab1812f0e3e07145f18a7d17e2570c2ab868711022ee2097c1110192013c0b08a8117e6155c1324111809e03f42de80c910aa0cda07ec0c9009e058408880fd11221f5c3c595d914fa013c09780cd022208f4064896f03f908f6acb812e83fb032402781610a0e35ac0d5c35b05a904be0648a08822303245fb40fd978e03260978579009e058406480fd2ac607f40d581490d9a01bc12b8567047a5144438878b2416576408885970b22141414b87b109123a5c0ac8260852f29945678ab106c620ca088c52d0aaa04444478d672b862a72130c4c70b6227d4082423d847a04ba12bd5630af22b1411e859728a221c43c595d9119106ae2bc9789035608f42cb85990a0a5144438878b241657644cd84a513bd06ae23381aa83fb032407e9563009e0e7409783950e2e058415981910ade16f43c7957b06e649c451d83eb0fda4b84285854128a221c443b87d31ae6166c29685550eda27f498196e704ae563207ec12f0af2013c0b080fd077e07f2122d2af0d7907f6a288d9710e1060e2cb859b0aae26344878237154903f602780fd019a07f207ec12f009e05840c1823d01fa514443c876511225c2a07ec04f2b2e04bc2bc81610b2e03f4b9e423d8536206a0c1c3950af2060a064c12f009e058407a823d052e0afc12280c908ce1b4443b87d306f209842c9868d21c1098636888770fa6166c23e8acb0d1a11e4876851715690326027812f0a16098406485550389091607a812f0af2013c0b082b3027e091425395d9023e1e243c5901310da207434488db0ea9129e1ca85790da221fc43a88771d2e1d843e980d311b63b1c56085990a565a7a122cd3d0a161b449678244857f0a5c0978395009e058434688ff10e21e2c7094297809e08f407a812f072a0584159856f0b7a55ec1b9944b24e228ec1f5868d0ff24cbc05c850b092e23fc06587ff21da21dc02b8f2f052e1f4c861859b08f222da11ec12f009e058415f84670da208f443c42bf81ea04bc2c781fd2b2e1d2475f41fd825e0e5402781610d1a23fc43c87651122287a0d5c9df125e27620d2c601127a27520c1ca350aa6075450f412f809e05840d583670aaa04bc0c181a503fa0afc0a4806f094e57643c8886b0e4a197c3a7801f002214e466c44a780de2b441aac7b11d923a5a15fc5550aee278469e95d914761e2c4d0881d0b8e28c20fec04f10a205820d2c183025e013c0b081ab0aaa1c7c253858f1b1207f20c1c12f009e05840d5892f0aaa0d540c181a5057e0e1c7128ade857f15542bb8aaf192257644d0878b09d25daa132cddb2bb106960b08d3d057e2aba0c1cc8911322b1a097c393009e04bc0278161035624bc2aa8a3919121e3c1c3818304ca343c9188e470cbe052419c9793034a3302253d5d90f1620742ca43eb873a15bc1b9927328961fe45db41d9824a07620d5c04f02c206ac1f585572bb21e2c40e84a70b2b47cc67443eb87d62b7a253d69d19d50fae0d58393aaf629120d5c04f02c206ac6508e170fae1e2caec8ade86ab)))) (q (q (ReplayFast.packedGroup 6 0x23f40e240c980aa55ec0258003010230542aa8c17018a013c605850f199e2dc49ad81f90cbe1e7457e830f069102ae2858513181a02246044081ab2e015202dc397009e154c28788db02c6227a02ac04b0006283a025c04f00aa0c7c040805b0f3a05140558579071622443ea87d70fb621b490587d32ae21bec0258555175e532c6b985050daa28ecb77848902be075c9eb404b809e016c3ce804b148502ae027805b0f3a291202dc081019e016c02a835b063e032406281490aee02ac1c588912c9e1f543eb868510da482cab886fb01d615545d78e5d0a0a144c32f8833258a4ed435e8b31278626bc95740eb819e02040648055015622443ed87d30292012c02d8b49011223c459c40c980b627aa055c05b16b50206025804f00aa02043ce80ff0af20e2c1d381608103012c02d805506b60c7c5c580812e1e1972040cb5d125e2d0a025c04f019e22c402a835b063e0e9c001858f009602042bc88912c9e1f54342886d1afe55c437d80c9079e354c0558137147608dc09583a3028a16341de826d025e03acae78329012a4a84957822e8257033c06483cf026e28ec11b8055010215e418f835b2c9e1a14001804f1162012c1c096210cee1c7c34f805b1a7e04aa09bc0cf009e01540408579063e0d6cb2786850192000c458804b0702588433b871f0d3e142c095412f874605741079243113a0c52064c055010222443ed87d3009e03243ce857911b628d2064c0810af2015444887db0fa6236c02d8b3e8103000c02780cf1162012c1c096210cee1c7c34f8137010224ac11b86e32eca0692040c0cf026e000c06483812c421b5402d8055123e065c04083c71471020600180cf026e03241c096210daa013c02a835b063e15bc40e88250f821d941d48081066257ccb7580eb022e04ba0cbc31f168615dc092844c826f0e0406796210daa000c02788b1009619dc38f869f00b6065c285813712561b8c0d2c2e50255065e51d879d169504de0ec8cca819f013c0678137029703140528d0f2a92203209bc055148a15e409b414581d2596a09bc31f06b64bd4b2740cf80b601540278145034a15e444887d50fb621b43e988db019e00740a540cf80aa06942bc831f06b6593c3428145074e000c027858f032e1d2406783a301ce06f46879231216e042c19e88f7051a05aa067c197034a15e402a88910fb61f4c46d87d72416016c5a08b3b019e04da0d2c14500b6015402781a5003a2d0c5ab892f16ba008c14a8af2834b01540d28cc70f1e0a545cc41a5832e5cd40a2805b00aa0d6c18f83a70aa624bc66d8b5d0aea07f444f838518e9065eacb814482c325040d2414bacf22cf20a2ca450af2015444887db0fa6236c3ea886d2cf228ca07fca39125e291a040d4d91431016e02a835b063e013c2bd83892bd258bc3ea80d32cb602040a280c501fe016c468807103ae49b419c86e480b7020402d8145079e015418f835b2bd21f6c3e9857b0712052c0449765175e166c23c8cba829701544b98cd8828b020402d804f0af601541ad831f071258bc069965b2bd21f544368cfb028e25cc1d38a3b148a593cab886850df6052c001804f0b1e1d1c0a2414b87025884aca8d7f0976075c05583ef078502ae1c086d28103013c02d857b00aa0c7c1ad95e90fb61f4c46d87d510da33c44b9856f0006020406280ab2ae2234437d814b019206b415e876e82970d6c30a8c5a810301542bd831f06b657a43ed87d311b633c451c8a1500aa0c7c1ad857b2c9e1a141c4962f01a656a4027405b80aa0c7c1ad95e90faa21b42bd805b2ae21becb278685009e0e24b1780d319f6051c1d380030b1e1d2c1d3814480b702040628161009e15ec02a835b063e0e24b1780d32cb657a43ed87d319f6052c6788973074e065c134858f0e9633640449765175e166c3ae82f11106367cabc860903ae1b5425d84bf0422016a040c16100aa0c7c1ad857b071258bc06989731476013cb2d8055063e0e9c001858f0e9642dc4e483292caa02040eb41ad80aa15ec18f835b071258bc06980c52bd21f5443695710df61f643c18cfb028e15bc0278845067a49b408b81ad0a0a0f0cad892a101fe10ac22f41ad8c7e061a0b0c57b00aa0c7c1ad95e90faa21b41c4962f01a633ec0a383a70006013c2c7874b0156593cab886850df6051685b969b065102ae02a857b063e0d6caf487db0fa6236c665405580aa02ac34e85bd028a55ec4f540ab83fe06b40a281610156155402a804f0a1626f46b9881f0f062c641b9856f289623043fc932f022e0c5caef83b283ff06b40a28161015624bc02a8c5d1c9e1a742de8b3e828b05140278055015605841b3892f2af60e6c51a8555009e285cbc682350a0a516c4308832835b215402a414580aa058409ad699009d02ae02a957b066602aa097c1c9035902ae02a80ab0a161a742de957b02c2013c4f592f52812053409a40ab81560154abd8161009e05142de812f147626f450b414580aa55ec0a289ea83a75954b719640828b0154abd8161028a1a740e98a2b0b36206c436867e83a702ac02a81610af2013cb2a81172f562234b4c8c6c828b05844de80552af6013c09ad699142d02ae02a83732af6013c1cd856f0006063c05585bd289649cc3fc88f7266e032ca2481c1021a15041ab827b0b1e147c97a90ec81570154abd8161147e) (q (ReplayFast.packedGroup 6 0x12c2ab801501a9001e02580550af203fc1b6895f0192155c02d8015009e142c6b181f91036207433386650cc221b43c5920b019e067c6939215078a047434286750e6624d437f86fd000d03fe00a8c37002a30f4027805b0192039c0258557002a008c5bd836923e6068440e40d58efa3032067c04b0aae00543be8b708193032400a8b088193005461b80550096155c6cd40ab8dd61aa433a4089982e0f245864081818e18ca02dc015141d012e00a804b1519015661f8015809e0054282805b0102015404485670eb602acaec811f0f124d74902886d0daa12cc244812d098a130402881531a7d02ae02a8081002a1414044875b2ec9022602a8081011215e4aec804f00b60054b5e97090aae184c00e8b3e8113247c00a40558102155c02d8055100257640448ceb0af2013c00e861316b102260a48cd68103016c02a8015025e0d9c2aa85050096013c4648adf0a1615e45668513156e20cc43088690fa616642a3801d14b5016e02a80150192142c51d894114862684a2d405580aa016cab1804f002a02042ab80892bb2144c3c4878b10da207406a801d0b2a02ac06780eb976232c2055c04f004602aa06ad1f320f5033e2b683d72c82024c4f681111afd02ae027801d2d320c941008d3f2caa590404988848113155c027891f2e1215e400e88212e1d020602a805b2ac6013c00a804b15be142c566801d15ae296c3439409029a5a6454d405b80aa013c1cd801500b634dc040850b14762504aec878d0f86516c50b88892c81020602588c915be142c67f8acd14d60d8c2898ab715360a8418d80ff0f7e074a02dc2c900ab022402a85570102016a044c055002a5c2c2ab95d90f4a1e2c1d28c9881030e2c712405580b60054040808900962aac1c5851311222b3455b87d5046e21b402a408980962322040c50b0029016e00a80ab0aae0d9428595d9023e1e343e18ca1063e389419882c10daa5d9448f964119b1005600a855700b6022200ac08901020054095804b009e033c7278acd003a0512067ca4d003a033c54b40898102005409580890096013c52f801d15a2033e15187ea8103005404080eb019e03ac02580d513de5e32075c57b0316155c1b281290cd2165c093811b01ae206a067c081019e558c025888d15ad033e0d7804b010215ec00a83290df2151406790ab0a8e1f5440d889103061cc2040c0150256012c04080eb153e2ecc5704081810203ae2ab8365023e19a2040c04f004615ec0258a9f14de0c6c4aa814d06c6481467d881b155e166cab1847d15b5005609b85790102005206bc86d240a1c5c1cb96232cd6562439a81cd01ad0056095801501d504d6063926a81d7056c0274015826e04d400a4055aa8a2b5a00ac05501d6012c49181370256013c56688b30402296c1cb8015131a0c7c46840eb809e04ac748813701d604d40a240eb80aa04ac027804b01d622cc56640eb80aa04e409b804b009e03ac0af835b11221f543ed886d0fa6166c30a8a55046e11e4528415f809e15e40258a4f0306299c40d40eb8256012c0278023026e0804075835b063e234470c8a4881d7012c5548a4f138e219202ac12b026e05242bc804b00aa0d6c18f80eb2c9d04e6027812b0096163c09f813902be051400e88a70a3e40320afc15f009e5a6409b415f827204dc2bc812b0096013c0b088b3154a0e2c0af4161826e058409b804b0a9606ac52741618af2012c1cb8ac31556263c0ea415f80962af40c68aa4827304ac02781370272056e74881458096296a09cc04b131e37ca09bc089015504be0258adc825703242ab8a4500b715e402d40ff872215e4436873701d71a1c56b40d580962a6a067c58f2969032602589dc8157012c56f40898aee02062ab805b9326165a02acaab0097000c025805500b602042858513185a022460d408180aa013c3ce804b000603245848055018a55ec001804b01021e3c9ad80d50156180c06780eb180a15540fc830f0cbe09445fe40eb819e062c02a957b0006012c040878f26b602ac06a838b0af21c5c027839f01d607e42c08baf0496206c18b829e81d7013c02d805502920354040804b000630bc04488fd183a206c45d40cf80aa55ec001804b01021e3c9ad80d50156180c0a4804f0af2016c5be8b7516de160447e881a81931e3c055804b0006033c0648ae2819f02ac06a80810096000c07580cf0aaa0a5461c40eb8f1e035404080ab0096000c5bc866f16f9035604080550096000c0278c410aaa1e3c3ce80ea80b7012c0018d9501560154abd804b0006013c04080ff0f1e4d6c06a81490f3a03ac1c58d5d0cba207418e920b00b607e4a6589450271016e05580030096020407f80552af61e3c9ad804f0f3a03ac32e831d0af22c2c613805b180903ae02a957b0006012c9ad80ab009e2c342bd83892b5e56b444f80eb01a6051c33940d580aa55ec001804b01021e3c9ad80ff0156013c06a838b1a2e554432e86fb0d0a0c5c18e959d16de0a5460040d58f1e0204025800318762dfc06a8c4081ff154c2aa8c2681d702ac0258003161a310449b857b175d033e055804b0006013c0ad80c9852a2c1a055c0552af6012c00180c90156032402a957b0096000c0408c150aaa305c2bc80c5009e165c40d881d240a21b4905878f16e24d6c6c181f91822197c0a4879d25de30349da8afd0912) (ReplayFast.packedGroup 6 0x11c2094c6af2399038e6d680df025214e4bd6815901c63aea094cdd5073a11c4094847908fa09f40638dc884fb128c13e921f10e2482c1488ba923f6375c5bd44a385222e7223ecceb19b2332c68091fb187d04a623883c91baa36b4069847d073a16bc094449b81c62eaa23eccd7159a3364654836d072a11ec3b388ed0522197c2238b9d0ac2553a094d5130d3e03d46ea83c9073a11c4345857d025232dc65c8ab71c860a444388b912416031c1b895fd020a0ebc32f82212f1d11c6a8983352f5a11c423c936117ee2f8c23e8bce88e31b3c2b083351b5a034cbd6951303222fdc2388be32b8602c45dc8005179e0e44272847b088e23b2238c471090a142426d83351baa544c5fa8bb91a02246a240c43502090cd6a89833517b2544c34f847901ea2fdc5e7847b1d1911f634f868701ea417c09444798b164d52238d51317b10cd624084792a260cd423e95c3227a11c418e893914f911c689e847114e1120623c833508fa570ca8995430166565c240829516c112062408903052a2d7a240c29516d911f6a898be7070629dcaa1829516c90e0ead3878910da59e219ac479066a11f49654335aa260ce41c183a1066a2eec687831d12722a0219ac687066a11c46878a7088fb037ca898bf708f21a7c3439679066a21c43c595a72a2636345dc8a7d0e8a575c3364479aa262f1a238d5a712721e2418e886d2cf22eea233c3972f1511362bf8e3f2ae10fbe981853f26a90fa62e0963e84bf40fc83c817122b9019e951806680ef0fb403b978107d107a60a78151162d01de1f68d070326063c0ca80292ed201dc03c80570016197c1a8833f04be09a41d3940d044637ac6fd94e703d10fb60c980e50b6203b21f5cd9119ee05bc6dc43e98016197c77243cf8e82546a06ec0ed09360d4419f800b0cbe097c06e43c98b760f1eabd8054878742c4796817b202109961b893dc81b7099406d82d483cb0c6c18b804f063e032402a81e5009e0c7c064805503a2005418d80d504d604e4003853110da0f0c1478080878717bc37d8e6283cb074400a82a51c460ddc0f280c30daa51dc6e28138877f193c11843b983a21d32054c37706ae26ec05480bf07710ef64d989c30d521ac48f143b98676547a1d9c0c708c25324bc743a5a5ae074a1c9c437008e0f821a4c4150691000e0018af48703000c55f4379800631aa1b9c00317d10d9e0018e8683a3000c0e8436380061a3a1a4c0032c350cce00187c48663000cb55431b80064c72187c00316cd0bc60018bec85db000c24042d580062ed2164c00315310b060018bfe857f000c62942bd8006311a158c00319490a8e0018ac8853f000c645429780062cca146c00314ad09960018b1484c7000c582426180062c9212bc003192909360018c788497000c49f423d80062dda11bc003184508be0018c0e8423000c61a420b80062e820ffc003170d07f60018aa683f7000c56a41f980062aca0f7c003151507660018a7883ab000c5ef41d380062f0a0e7c00319b907360018b4e838b000c65641bd800633920d9c00317dd06b60018ba28357000c65741a5800628a20d0c0031831067e1cb85870f2e21c43ca8735036a1bec71a419780da3b32070c0e112d24c220c6c18d20161ac480740e981d219b20c6cf932002237480741899a862d6a0c1c13f039214820b1c16f2031058680c815fa0ba05bc79a415b8a32396a0a9c71b0e3a071a0a4c5851149051600181ce8273000c56941378afe1c5c0c4855d0a624814436966b2c461cd4ac484d508e21dca09ac61f0e7904be03c9462825b356c425805882571584461412987ca11ec8c8412787ae4c0c39484c0823b098c382811d1cbe10548bf411d88425d5a08dc0031955046646687348223160c41840ff800631a206ac003173d033e0018b4c8193000c61940ab85622182044c293147d02060018bea80b7000c3704055800628f2027c0031925012e0018c96802b000c670400799c6000e001804f002a016c003814900960074616404b809e016c00380550102012c2ab801501120db40648579019e03544d080ff15c62bfc28984790b2e07e493a881d0cbe1b543c5890d0156349a07fc04f000e016c02580c90af20224302836d00aa0204ab1855703120054309819f023a046406b881b10c212a42cc40d5809603242bc80890c0a005461240cf80b6001c0a4801518590326025808906da013c02d800700aa02040a48557002a2c346188b7f0af6181461485671342307c28984790b2e19a493a881d022e1b543c5920b250a349cafe80ab80a607ea044c04f00b6001c02a80812ac605240258557031200545858c41185e2df42bd836912be184c613819f022e047408c965501ae06cc60e405580b6001c0278055002a00743e84055809600540f7804b002a016c0448579015618141b68007029201542ab818915fa302c30989a1033e302408e81190a26035c6aa40ab802a012c0f7804f000e016c00a804b011215e42ab824d15fa008c33b861316e237f4bbb405596060f24606400780b6005402780c900aa00740038c2b1c9e3a446004007809e016c06480070b5a007407f8015100a012c02a80ff06da005402d804f000e142c0fc865f0cce04d45bd4007802a30dc02a8579009603fc1b680c900b6013c00380cf116602ac0258557002a2fec23e8920819f))) (q (ReplayFast.packedGroup 6 0x4f5c61086f2851705a4b6993ab0516495c2a242839c4e4f5c98b859f07a503ae1cd95752a26011408b957b014a4d841da80432b0e00a409880eb0cbe081638680590f9a373466b8b5918e233ac4de8678833b373465b40eb814a0e6cac3804300524d84a89804501c255ec08b855f0e820fbc0028557134e0d642a080a701f20a0c1448205043e019c25c870d00b21f340ce878910da348c0758cb88a83118425c8e36876b01149b0957b01c21c3408285410b3e040c1f6851b000a12bc229874101ca16c41cd89a7075a04c402495130bb6154425c83b52aea15b409487cd06b25424486878910da544c33e92050aa515b6386805911aa07a48278567a09a11ac82b4129a2061a8c0944545930215122a0c10301ca04142d8810f026201241cd855f01c21d04aba956b05e21504b7a89a7075a159c22c8e270981159e58e83ef07ba08ccab282288a8b31442aa9054876b53dc929944103e608aa070c39b076a0ceca89804501c255242a2856116d255dc1b3853d02d2117c08a85b08aaf4a9c9544555a096411467a9052824b04945bd454587360ed4022954901c20ceca898467014a15845b480292aee14f4b934467811a013408243cfa09a05bc80440e187360ed419e83b701c20bee141821b020503862d5839b250e376409f84b90a360e6c9438dd9027e169c1da833d0aa20114a8985a702d2417486c90e721920ff462840458aaa0e6caba95130a8a1bec070804516b2335c675873510ee1e6c2ea41198b8a5002022c0e1008a1a7c2a2839b040255b419e88d8808b1554022855d01c20beca89811919a233a42338b52823339ac2aa4045aaf615540228e6b15ad038607080458d3e0112070c55505f6544c2a286fb26c20c941db92f32a4a33a45a98119198901162aa85610a8a0e6c10083252d2655b49de833d1a5a5604070930924a60114058944085f749a417d957b15190bee2aa951324d22c242a286fb24d215541cd95750aae0c0c17d8c3f0e6a21c49058e2d01a60a0c19e83cf186e1f7c61e42fba4d20bec11d8b7a85f715541cd926905f620545bd42fb8a8a155c181839b05060fb406982850c4e0bec37d92691c5a2dfc34983712731155e2aa839b2aea544c2a286fb24d250349798c370aae2dec61f8c370df61cd496f8c3c8aaf2c2c5718b0d0fbe218443692468aab49a40648e91019e001cabd81390a8a1bec39a88710f1622840ff455381a6204cb11936119b1152e2b181d08a8b0c942a24547aaf604e22a2c39f263e0cec100830c8a870e7caa5447da8b21ef4176439d8c2e4fc21bac5f303c106fe0df83751509049608f8125158508f661b811f04790e1e322854286e70dcc1c391c307fa46121c3c407080245ea1b9d19522da104c8d2430f861e41ac8a681751ec10c3e187906102ee3d1a187c17903023c4a0e2cdd1143d06ce0d981d3072a012a0d9c38b070e06ca0d0c1a1049a0ac40d58e31038908de0908236835b074402a4065835a074434f806505ab0dcc23e41d9864638520d6c1d1002a1a7c0d6839d064a34120d6c1ad00cb039cb918064835b1a7c38f874307925abc0d68a6b052207620d6d6af0d3e03d41b982d5035a0c3ca288871241657f435791ce85ab1f7c430886d05220b54b4281b280c31a24ac594092a52018443840d78b0e035a29cd0791f0a05bc81f4537a0c63d240bb91508a5b14ac2038f7a8a571474264841d080a3d8a264c421083e132228ec63d2e36108c206918c88fb03d423e4517a1ee3cbca4490d28a2710bca17450fa1da3cbc0bb90568a17415c87681792165141e29a949489d34d8405883e089cb4dc491a44bfa0aa3cb40b790108977415c0b7901289534264823909d212a104c62844a783024142252c72b094a05bc0be9050894b3ca40b98f0e8947170494743c58d0e2fda1b3c53728990bc629b943484af1584a12956a847b30dc0928ac0842f0e2c734420b82ba5acc01441ff83a20052032c065073a074434f81ff01ce082c3a18d05076a086c9df420b894e07fe34f81d10e861a7c07a836700ca0744b5783b7047a479c0ff91ed0446449412880d483ff0fa49fc406580ca0d9c25140ad84ae0a4c17840658d3e07443a482690746039c1e2925324aa07fc11d82831be24a84123827d035e031cbc78217043212a47fb91a71f763e140328097005a12ec05641ff894a1e741e284e503a2082c34f925324be039c3a48d751cfe13a40ff866720860a5408f822e878b129413e80f1067a343c30883c503a2141c2728201097d13960fe829514d512fe105869f0e9213a40ff8295097e08f635891ce83ff08f46a181fe894b1a7c252868506ce0f1427285068417095c14a820a8a0f1a1c274c1ad052a012a272c3a303a2136a252c1d10d3e12941ce84db8e863762252c4a50945135626a84da89471a7c07a84a289b70c3c14981fe89ab0a4414a81d2894b1a7c0e88749094a442a25fc25703fa012c15e836d0cce11ec1c8860f0d6512eea37877489531ab48d486ad081e3e2a252c69f04fa129c6ba86ab1b9e007492a925301ce0e8c0e880050e92023425284a909760a0c696821b0e260c6c02d916289770cf447c85bf0c4e016c259d1af23c2102c8f544a9843e12c2253c0e70205129600e85228947074423ec749221511e67018643192109f613e811b01c631f213ec11b0526) (q (ReplayFast.packedGroup 6 0xa2c011401d81ce040c07895131d220074386805b1aea024c011905f0a46089c0e140f1aa2606d4748801d01ce01940e7870d00b60e8c9078d75075e0edc19e80f11b9e1ae408180930046148c0e1c379067506d60e180e70369070e748951306160e8c073920f0ae635d40a3801d1b6e070c2ae81ef06623894125821101de0b020f7c22f053e092402541c383de07f40fd82c905e60a8a0dac103003a35d4a8981d101263a44011905f036a5cfc113852300b61c3425941b58e8e0c6c02d966e835710fc4c08022833f0d0c011419d89be14bc26e4155895625f209bc46d21a5048635690fc82370c8c42140d987160cac3ea886d063e161c4b9873501b233ea077c31d07160d846a0893919e6252c10b83732c9d03660a386fb03be28ea011c023172228b465c80d918fa0a54658812102a9008e516819d166e32e44518bcf01de008c65b40ef9972036463e8a2d033a2cdc08d9543156e03bc11d924f06720ddc422813681df21c43ca87d72b121cd4b11966b01de1a1406982eb252a0e7c62b419d945a03640da8c7c826f1f544698c1a81b332e408d8a2d026e09f459b80d90e7e32dc0ce8bcf073606dc06080451722329c62b836b0cce156411a9630833b046c06c873f196e28b409b827d166e32e44bf81c32af62ada06cca2d026e09f459b811b1972038406c4137823632e46588741026e2cdc2c3819d0732315c1f785890b4e55dc9a88ca70aca32dc4528ab6833b04dc59b8cb9023632c43a080e1179e0e549438d371bb22adc65b8c1b0aba0484bc58ca8826f32c4411811a8243046c2c4813718fa55ec5b48ab70e821cfc9b08cb1196e329c0908dcd033a199c5c84137826e06d459b819d1722067c65c419d994e046caa183b3156e197c34081210339067e1ae828f179e06ac30188d10402315a0aac13708ca2e440da8b3719520d740d59206826f04dc0da8b36826f055455b81371971055608d826b18364d844b98ca8826f04dc65b81b5166e046c4518bcf00462e4414a8cb10e7619dc22d4137836a2cdc08d819f195205544518c57179e04dcb668b90836b046c2b0827d2a2636346588bcf0e7632e465b9451051e21c45c8867b0f1e11940639403156e1e5c4c2866d07dd06ae1d3831f1262306c39680d8834b14d4bca41a1870208dc0f7416589a243520acc21b043a05640b2844503420f640a941a183420fb410e821b02ca110c279956a83430c0410e821b02ca110c0d083ed09e213cc22293ab1b9201520d0c19126ce369a0b2c21b043a0594950828a82cb4a8408d816507da1634ab5416582ca0c0403d83ed03ea051c18b84a90df613d40d581a116223164b35879b10ee1cd20d0c31705ea1f1c3e5878b0f3606841c78585036906862d285630abe2ce46bc8b2e82cb0c0403d8159042a0fb40fa8147062e06849b3929d02ca12a400f86fb035607e45288abb034a2a520fcd51906525a9425e41ab852e06ac15f81a58b0e1f2496c41a1860201ec0ac929f07da16340d086ab03490686a07951313ad056610d83ed043a0c0403d83172cbe18c4317828b095216340ac84f90a6a12240d096050a0e126c02a41a18b1a16940d282bf03560e4412682b103a20684059893903f112a60b2811309f2162408d43eda692087410d844307da0c041f7c70d00b2298c65c43ed843a086c14543738d8e194c38086de8387157473680608353159491181a92a3a01b40e140a9986e339c36d8cc48027004c054434f8b0e33ea0b9c17319f50c2e0d6801485f7053407f42f78b0a33c215ec0a3095d0a0e0ae830b005109ee1a59642849326f415e42059e7e318c78140c1818206deaa9940d04760dc4a5282210e1d03060708741073655d4a8980450182090c9b08169040a146c12481b718a2413c65886af0d6241540f69052849338cc6c741b7840a146c9b0827b285e03843a0839b01820cf41d782050a3609ec113859f26c20114a8981690e1a090c1a983512aea0e9c0db810104360a1c929868305060dcc11084a90492155444589b085074c449d541b7844e03e40698083062e0d2ca8981b7011a36620dbc50526c205a4386954d022e12e41b985410f9a197c0c38dcd0efe335c902886d102606da13dc2050a364d84022951302d20304121834b01c2040c082827b1caa0a0c4c084b9009a55346cc4283a6c239540b48741073655d40f6870d00b20bdc14182fb21c2434c2048f2e85f71aa435190de85ef3c3c8278409209908169b0839b01820cf407087412aea544c02282fb0206039417b827b069e39541f6949d04090fb60b4850f18a2413c1dac46b20990d3e9b08e7c840b141c9b081690e1a157c1fd8e550516495c262811700b2143c0c686a304090bee9b080452a260e6c060833d075e09a41d380930436089c72a8d2305f50cee8dc91d9080e467a17dc1690e1a01646289047209e414c826861b00d61ac49e0428b8a3a14ac264852d1ec10a0e0f488d4831b33a4a908c6c81d70234a7440c1a93a011407093610e1a03aca8c8741073655d4a89826902d203046de8105020200141f68545091a5534141833b08c20ebc029822700b22bac0c687cd023e2dea060c54501824d84022951302d203ac0708741073655d41d38193091a553419d834f055e0ebc14183b507de0bec2cf8e5501f20a2a2a2c0a51c6616c47628028876b) (ReplayFast.packedGroup 6 0x42e2c0917480af05042fd8575044e17e428e9083043a17d4325864d0bbe1184024820d0a4a1484162945f09de176c0859337013e12cc081802925a20acc193805703c228043cf82690d321644b4a8596841b177c24b820d0b2e16643d689a30aa64cec1348def231e45949378e848b3349e495983d51d0a45d2106c5df1ea208342c842c5843a050411385f50bf217ec2ba851d2106192c32685991ee20b142c845999e22165c85d85810806094430c936b2321165e89484032259154e2a991768b233d447af8f410b2237bc0efc269267505069b485fb0aea17e484185f50c9a170423082e12f0e4aa441581410b82395c02a414180320124282811703be59cc9688141018a50cc191832721be09444f189f313e216144b344e789ce0fc2044ca1f011228222cac16f20e5164e7ba8419236d16462c88f5f1e8252447b945918806154c4d1912c8b1f170472b458d8d4643822c0d18f08063dc22bbcf270806432a2bac64b0aea15dc51f457b9e46102485c4579882a3cb22bbc5f90aea17d423085fb0c9a1704bc9978f0aee395c2bc90b908123c8c23680411f9115e61a483fd1e4a420410f8041212e09bc7e545778bea17e432685c11cae43041fe90d08aeb1934210456f847a02a4820414b829655ec646455596460534622414bab2e335c0a58cbd19b238c42aa414bab2e370445f8cd70ade2d1c42f87d5029622f22b7c5651b8e2e7400e828f17c515b6360812f035515ae04996768ac711bc70544f98b0a57f43c992d8895f13e42578f2308263caa257c3ef095d155e7a6914b082a455a2aac26b1859154e20184152321152e7bf91b507de105420491d723024e7c8ce44afa17e105425745458aca16d229ac5351ef91506835906f08123c5a29bd67300fa129229ac409233514be8e78f8d23ce1024bc391aa8a5b549ca08905f248514ae29583fd08123d72295cf6b082a45ba254c4a923263dd420191788a3b420cbbf803f1ea112a6254916b08123d6a254c4150951144619182dc87b70f6c2c5956b07420cbc0e0852102ae1d3a286c40f1e4d0f6e2c583a1259607040ab83da89f312bc79343f7a366463c1fb907089eb476c1f791ba89e70c8c11282dc89e3432487383fd21b1109686490fd0826439a0b9c38b06be05ca0b6c0f902d9105e20b84248803100427890bf07fa433a278c413080e42e2274c887027202b408d84d489cb4b94af542fb80ca0bec06741a18dea068409f903a8803432c85d840121b9137e7bc8403232d137645581028997064cb6b44c98d965b520ebd2310f32075a1bfccfd04761a041bf86ed0b6d13163578348897b12f426284d309ae3f92262cd1f1f7d12f67f38ff309a23f0a25dc6b9050d0f1607980f509fe267c7ea83c517e112ce8bd919508063dda257d0dd083642ea254cf6907fa3dd224ec3fd1f910346120823b01a1126ea0a83e6891f1a644178422834b069427d42ef804a0bbc2654489801a0f82240c4072199109685f842521d10d6ea178c63020500261ad800888fb42cc797817520ad11ee1af877088e33c8485681772091116e10d821d00b51116240949e874b0e94130444386da28da21fcad7193230dc668811f1c5110f6215949682cb43bc0b29058882f10f4209841721b510f685e83ed2175109614690dc87f716acab5853d0ac2095c71b8729098a5562042c3fb0109108e1fd863a85db0fec17643cd87f60f321e8c3fb07a10f9e1fd83e68047109401144198832008a20dc41b0045105e20b8022884311ec0114415882a008a209c4130045107e20f8022883b1434011440f881e008a206c40d0045102e2058022881310240114407880e008a202c4050045100e20180228803100401143ff87fe008a1fec3fd00451046211802287df108401143ed883a008a05fc0bf2d1d0a0e1d0828284170e8410543e5882611f21a4c03306910efe04983be81d303a46c543a38ad616ca1cec1ad2e7d010607c804080c7018c1ce4335866a01921c6d13d071907469a881d08733551c0e840e781ce06b21c9c5f90725038e0718064872b11c403243919cce074214ec29d03a10e3e124975e82ff50bcbc3811c82e7161c2ae817f02e63522146c411004504f613181cd1a820a32007c00f056204f20bcc1790a6d0e06288802286f7091c7478f9686ef04e406780070b0e03fc4e980c8825b04b4759426f84a217b413782990f721edc41c86991b410d5e11d837107360d5a168c2d1147d0dce38687231f850dae2b084e880ff18c403f8589251d05b62ed816c86bb287c18f8a0e85a30b443458a0a8687023404380288677267c19b432b8e1a0c6e0c6805885eb366414342f389763cba14bcd230045093614b824c816b02d437b42a7aaa6074472c84e5054d0b26ae092a8830305dc4e7906882f305e40c08b62858310f43508022857f12740a78b508563007c00c80f6817f02fc95a800e823b04742228022854730dc18f8c98852f1ac4589428ba1be09f635890f4849b398486e41799eda05e478a42498a96158c02a42458bfe4bda11bc3e5004508d64369451000d08be66586db187d084e95e824483df07bc1f941fd8e8203820fdc6b928c6016a0fcc509190907d63918a3a83df518cada928e83871a4432295dc836b06d47d382511f5906d61278253222d03c6247821281cf0dec462405b8886))))) (q (q (q (ReplayFast.packedGroup 6 0x43f409086a71129000e07d8003043a077207dc003043a0a72001c00300aa024c113803d01ae06b4328861f0e8604d407d8081065a0edc0f2413581ae06b43a183b700dd03ee00180d700aa00f411380930ca2075409a40c98cae0a12056c0d7035a0b52001c055000655ec09c80fb00060c2c1b6871503ce020418b80d7039e004402a8325064e033c06480ff05f60a8445081b10f11000e0f380d7039e13540f380d7039e06b405680fb03ce0c5c00882290cbe08fc09c95fd10c248141d28011000633ca11fc5f5044608fa114c05504465e3a0f3c0fb03ce088c1148e7306e2098c12cc0d707720152114c1ad002a03540f380d7039e199c88280d7035a1d0a0f3c5f501ae06b40f389910d06195cac8832e83cf035c0d681e72d7e01ba0f3c0d724825b2a07dc055053608a403481dd05ee0cc412d825903ce03ec0378d99055623ea198c0d7035a584cb258657065f235c03742f78536015411482f704b60412196d15f04e2449a17bc1dd01ae13540e7423f81ae06b402a8ebd047e22ba14dc05501ae07741dc826381ae073c88286af21cd077606b81ad2ab506ce00881b283170d841a740db876208b206bc0070022033c131830b01ae036c008837681b7098c1e3806e81af098c03780550a8e062c131830b06da157414d80d505ee21c43ca80db2b12588cb3589330d0a034c0ee865f1b9a36d4afe8109006a218443480d70ec635e20eec0550dba077217bc55d0f16482c25040db8f2a588ca6f801101b50a6e131830b00de0dbc02a80111b0e54cc0638ed684c7004413180cf00aa01141974263809e098c00342758d86040c196810484c7004406783a703ca161c1d3830b06c206b43a3838b00aa0ea4b2787d50d0a481435f96230cbe034c6798db70271074e3118e568367098c4b28b3e828b004406740b39f16472c20491a880df06b4008804f019e005407f836105ed0196233974080230044037832706610046198831700de0e74032822300aa0c2c00881390aba0db400e81b30166013c1d497710fae094c13a80d4816700440e9813880cb004409c8055003a06cc03281cf06161b0c32f8cf3009d0046037801100aa02cc0a241d380aa00740d9830b2bfa33cc43081d30536012a198c06f23f20a760d6829c853f436c24090e880df0154008829f00de0d540a2429f802206b414f432f8102228c003429f86520a760f294c485330ccc0088330850701e44074235810611c40ba84a684171214284880283ff282419a8bf083c74a8451292a883ab00f492c41a18a56078a0aec6a50c160446176941b0845037e83684d3235d02f627f8fd680371c3414c401180aa570c0088007003602f40f28139003a037c040804f06be1a342dc40df82720a7c0ea835f022100461928065039e006c05e81392b8649a400e8081074249140ff8e8901be15741d78359065e068408c80110cd6057414181f30a7e289c2b583790a46069c07c92c50cbe1c9411a8860834f0c3c2a081790812066c7a5401180223aea0d0ce8901be0cbc27e820b02ae3aea00dc01b039e019402a401b834e006c14e871f2b8606820d3c29d24d2570c38f87470e0e20ea00dc3a100aa069c19780df06c616d43f0815700350d8e1e495c3053a1c7c37a874706c61c1c28f91de853b015414e801487031cec1cc867706ce517c21986c283430d8c28f870703410ce603c81aa865b11642b642ef820a0b5e22c811c858b00f4a2042bb8a1228d214cc1f500b103360628d0f019a48c408283391c8e010c2eb420d807a19420fbc4ef28d1077e22b832c83bb1af41de81ce80c700c4042403d8aea17e4326803d2542087c01fc577217500f62fd8575210600f42fc85f50bee192c32685c103ba454c8ba91c9226a00fca5f879f0d32077c1fa82e11fda494c03141df807a15d42fa81dd22a617dc8e485fb210617e48ba803f297e1e7c34c91350c96463c0358def26f607da031c0631ee645549d08419239a20ac8da41dd8bbe17dc2fa85f90aea00f42fd908304a207743d187bb0f3e1a642e0864d04520fd432592531a760a6435191911bde44da0eec1df03ba5e648a441f784d24cec8e341e389be45f20efc03f0fca0b5ca5f8251239106060e780d50cce00520a0c8a925d9042e9b587450dae0ce491b40578c361b1c177403d843a089c2ba85fb0bf217d4325864d210614740c0810b1d0a1e7c34c85910c9a192c2fc8575044e08742fd90830282015c0c085f7095214742fa810b1d0a1e7c34c81df0f4e1f9c201803d2055077e7a8912922ca268c6f781df22ed06060a080570aea089c2fc936903023d44811816f20d106060a083e300ae14142ba85f50c9a17040c081e307ee05bc81941e38aea08740a093690302015c2fd82270bf2147484185f70c9a177c74282510f4e1f9c1ea84970a4213ac0f1849f0b29078e80e8ffd0fd240da0c0c14100ae17ec2ba8227210617d42fb8f711eea3c2412882bb093e078a0a0c5fb0aea089c2fc851d210608742fa85f70c9a17142ef81810b2605047b88f6d1d0a126493741418302050420c913323663a143cf8699134646d4a758feb03ee121c171861b249a46e20c0c14122e245d47a891291d0a09443cf8699134645dca758fe1090e186c1c0917b27b206020a0c14122e23d4420691648283050420c8403231505067af83ff1ed9) (q (ReplayFast.packedGroup 6 0x1014a17813101760004202942f02620a7a102cb7319860ca20e9d697275a5a5c4d5831082e70fec54b413586be33ea098c131087a4daa098c001026211c4202942d0746000410f813108e20a1c22b8325080a04d47ee8be2826b052c14381732f660da4646413183a600041928405040a372c023821f0726075411383110a160d540a58b5101820bd411f8131054e25dc37c813486ab00040ea8325080a08146e58001080a50b4096420588460ebc000847108820d54202942d040911c607c813d0d760a8222bc14502791106000821f133d0ebe2118001019e14fc06a821f0882118c07c899f03a600041c980cf0a7a4f5c11384410a7e035423180c7044a209c2e683af08460d5422b43af84b23aa41d793a92cfd115e5f8845716d5110600081d30726033c29e93d7044e1164220813c88af0a545e34441904e1ca41f48a0d0ad10d560e98001008e087c1c980c1050e03e409e82a106aa1aec11f4423884610f635c813c8847187c0e980010726033c29e882727ad1036153966900a510160de80ce80030004081436997c60a3c5ce430f861e0da47b584051ef10da620f840d232d0c3e8dd8f8108124682157c2af02d21c3408a87dd2d8d08161d18be282e710740b941a7832612349d5417997720a3c5c14135883a33645ce8acd168e32341b488d0800304f406a842300b6000435c813502f2433420490da82f33db47bf846b1ec104d609a80d508463c9c20690ca826b0354211841f080a3c92000c1d3020a035409a81bd0846016c0f284590136034c9b5820d0c4a05e4111843d005609a418781a70002081420f84051ece3cdc7b286a90ef108168418205081a01ac7a0430f83a6041406a842300b60834312936b08b2152c1878f6d236644cc84189e904a257ea187c10503a6035421184590a6a1aa420b82510ef20004187443d83a6041406a842300b60834312936b026a06f422c8f11034e152c86d8535061e094420bcf3908124452187c61908d644ba0d3c1a7210608142068f731e8226247b84205a31e3d7c8c8882d2259069e20f8405040a3d9c79b89891ec905e608280d5084605b41878179080a069a0e9c1d3082d10de3d692b32a0105ce5668c8d02e62d1a0e9c1d30185108e09a81bd06b5106686190b908e63f22119c181045a08cc502929e8817267c5f843ff8c4608321fdc151029a29521fbc247027a06b41fac3f506b6439c86c823719b23a045a343f5830204f409c81970a410f6e0418c0707de14e21ead0f521be101c86843c7891a1482055c0ab2bf90ee61d081570b910af615e90c4876f42ac8578413214d0af6871841321f102fea1d82bd101902d605f80b4876302a411e9034875339041944173831e33640b98cd6874710743ab83a2874b1aec92c43a3883a08dc8c5439da85a1b6408142e585e20d3a101c1c705ca080a1ccc2ed0f7a59921c0c5f906650df62108a3e832b03540ca923886770a1c0de833a8187030c85e90cd07fa436a1bcc47900b1000e1ed800286ef49f4001436fa8da000a0a5c14b00050336066800286d71514001410b8216000a1b3c38100050d8e21e8002834b0694001435989f6000a03fc07f0005056e0ad800283fb07f400140d981b2000a1aac3fb00050d3ea2f8002835306a400140c18182000a070c0e100050d166ea8002866b216c001425784ae000a199c36b00050cc64db8002865f0d9c001432d8a0e000a178c2f1000503a60748002864b1b3c001430b9196000a095c12b00050bee735800285ef39d400142d59046000a155c721000502c60588002854338dc001429d8ba2000a14dcd8d00050a665b4800285233424001428daf5a000a131cd6900050986699800284b3368c001424ba596000a123c5a7000508fe9a78002845350cc0014211a5e6000a107d40f0005079e9b0800283cb4cb400141dda6a2000a0e7d3550005073693f8002837b162400141b38b3e000a0d8c515000506b628d8002833f146400141978abe000a0c7c73b000506062c58002828b1d04001413d8b56000a09cc5a9000504d62d280028243168c00140ff8b42000a06bc565000503562b08002819f55ac00140c38186432c1ff90ba8187101414690b8817702ec86583ed219d02ee202840b21b902b628980a5825e040a040d3e326920a1a037d6650fc6018a033c0bb2ab1018600185610c3e019a02ac003020a10e421b8256809f33ac3818c7080970b9435e4015832e4c9a009c07328c50046220819e800f238c001c003000e005406b81ad2d7d001e0408007002206b40e688a30379001e0a2800300aa55ec09c8013002a091c06b81cf000e000c02a957b0272202c450400784960184108400380de0c2c00a801100aa001c130804b0006063c1be80ad04760e7ca7e871110ce083c3384007815a0a64037830b0026005400881ad00aa001c0d983a30279001e003806f2d9a0052009c01500aa031c916834523f6004c00a80d7039e01540d6806f0e92030c274401380aa029409a801500aa08ec037839f0a8652f4009401581aa01540278045024204e40c08011035a005406784f901fd04860d680d7009e1d4406a404f8242013a0c0c0d7035a060209ac39b035a035c26d40d581aa020207dd3490355035607d80d48243035c0e7829501a903ee06b8291039d000e09c855d06da000c06b81cf04b2) (ReplayFast.packedGroup 6 0x3e404383e307ba07c422580f7038609a4171820101de0624342846b09e6089c11296cb0dce42ac45f8b8483871c3415781c3038d03be077826905c608040c486b909e6089480996cb133a2dd411382b9216506261f1869f07aa3e7c84e825327a64e3a077d1070d7243e2073cb5b168e15fc1a480ef16b206240738b088313063c18f8939074503be1a48b5b11e606240778b091632046c577853110da1cdcab88e0510a50e8e1fb8b3e871357a41c4930e86e35d442ee423b830208ea1b3ccc515ae4f6c64c436588d60ff47ac435fa1d243b435290da86af14246624245848a170c97b434d99924e7456e434188865c5c64f4241850e0e7c142834b048248cc47241938a6e4a3a076c15b269103760c980ed0b620372198cdd301d50bae17582e9208d0c260968a3a81bf037c8d040fd968e03f45ad42a9807e0ffc2574233a85e0a5a114c4ff0979052e0a58a3a8353468420391da808706a402189952f4e08a2104c491078d02be290800080f71ae41fb404d809a067c0d89751015d0136026807b02d24e342198521096e1442057c19f046501ee026971d02d1013602681910302040c04d80750bb6131c4e2807b02264eaa03dc341015d01a60b48069066206b414f8323046221bc03d8209061206ac0b382a9034e2102198c105066206e40d5433182d24d2416fc323046106e6198819f00c6013406a80c508a24b740dc8169064608c410084dc83730604001834d020606e448a834100d202be05782de86631484119c4ed046606aa13ac145066209d2163c07f251e01f418a420b934a349c3c492050416319c96c8b4a8417082c6a68b3e827f0b1c09f434987123672197d05f00b50b0e4d68400839b0cbc0e640bd928602f2101cdb30405099616189be845f0e5c4a18a4312962772075c22f04c900fe075803e8587122c36593d68547183431c9307004908be117840907de433a0b9c2a30aaa18dc0b9893919e632fa151c1511c5e053c52689a512722cfa132d0cb0a1a437212ecf5d07de461a12cd0e721fa101c86c41e983d231840a68b44847b3a9482e423b87420ee40e04051809a0144a1d421980b202d426b837d219502d68269053080e413a03bc04f19ad005e03b80f3018e005a03bc077036e0e6c00b823b2ce2187c01e815306ae4bfca0682232df6099492a401786e2005c935823b0dde097410c92411171005e1b880f305621ce40828017044a02d2119c451037a040c002807503bd08be79584071e4902ee11980bb045e10247c24233a38a465c2078f78845f101c05d4207a12a42641fe9096837f01d41f541a383620d6a075c0eb0af505ee85383fd215104be23383e081d710541fe8f2480c7024c029c105035a0e8c0df806300a603ac0d69231047a3c1a075c6af1e4d014e03181bf035a05ec07583af00a610cc1119599004e0a9c66786af0345014e0d6817b01d60ebc0818063246204bc02981aa825f06fc0cf81ad084e01e409783bd03460a9c25181f2834708f437a83b101521314813417b840e04140bd81ad074505ee08280a700c606fc0cf81ad02f608bc61b9231046609641538ad7198a0a8c2ad8365174a068c12882c2846748c40d686f5076242341a48031204e017c213902e82f705ec918823c82f7040c35786ad02f6420c2c690dd00620874097805d00be425a103c103020a018c0df819f035a0e8c10382330d5e420c2c68031025e017c86542338152565411e4207845e02a41538206845f040c35790830b1a00c4097805f2055081e7268ba480c70414081809b045e10cc36186bd028a014c2b580212f720ca4103827f046603da018c0311d0a1e84031422f833e193c35e80ad035505ee0bd90aa801325744849529071208bc62080091999014eaa98052853b10b41af41bf837e024c14e8104869f174c118429d853a0d3c1b3874522090a761a78093033e06b41d6829d097e038426e434f8786051419786c308660d3a1e1c093033e040c1e184bf06520c0432780210d7a04bc0d580c700a50d9e0df82592b2a06b41538367024a40420dfc1ad01260eba092c1bf047a0a5409243ad835a067c082829d075e0f0c25f83ad2ada05a21d7c1050747031409f429d84b21bd414e83c901c615ba1afd0d1022e0d7c11183c286bf0e8c3b59279005a0d7c21990c12cca42221d1c05f005e0214016435f822e249a016c02d1e5a102486f402d805a43420aac04d2e8205549d542c98366019429d8104824300b40908f651ee2101c7c1412182420fbc20491a2824346f4207918e805b00b42bc90de805b0b241af812121820e8c95091431c1a0ebc6e9882b20ee440c01287ad25660fcc0de84e1036205bc9d594c9207a3edc88f8dbf005a177c2e081e125520acc47b43f3875e374c83b82f5097205bc81e43afa3aa107c8de43a3a1825e1c957800d03ce5d021afcedf1d2617e429343558d3620fa090c2c91eae3e0c06a86230bf25e1c95782e1037a003478283e103623dc40908e3906bd0b261aa8f5705923df41f68f7085930e8c0d894c91e76179c2768f1909d6440c27081bd099a346470693ab1e024a8401b8f43004a1eb495981e10566015c7c4938705910e8e7b88c631e0a50441afc46f1f0d0d561f790de85eb0fcc1f885c109110a7e0d983f6843f06f414c41319eca094479b40bba34e0fbc7b540018002))) (q (ReplayFast.packedGroup 6 0x17e4012800100ca19140a984ab053e06540598001271a0254918806503620e7401280230422027411280410369008e2fc802500020194322815309560a7c0ca80230167040c08081a70685008e0128095000201940d8938d246217e4322815309560a7c0ca8211096e18d41e58505013a020c1a1804100461fbc40388410a0a5b1c37d84b5028e06745ce409d800217e401280650c8a054c14f938d020a0b240d381bf0b6102561fb806480e715f423b819c804b0194000938d03620a7c2558025018200140f8819500e64eac0d38191068613741f5407383aa1ce4071800306350096000820d053e12ac00281f1096e06c4312936b03aa065401282a706de58641c7840d02160cfc0aa82c90e72089c00186f91f2e2e940948395052611e2012c745004901c627b93b880af04f4012843500ae03e40e6403b80764fb202bc279004a10bc86c40478446016a01dc15107cd0036006803b0032011c1ff8424808f01cc95e94890d8100ee27880198032009610f83f480330094006804708620254bd380710076089c02b809d0176006405940bb843e4fa200cc00d004a10c402397a7012a01c401d822700ae02740d2807b0031015e006803b044e011c04a8431270e069402b8a3a8167465c8d383ed2341027604e911b206244c47f491ad0166469a04ec09d080e3fbc81c913b23a2420c059c35527cd02768f48ff7228a448c81f883f0c3a52b201dc00d008e025403880250076091c1c9822a807700ec0068047012a01c4bd38431004a4174320813d26e228ec0a8809d046e40c204ec171229e45840ed912680330064006843114764fa402bc571083a06a200cc00d08624e340d28019147500ee00680472f4e10c4012803b271a0694190841d147500ee006809500e208aa012c00d008e53241238221004a10c4bd384b91476089400c807b0d82050c0e9870d01bd00960068225086241740dd905d04be101c8188171229d00661be8570801b096482e800d0c6a02ec00c803b1ef2104c7ae86350176009429084cd09d63e4495092a91e8a4e1c02b8f8e8077417420d83ef22fa20ac8e9803b0eee474201dc3ef004a148426692a100ae44ea012c24707e1006600686350176096482e85c10032106c1f7917d1b7e0f6a00cc635017618b43188629000a3de46928f8d1e8a3e4420986a51eba00647c785e3054500662e085cd096e5704378852104920ddc22794c6801b00647c2802500323e1412c820d0d3e34947bc800501aa02742958f6b271a003403d81eb1e1a088c27181bd01e23cf42a780b30d7e00ec2258daf0ef1027612c80d5027100967bc861f0c463e342358f6a8033096400c91c5004a4e34603400d801a1ff403d81bd048e03c41b88502804b09640d0882b23a65e1c12392a122764abc8be803320ba05d460380250aae23dc3d6822305664acc1ba90828033096482e812102c606841ff869f0c46139c20a8ea125424abcbc3882b05c244ac00c824709c23f8c23791890d6a00b40b7826f2052444cb3988f70f52035c04e8659070d04e6273813882c7417412c938d02c5048620a825d04b2417409093e907b5048677680bb000a06f412384eb09c24eaca6491eb07a63eec89192a104aa048212cc30f04b2098413191c5083e3e12131c41107da3de2130c30f04b213d47c04259af0e06f41314255a28a17b412a87e8801b4abcbc3800d048e5d02036c06d0671010e15583c9008606c43a283bb055105266638c9d2b4e2b6a084caab189632145948149193d01f603e933c816b3f3424e8fca806b042401a84010a420fdc14f8005097212ac04b83d307aa086456b80b504b230dc08f900f2012101c8054259897212dc19182db0e8902d60b481e90169086635686af21b9042601a84010a4212e49184035812e09640d98034812f37ec70484071bfd00d62908401000a28ec0758141008e02d425c84b709565b4c10c97a7012a01c4984837d219642648058fcd1f3a43840848035012e09dc173407b80f608dc51d407b87c601ec07780ea80f701ec1088261080642ea130c07b01de3c9a03dc409042203bc1b2807b015d084607780af000200f43228153053e084429d8cf7081237fa108c0ef0209075e0eb88bf1919075e6468b47159a161427241c784fe580a077c0af00020a7c0468087038e12ac25b84b905b2098401e8645044e08940a981952da6084416e82cb07a6075c11b82af056e0dec15a86f90c8208ec07742b794d640145c242b585ba0dec15a82b71ca6245a157c211181a2dd445f837a84c302bc0008087038e0b64255829f04c200141e9426184c202bc0008087038e0b6425c84b7095602340cb829f0d861af40a28685000a153c22396d3020208dc06980ef047600741c687f119b1098620382af015e00040e384b9096e12ac0468197053e03e4077800504c208ec11b81f121ea3e7c1298b9d13320ea437c90ae855f101c0578001010e071c16c84ab032e0a7c2368d7d0a9e114408041db86aa4e3a0e3c3e307ea071c07c82c2838f0fd40c4c3e308021ae420c83fd0bb103be05783e301f20fdc16180af0002021c0cb829f03b60014255854f014603dc1f183dd0686112c0e1820105c609a411b81f101f203bc31a840707aa3e7484c939b260a4e3a077c0af0002065c14f81db000a12ac2a780a3068612e425b83f7028a) (q (ReplayFast.packedGroup 6 0x4e3c90b904a809b000421c8105020610cc21690c1213e434414e803300d6404404285db0ed2002482a404bae42481a020c01d0462036c18b832303d20d9a00ec041047600040ad801d0e1a012c026833700b20a4c0c6404d8002056c020823b0e1a0164029804d0536063c00e80410476012c89e800102b603343e6804f0aba01540539771063a05e202acdc90001014e1928001018e19ec222404d809600040ad801d009a0da4063805528f9013614d804b064a00040ad801d0d6e018c4cc8368809700040ad804104761c341bc800102b6010411d870d05aa038c18d40418002023c374403f820605b4082403b81ea49541cf84b0806f059c06a84ca806b187424d402782b60002001c0031e4e008e04980008007432c00080830046009c0d68105000600d40d58459037100d6000819f043a088c04181050206426430e81cb00ea029c069805f00025dfc042801f0ed61da4171869925e205ac6f783e7020e15f43a98449047202643f98d3908e9000e001904e804f000c82780230106016c8658027000203540f280b102d1009e0ac82e3060a009c111977e804f007c89982672271007e02f801f00010096000845900a6067c034804c8047000c8278083020604142ed80268007000c0ba90aa803f53749c740038106000cbbf802f008e020c00081ad20160b3c1d7400382ee436c04180030209002697886990c3a00ea001c16f2196402c000805f010a1dac959800300c6116422a90bb00de420a001c00105660b4c16790831a0607842f985f1238210cc8bc40018046015c002800101fe021c046800900820d6c72b84e12762153c001834301460092001c0010046015c004835b0362374c00f8003054e11943a280c7051a06dc39c40038002008c02b800906b6010472b85cb003e17042708087257a4a846e992af011a00dc11581f3138a045408b8003028a0bdc146949d2c960ac41de8023010e002495e92a10815000e0048023010e00041ad8dd303c64af495780350006093442b40038046002404392af00060eda01ac00100460024043835b1ba6078c01a80410362020c28281d1068200fc64f8963069900fe0208001004607441a0808700124af495786bd0cbe0d6c6e981e3007e01cc6e68a6b051e29f201fc023010e002495e92af0d7a197c00092a11ba60c4c00e803f00ca01646e682eb153500fe0048001008207441ad81b1021100de000802300120d6c0208035003e021c04684e10362374c18b8037064e2714191811512b2045c01f865f009607441a08067003a0424032c01d134a0192039c0ab1555019e1c6834100ca327c6e68aaa80cb008c04180010a0a1e12025c0010046015c07f800500120d6c0208e57010e02349d884e10a9e0c5c01b83271ba6007c4e281150646256408b803f08a600d495e92af01061414025801d071a093464c97390f09012e01a801f0e720004011800906b606c404392bd25424abc0418505049a061c3bf8781240a21b43c5814912662d4a01fc023010e002402b8213071e1d1201bc0010046015c004835b0082395c2e580350b8206c404392bd255e000c0c195c10652051417b8683077a02a415e403580124a840008dd30046021c957805701fe0c4c0018ccf0b6a55ecbc982051a1d008e00184af001252dc0814009806e00d40048023041a18949b581d5000604141038059044e08940bd82e900960ff49c7907f1f32430c12786a9007d012e01b80030012008c01a8105044e05ec112808303aa01641068625040e4dac31a90810a2e3e6c12786a9109200fe13893d2806f00d40048023041a18949b58003020a081c69d90bb21963e741128def086e420a01ac02300124dac00182a901f217640118009041a000c154862501f24dac4cf828708422fc2012c09f0201008e0018401006a1aec0018461004600d435c8003004900d602b8022804b03e42ec80b5031224b2011c003007d0026200800380ca00040018041000a119c2a480670bba082405b83428007000400280650106010414c8467004a03540118505032a07c40018521299204bc1d985c5009600d40e881450d7a09140048341006e118c080854d0142071c6cc8281045604fc18b81c9249a140c0a3899d030a29ac3bf939d240a2cfcb358b98806f11449d581df068e0d44ac34009800600d4000800500ca008c1228269008207c435e8685053205140e8869f004a119c0ca8521025e012c1d994c926e2020c28280c504d636dc06981c704560c5c004803700e62ff446e8fb280e7101c7d783df223100de89091e51f7200dc3bc404b8082570c1368ae6806b008c0028041004a07c401a821907a900d60118005008200940f8800329920ecc04b83d5275625b45d24003808200140f8819500020194012802303620d0c0d3810100961af41de80350182000c1584035800200d4001c0030655012e0208005032a01940008343034e040406980d5010e03742a7844b088e12e491883dd0362125c0f89371004a008c2828685012a0074060803501de012c0e196c7287a1bec0fb814700e643447cd81d704a626e45ce4095820248c4158800301ea1c3434f80ef00b21f3480490d521a2433c08f85e90d8e0662032c025004603aa020c001037a0a7c05740258002068c2c7812e8047009403280230d760fda011c0250046554c11282ca8047) (ReplayFast.packedGroup 6 0x9c0048001003a024c5c680168017002431a800b0046005e08284590355002e0138003003a005c7938cb50015007600980a4802f18d40048001002e109c21582ee802f000c000800b1e5e3c8c2f2815c8017002c0139349050e000421780f904ad002e00080930006002408181051e4e002c03c8f2508d63cbc6d5845900d9003e235905709a243b2005c01d020639c408240038002056c01b802b0106040c004801d1bee000c00580e51b56005c35d83f7005e1e640074017806e020c081800b01ca00ac6fb8017006e020c0818df70012002c0728dab020a008422c804f006600040d680350056007486982f320ae4284007801f02a2052a00bc003003a005a010c009006e020c081800b01ca36ac0158df7000600742878017857e0ed2005c0370106002401a802b020a0004005802102060074082809b01ee00c400081ad073e0a141a583150c421c2406285b11c362842005c009010600dc082800108b2002c32780370106040c6fb80030056018419586a908f9002e00480370106040c01a801d020a026c07b80170e1a002a00bc5f5003a03840fe8391002e0e6c92f80c903d9002e18b8059001200ac01b80250106040c00e8105013603dc01a8453014e0ca41b58223001611e43e689a502be11ea005c5f50002191c0a9865f001606cc07f854f0b620004323864f0bea043c24985d311f2218c32a9719050900960418025020900de041810500120b5c01a802b01060414081809b00120074000819f08b201b40d580f7252200dc1cf83150696154201bc08302060074082809b0012116403680f70002067c0d580ad252201649f185cb0b9a09340d6803501a6197c195822d01b60d3c2b681fd04b60dac18b818f08f21f340b983410712039a01ac083020a00240008035006e067c22c80fa806f0414000805b023a36a49a485ff066500d60158035043a08d201ac083020a040c04d801d038e00ac000842d043a000c23e846b209a05d4854402f81060bcc23583ce8057020c08281030136002400e8001005600bc0cf81690402020c0818075003a0004004802f033e059c0898105013600ac0b4839f008a06b428284530cbe002c06a80c500620a141a9854f036600d412686c1008100d604180010c9e00240178001085a000c2fa80d5020a114c0818075003a067c0b381130cbe002c04d802b02d20e7c018828506a6153c0d98243067a031422c812b008a06b428281470d065854a1f93fb062e0d9c354910a8063041422c8001033e02b40d586b500c100be000815b0206041403a80258002008622c95be801300040048023004a3ca4010805d00be426c07690cc80430094004802100463ca487584c5217a119c0828103013600740008031210a181c19980350bb600ac0b4900d04d20b8c0178201010a4c5484d40358046002425280250012414401080231e5243ac26290bd08ce181c19986af020a040c04d801d046a085402382cf00f207bca3181f301ee5b240f44025804600240008025006a05dc11a9055006e016c826822300be00c48224037804a008c01a817700424154262904b0d5e0414081809b003a000403c842901ee414c13485e1004e4d249f190470c12123c5014035804604140048025094a01240108103013600740008f2d1e1e1abc01a807901ee00a4086815b00f200740f793e3252223940f44035804600240128f0f03363c840108f2d0d5e0414081809b065a04f400e805b1e4a0d6411184d11e3a11ac128850f0d724c240e380f503d22e6c6618e72804b008c01081050206002409e801d0002176c01f807502b2249c012817d1e3e00e4233803700b63c94235838100d63cbc0b481fb26120b8c02c84cf006900e600482e4806f008c004803f02b2041408185db124e00940be8f1f003a01c402c861b00421abc00084291e56178408840258046040c082809b003a00ac004815900ea176c01082f10002364c7839003098a0174803803108ce4004303833302d200dc0238dcf2d920c8c0f9402180460414081800921b63c9c0bb817d209e176c8054009804201540048025000201340298f2b086a10bc85f90cf0bd60bb43fb927907a200e47cf80f908da3f4202ac001000610bc79340538012009400082ed0ff620d4b0e404d80120094010800121be3cb487a8435085e430486883e508da3e8407c8fd2804b0864145402180120004041804d084e000c010821904f900860008083033e015419580090106040c082809b003a014c0e38685000201342138003004a0f2c0538063035a067c36182750e1a063c02c847900ee0d8401083bf059e0c5c13583cf109a1f34234820a80ab002408181050136007402981c700020b7c0314053820a0004004801d009a009421381030136018c0cf83bd0d7a014cb0182010002067c19540538006007416f81e90acd01360818105013600240008063033e00740d5806d015a07bc94880f7077a01642f7818c8013000421c842d0866000c004804d009e131487f846b21a1013e00190b908d6430a026c77b0005002600084390206041404d842d000610cc00e81c700123cb47928f231e3e17ac35782ed07321fdc3fa8f1d24f21a641e883cd02463c1c2ed82231e1e205c7904009800210e40818105013600740e3842d000610cc0cf804d098a42e484a805f0d5e0bb43fa86990012)))) (q (q (ReplayFast.packedGroup 6 0x79c51a8939143d002e0ee8007800206f451d81bd000e06040088145002605a4005905c8027004417d80068023000451f80030026003e0a78ddc80170604445400780020044009800b00060e5c00381bd147606040a78d4d0f3621dc00781690e1a071439190648023000400880010016004c0018397000e06f451d96230f3621dc0a78015001e254200ac001037a06040b48372801f15ccad4949b001d002e000818101e6005c13f81bd269200541fc80071476002c445905d036604b200bc001002a001c0de818107f20c440698013000607d471640158df6034c0018e2d0025003e0008201073e06f40c0959f061a0fe4183400b800206f40c095a911ae0fe413d40078002003c2828015000e0c5c0de8a3b0016004e000818113d5002e0a7800a801f00040c08015062e06f451d813d001e063c50f804b13d5003e0078015000e06f40098623044e064a009c015001e005c00381bd002632d40c98001001e060400a8317037a28ec2b9862d00b200643e6888b08f204d407e40198002003c3148007037a28ec191801d00320d7a00ec001030200540038317037a28ec1ab843f16a5004e000807f037a060408e843b1d62004c02c824d031a09041e2400f8002007402d82c10bf2005c327845b030206f451d800f02d20fe4182802300760164168862a801f000400e805b002e193c007401d8002005409e8017000e06f451d801f031e024400e812d0e1a0464940832300550076000813d031e06f40c0853f0a6614f40b483f9060a0c8c00e802d0dea1a4469682ad01a21f3a00fc0010302005400381bd1476007c0b483f91b960c8c044800119fa049415d900c803f0004007c007037a28ec0969453261200040de8a3b0032003c866401980020aea00bc001037a001c2908181147604f400b80c3052e5d44ba085f9054222a41d2812c802f06f400c4015837a001c00a8521002e006617a817e802f06f429080250582016c0289740802b00541858007002a00643278017004e1adc0de801d003e01fc19d83230059009e00a813d000e006432780170d82009c13c90d8804f06f403f881928c6373c1168161059e23da00bc001030214cc97f968f10ba1164b3a40158002006401380070f1e0fa4951853f13fe06f40c0801502d20fe417e8323266e521419e8289140100560008019004e00540d9878f07d206f44678709254628ec0c0905d22160afc0d9905d030214cc02c888b047a080400b9242804f000400a81b30032001c0de81810cb6367c1948df92dbe570497f92a3279a5a6c3c78a00802b000400c81bd047e498422c88c71a421a0400a808114010056000807f047e49840c08623002a0a1c5004019803206040de81690646001c00c80270a6606f40c088a902d20c0429f933712ea117409e96f5086610d411640278002001c00c8027037a06040b4830507f214fc29e81b3047e0c8c37a82ad059a080c016c0010dea060405e4027ab7237e200cc001000e06f451d853f0a66117423183d9017200640d980270e8a5654adc8d8111ee1324ae0928f0259009e0d9818f0002001c0de8a3b0a66009c280808b092a1bd4015c94302c9009e0008317037a28ec013814f20a214240fc8ccb03163322013c4a52a5e060459f850920a243bc445832312110066abc80010a6614fc22e813d086a001c0de8a3b030241740b0814f2a5e222c1918909221d001e29f8027260600040138007005600640de81810a7a00b41fc8dcb252610ac09e86b7003900b600080070056009c0458019043606f451d8181027a063c35b802d025a007438682ff241203ca016c1bd0a6614f465a8363251e13042e682d30bf900ae01385330a7a006429f813d024e08fa013c007003206f4012c227046500660008007037a06040d981ad02820032003c007003206cc0d6800c8033009400c811d07ae000402d807f037a28ec0c08c63083a01647e784ff0a5a1c8a012c019037a016c08e83d72a4d00660008007037a28ec0128df7025a00040de80251bee0b040c0968f25fe03cc0038a3b0e1a099431082e30606088c38486c5004e193c11b8323027622c400c86bb0d7200b401589fb0262094420f84168057420c8c8912d0bda1ed2013c5f9005500960de85330a7a009408c943f0982009c015c3d724b1009e0de80250c9e549c09e86b9003900960008007037a28ec0c08025043a00ac01386450c9e08dc1f880df097608a2013d39f004d00ae299853d098225642614027800206f41844025800206f451d8007004a14cc29e802707fe4e7c260853f26064e9c09e402780020b041eb845b083a4dac2a5924305a1009600081bd030219143278d4707e208a2011c03b050d00460c084fe800f00040c081bd02d20bf417c83050022009418083f90a7e14f40038023036600f4013865100f6007435a95ff096e0ab423f84ff1fd1009e00081bd000e00f40d9863503020fe42e686450c3e12c4168852e804b06f431182c6804700040088181037a0fe4003813d058a0072008c1bd004600441eb832e804706b41984011837a0604299853d098601f400840218002285c0a689ea803f0a1c9a4801d8bb2158c09b8fd4802f00041418079084e4c9c22f400b8002287c4ee93db1469002600089ea80072914000c0090016009c00180010126040c7938f2f1e5637dc2358f248013) (q (ReplayFast.packedGroup 4 0x460028001079227741a28a4306da285c00d8a3f03ce39dc51a400b800209ca004c001003500160008011142e000417d8a1f0002002c00982fb000a000c00b8015001200641ae8a3513ba1cb46bc87ab14110066000858706c257a410b818b045e1f5c37d814706460a9427e8d7b13b9005e0038001000a0bec00a8013052206c451d8003002e00041c589dd13d635046a68a0f240a046c29889fa802f000450f401580020bec50f800100260014001836113d6005451a855912ca283c191872d054a28246c294cb0daa388c75640158002370406c8a0e800b0004522800105f6287c00380012b860e840e081471476004c002801500020e2c51a89dd089a1bec00b401580020014ae18a3b0026083c19a8505146a241c5074005800e00041c595c3147615fc1d0824b0382055c0a3952b0322004c14881cf0a0a001403d80152ae21bec00b89dd019602fa00bc0010aba3894507811b0bde27ec1478a08802b001c000819710e221cc436878b24161e0c3af84d9090614a42a794cb01461b54014801513ba557471e8531022e283c0ec89fa802b01443d740138002002c5214011800e00440a2829880230004171801b0002287c0058a4306c20e1417181c503ce28d400889dd148a240c3018a0f13d6521c099890b14121e3c75640118002) (ReplayFast.packedGroup 3 0x157428283a70236071450b838502a21c2cbb88de10daa383a008c001000a0e9c51f8db51b9a029c08f8a0f0526499c0ff400f800200140058295147d0036002800100160e9c51f8011001e28ec0d88a4513d628d497a95692a52003414a887107561d144fd878b07823842007c0050002003c51f4011800a000451f819f1476003e522800f13d5002e0008011143e00140008a45147e160c343800b13d6570c1a283c91476290c4ee89cb13f61f7c430886d243e1ccc4808a08801700140008a3f148a1a1cac488770f3606bcb4c800a80230044001400d801a051c6ee40118002287c0028001147e00444f580211bb9))) (q (ReplayFast.packedGroup 2 0x2c51f81b1002612b400483a12a564b841bf8010802700140008a3f0016003c91a8011852a27ea007c001000a003c4fd878f001628fc52189dd002228d46bc878910da59e4522401180020014521800d001e27ec3c789dd0aba002c1d38505036228ec008865f0026283c18c8089142e5ae407440138002) (q (ReplayFast.packedGroup 1 0x67c0068043000628fc1c189dc801f001c000800f001a006c1d0952b000a000400583a7147e0a54044837f13f5002600280070002003c38c800d0322) (ReplayFast.packedGroup 0 0xe033c0008009146a0014000800b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37410 : (runProg 6 (evenMask 217) (s37410,get4 s37410 0) p37410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h39 h60 h64 h76 h80 h84 h88 h102 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R (R Z7188 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u84 Z967 84),(R Z4815 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,Z5594,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z139,(R Z3984 u8 8),(R (R Z7402 u16 16) u80 80),Z139⟩,⟨Z1194,(R Z5114 u127 127),Z1194,Z1194⟩,⟨(R (R Z2056 u8 8) u38 38),Z5732,(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R u102 Z2780 102),(R Z6532 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4318,(R (R Z7480 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1394,Z5240,Z1394,Z1394⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨Z3017,Z6726,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4578 u60 60) u124 124),Z7750,(R u12 Z585 12)⟩,⟨(R u93 Z1536 93),Z5443,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3433,(R Z6868 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R Z7247 u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1029 84),(R Z4857 u8 8),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4035 u8 8),(R (R Z7419 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5138,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2157,Z2157⟩,⟨Z2841,(R Z6566 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z472 12),Z4406,Z7554,(R u12 Z472 12)⟩,⟨Z1440,Z5261,Z1440,Z1440⟩,⟨(R (R Z2292 u76 76) u124 124),Z6022,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3180 u64 64),(R (R Z6782 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4680,(R Z7781 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),Z5501,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2473,Z6196,Z2473,Z2473⟩,⟨Z3489,(R (R Z6941 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,Z7284,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R (R Z4900 u8 8) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,(R Z5652 u127 127),Z1868,Z1868⟩,⟨(R (R Z2654 u20 20) u60 60),Z6408,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u102 Z286 102),Z4147,(R (R Z7448 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1330,Z5174,Z1330,Z1330⟩,⟨Z2183,(R Z5842 u127 127),Z2183,Z2183⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6608 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u76 76),Z4450,(R Z7617 u64 64),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z5296,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6066,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,(R Z6810 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4722 u60 60) u124 124),(R Z7805 u104 104),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z7061,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,Z7344,(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),Z5088,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5694,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2736,Z6442,Z2736,Z2736⟩⟩,⟨⟨Z329,(R Z4188 u127 127),(R (R (R Z7464 u16 16) u80 80) u104 104),Z329⟩,⟨Z1359,(R Z5192 u127 127),Z1359,Z1359⟩,⟨Z2217,(R (R Z5866 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2972 u60 60),Z6658,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4504 u60 60) u124 124),(R Z7731 u64 64),Z557⟩,⟨(R u29 Z1504 29),Z5419,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3335,Z6849,Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4767 u8 8) u127 127),(R Z7832 u64 64),(R Z907 u20 20)⟩,⟨Z1762,Z5573,Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z6282,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3632,(R Z7129 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R (R Z7193 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u84 Z971 84),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨Z2575,(R (R Z6326 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z174,(R Z3994 u8 8),(R (R Z7406 u16 16) u80 80),Z174⟩,⟨(R Z1198 u88 88),Z5121,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5737 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z6540 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),Z4330,(R (R Z7484 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1406,(R (R Z5244 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u12 Z2246 12),Z5992,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6756 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4586 u127 127),(R Z7765 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6164,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,Z6875,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R Z7256 u64 64),(R u65 Z34 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4863 u8 8),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1847,(R Z5637 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6360,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,(R (R (R Z4040 u8 8) u60 60) u124 124),(R (R Z7435 u16 16) u80 80),Z255⟩,⟨(R u93 Z1287 93),Z5144,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R (R Z5776 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u24 Z2850 24),Z6576,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z478,(R (R Z4412 u60 60) u124 124),(R Z7589 u104 104),Z478⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5265 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2298 45),Z6034,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R (R Z6786 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z720 u80 80),Z4686,(R Z7790 u64 64),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5506 u60 60) u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6204 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3496,(R Z6951 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,(R (R Z7296 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u24 Z1096 24),Z5058,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5659,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2666,Z6416,Z2666,Z2666⟩⟩,⟨⟨Z290,Z4163,(R (R (R Z7452 u16 16) u64 64) u80 80),Z290⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2187,(R (R Z5850 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u49 Z2907 49),(R Z6618 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4459 u60 60) u124 124),(R Z7689 u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1492 93),Z5301,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3314 u127 127),(R Z6831 u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4727 u60 60) u124 124) u127 127),(R Z7809 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R (R Z7072 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z7354 u104 104),(R u1 Z103 1)⟩,⟨Z1148,Z5098,Z1148,Z1148⟩,⟨(R u39 Z1982 39),(R (R Z5699 u60 60) u124 124),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2755 u38 38),Z6494,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z340,Z4216,(R (R Z7468 u16 16) u80 80),Z340⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2222,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2222,Z2222⟩,⟨Z2989,Z6666,Z2989,Z2989⟩⟩,⟨⟨(R Z561 u76 76),Z4527,Z7735,(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),Z5427,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z6853,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z922 84),(R Z4774 u8 8),(R Z7841 u64 64),(R u84 Z922 84)⟩,⟨Z1799,Z5577,Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3641,(R Z7144 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R (R Z7197 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z981,(R (R Z4837 u8 8) u127 127),Z981,Z981⟩,⟨Z1829,Z5604,Z1829,Z1829⟩,⟨(R u49 Z2579 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4006 u8 8),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u84 Z183 84)⟩,⟨(R u24 Z1205 24),(R Z5126 u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R Z5742 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,Z6548,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4360 u60 60) u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨(R u12 Z2257 12),(R Z6000 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6766,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4662 u60 60) u124 124),(R Z7772 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2440,(R (R Z6174 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3458,(R Z6883 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R Z7264 u64 64),(R u1 Z38 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4867 u8 8) u127 127),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1854,(R Z5642 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6376,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4046 u8 8) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z273 u8 8) u38 38)⟩,⟨Z1304,Z5151,Z1304,Z1304⟩,⟨Z2171,(R (R Z5783 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u24 Z2859 24),Z6586,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z495,(R Z4420 u127 127),(R Z7604 u64 64),Z495⟩,⟨(R u29 Z1473 29),Z5271,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z6790 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4700 u60 60) u124 124),(R Z7797 u104 104),(R Z745 u16 16)⟩,⟨(R Z1654 u88 88),Z5522,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2492 49),Z6218,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,(R Z7011 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3850,(R (R Z7300 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z1108 24),Z5063,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1957 102),Z5666,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2675 u124 124),Z6424,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z294,Z4174,(R (R Z7456 u16 16) u80 80),Z294⟩,⟨Z1348,(R Z5182 u127 127),Z1348,Z1348⟩,⟨Z2198,(R (R Z5857 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4467 u127 127),(R Z7705 u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),(R Z5306 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3318,(R Z6840 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4732 u127 127),(R (R Z7816 u64 64) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),Z5549,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2514 113),(R Z6264 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R (R Z7076 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R Z7372 u104 104),(R u65 Z117 65)⟩,⟨(R u24 Z1155 24),Z5103,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1993 39),(R (R Z5705 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u102 Z2770 102),(R Z6504 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z349 u103 103),Z4238,(R (R Z7472 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨Z2230,Z5958,Z2230,Z2230⟩,⟨(R Z2993 u124 124),Z6680,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4543 u60 60) u124 124),(R Z7741 u104 104),(R u12 Z568 12)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),Z6134,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,(R Z6858 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z927,(R Z4801 u8 8),Z927,Z927⟩,⟨(R Z1812 u103 103),(R (R Z5581 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3684,Z7154,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R (R Z4848 u8 8) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,Z5612,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z218,(R Z4023 u8 8),(R (R (R Z7415 u16 16) u80 80) u104 104),Z218⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),Z5133,(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2150,(R (R Z5747 u60 60) u124 124),Z2150,Z2150⟩,⟨(R (R Z2837 u103 103) u127 127),Z6558,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4378,Z7536,(R u12 Z460 12)⟩,⟨Z1414,(R (R Z5255 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2273,Z6012,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6774,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z688,Z4667,Z7776,Z688⟩,⟨(R u93 Z1580 93),(R Z5493 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6184,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3464,(R (R Z6936 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R (R Z7271 u64 64) u104 104),(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R (R Z4888 u8 8) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1864,Z5648,Z1864,Z1864⟩,⟨(R (R Z2650 u20 20) u60 60),Z6386,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u102 Z282 102),Z4132,(R (R Z7444 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1323,Z5155,Z1323,Z1323⟩,⟨Z2177,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2177,Z2177⟩,⟨Z2871,Z6596,Z2871,Z2871⟩⟩,⟨⟨Z505,Z4442,(R Z7610 u104 104),Z505⟩,⟨(R u93 Z1484 93),Z5275,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z6799,Z3237,Z3237⟩⟩,⟨⟨Z767,(R (R Z4711 u60 60) u124 124),(R Z7801 u104 104),Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5529 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2497 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,Z7024,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3857,(R (R Z7304 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1139,Z5069,Z1139,Z1139⟩,⟨(R u102 Z1969 102),(R Z5671 u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2719 113),Z6434,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4180 u60 60) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u39 Z318 39)⟩,⟨Z1355,Z5188,Z1355,Z1355⟩,⟨Z2211,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2211,Z2211⟩,⟨Z2953,Z6638,Z2953,Z2953⟩⟩,⟨⟨Z551,Z4486,Z7716,Z551⟩,⟨Z1500,(R (R Z5310 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6094,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3327,Z6844,Z3327,Z3327⟩⟩,⟨⟨Z883,(R Z4761 u8 8),Z7821,Z883⟩,⟨(R u102 Z1750 102),(R (R Z5569 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2518 113),Z6272,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,(R (R Z7080 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R Z7387 u64 64),(R u65 Z127 65)⟩,⟨Z1186,Z5110,Z1186,Z1186⟩,⟨(R u39 Z2035 39),Z5712,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2775,Z6518,Z2775,Z2775⟩⟩,⟨⟨Z380,Z4246,(R (R Z7476 u16 16) u80 80),Z380⟩,⟨Z1389,(R (R Z5232 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2236,(R (R Z5972 u16 16) u80 80),Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z6696,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4551 u127 127),(R Z7745 u104 104),(R u12 Z575 12)⟩,⟨(R u93 Z1532 93),Z5439,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6142,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3375,(R (R Z6862 u64 64) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z958 u20 20),(R Z4809 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5586 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3691,(R Z7169 u64 64),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R (R Z7189 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u84 Z968 84),(R Z4816 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R (R Z5595 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,(R Z3990 u8 8),(R (R (R Z7403 u16 16) u80 80) u104 104),Z141⟩,⟨(R Z1195 u88 88),Z5115,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨Z2782,Z6534,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4326,(R (R Z7481 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1395,Z5241,Z1395,Z1395⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4579 u60 60) u124 124),(R Z7753 u64 64),(R (R u12 Z588 12) u16 16)⟩,⟨Z1553,(R (R Z5451 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6156,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3434,Z6869,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7249 u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z1030 84),(R (R Z4858 u8 8) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,Z5633,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6350,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u8 8),(R (R Z7421 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1278,Z5141,Z1278,Z1278⟩,⟨Z2158,(R Z5752 u127 127),Z2158,Z2158⟩,⟨(R u24 Z2844 24),(R Z6570 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z474 12),Z4408,(R Z7556 u64 64),(R u12 Z474 12)⟩,⟨(R u84 Z1441 84),Z5262,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6024,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3181 u64 64),(R (R Z6783 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z696,(R (R Z4682 u60 60) u124 124),Z7782,Z696⟩,⟨(R u93 Z1593 93),(R Z5502 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),Z6198,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3491,(R (R Z6944 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7286 u64 64),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u104 104),Z5656,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨Z287,Z4148,(R (R Z7449 u16 16) u80 80),Z287⟩,⟨Z1333,(R (R Z5175 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2184,(R (R Z5844 u60 60) u124 124),Z2184,Z2184⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6612 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z510,Z4454,Z7618,Z510⟩,⟨(R u93 Z1489 93),(R Z5297 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6068,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6813,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4723 u60 60) u124 124),(R Z7806 u104 104),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),Z6244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7066,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R Z7345 u104 104),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),Z5092,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5695 u60 60) u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2743,Z6444,Z2743,Z2743⟩⟩,⟨⟨Z331,Z4202,(R (R (R Z7465 u16 16) u80 80) u104 104),Z331⟩,⟨Z1360,Z5209,Z1360,Z1360⟩,⟨Z2218,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2218,Z2218⟩,⟨Z2978,Z6660,Z2978,Z2978⟩⟩,⟨⟨Z558,Z4506,(R Z7732 u64 64),Z558⟩,⟨(R u29 Z1505 29),Z5421,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z6850,Z3337,Z3337⟩⟩,⟨⟨Z908,(R Z4769 u8 8),Z7833,Z908⟩,⟨Z1765,(R (R Z5574 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R Z7136 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z972 84),(R (R Z4825 u8 8) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1826,Z5601,Z1826,Z1826⟩,⟨(R u49 Z2576 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3996 u8 8),(R (R Z7407 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R Z1199 u88 88),Z5122,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z5738,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2797 39),Z6542,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4354,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R u12 Z2249 12),Z5994,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6757,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4588 u127 127),(R Z7769 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5462,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z6170,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R Z6877 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3771,(R Z7257 u104 104),Z35⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4864 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1848,Z5639,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6362,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4042 u8 8),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u93 Z1292 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,(R (R Z5780 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2852,Z6578,Z2852,Z2852⟩⟩,⟨⟨Z484,Z4414,(R Z7596 u64 64),Z484⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6036,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3205,(R (R Z6787 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R Z721 u80 80),(R Z4692 u127 127),(R Z7793 u64 64),(R Z721 u80 80)⟩,⟨Z1639,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u104 104),Z6206,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3498,Z6956,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R (R Z7297 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u24 Z1099 24),Z5060,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5660 u60 60) u124 124),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u84 Z2667 84),(R Z6418 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u102 Z291 102),Z4164,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u102 Z291 102)⟩,⟨Z1345,Z5179,Z1345,Z1345⟩,⟨Z2188,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R Z6620 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4462,(R Z7696 u64 64),(R u12 Z517 12)⟩,⟨(R u93 Z1493 93),(R Z5302 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6832,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4728 u60 60) u124 124) u127 127),(R (R Z7811 u64 64) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z5541 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,(R (R Z7073 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7363,(R u1 Z104 1)⟩,⟨(R u24 Z1149 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z1983 39),(R Z5701 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2757 u38 38),Z6496,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z343,Z4226,(R (R Z7469 u16 16) u80 80),Z343⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2223,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2223,Z2223⟩,⟨Z2990,Z6668,Z2990,Z2990⟩⟩,⟨⟨(R Z562 u76 76),Z4531,Z7738,(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6120,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,(R Z6855 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z7842 u64 64),(R u84 Z923 84)⟩,⟨Z1800,(R (R Z5578 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2528 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,(R Z7145 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7198 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z988,(R Z4838 u8 8),Z988,Z988⟩,⟨Z1830,(R (R Z5605 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4007 u8 8),(R (R Z7412 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R u24 Z1210 24),Z5127,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2128 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6552,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R Z7530 u64 64),(R u65 Z447 65)⟩,⟨Z1411,Z5252,Z1411,Z1411⟩,⟨(R u12 Z2260 12),Z6004,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3051 u127 127),Z6770,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4663 u60 60) u124 124),(R Z7773 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5472 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2446,(R (R Z6176 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3460,(R (R Z6902 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R Z7267 u104 104),(R u1 Z39 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4885 u8 8),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1858,(R (R Z5644 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2626,Z6378,Z2626,Z2626⟩⟩,⟨⟨Z275,(R (R Z4048 u8 8) u127 127),(R (R Z7440 u16 16) u80 80),Z275⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨Z2174,Z5784,Z2174,Z2174⟩,⟨(R Z2861 u64 64),Z6588,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z502,Z4422,(R Z7605 u104 104),Z502⟩,⟨(R u29 Z1475 29),Z5272,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z6791 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4702,(R Z7798 u104 104),(R Z746 u16 16)⟩,⟨(R Z1655 u80 80),Z5526,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2493 49),Z6220,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,(R Z7013 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3852,(R (R Z7301 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u24 Z1111 24),Z5066,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1960 102),Z5667,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2682 49),Z6426,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4176,(R (R Z7457 u16 16) u80 80),Z300⟩,⟨Z1349,(R (R Z5184 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2199,Z5858,Z2199,Z2199⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩,⟨⟨Z524,Z4469,(R Z7707 u104 104),Z524⟩,⟨(R u93 Z1497 93),(R (R Z5307 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,Z6841,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4754 u8 8),(R (R Z7817 u64 64) u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5550 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6266,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R (R Z7077 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R Z7374 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z5104,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1996 39),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u102 Z2772 102),Z6506,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4241 u60 60) u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z350 u103 103)⟩,⟨Z1383,(R Z5221 u127 127),Z1383,Z1383⟩,⟨Z2233,Z5960,Z2233,Z2233⟩,⟨(R Z2994 u124 124),Z6690,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4544 u60 60) u124 124),(R Z7742 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨Z3370,(R Z6859 u104 104),Z3370,Z3370⟩⟩,⟨⟨Z934,(R Z4802 u8 8),Z934,Z934⟩,⟨(R Z1813 u103 103),(R Z5583 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3688,Z7156,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7210,(R u65 Z26 65)⟩,⟨(R u84 Z1023 84),(R Z4852 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1834,(R (R Z5614 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u8 8),(R (R Z7416 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z5135 u60 60) u124 124),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2151,Z5748,Z2151,Z2151⟩,⟨(R (R Z2838 u103 103) u127 127),Z6560,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z465,Z4382,(R Z7538 u64 64),Z465⟩,⟨(R u12 Z1416 12),Z5256,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2279,Z6014,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6778 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z689,Z4668,Z7777,Z689⟩,⟨(R u93 Z1581 93),Z5495,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6190,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3465,(R (R Z6937 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,Z7275,(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u104 104),(R Z5649 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2651 u20 20),Z6388,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u102 Z283 102),Z4134,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u102 Z283 102)⟩,⟨Z1327,(R Z5156 u127 127),Z1327,Z1327⟩,⟨Z2178,(R Z5788 u127 127),Z2178,Z2178⟩,⟨Z2877,(R Z6602 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R Z506 u76 76),Z4443,(R (R Z7611 u64 64) u104 104),(R Z506 u76 76)⟩,⟨(R u93 Z1485 93),Z5292,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6058,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3304,Z6801,Z3304,Z3304⟩⟩,⟨⟨Z768,(R (R Z4712 u60 60) u124 124),(R (R Z7802 u64 64) u104 104),Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,(R Z7026 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R (R Z7305 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5070 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u102 Z1970 102),Z5687,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4182,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u39 Z320 39)⟩,⟨Z1356,(R Z5189 u127 127),Z1356,Z1356⟩,⟨Z2212,(R Z5862 u127 127),Z2212,Z2212⟩,⟨Z2965,Z6640,Z2965,Z2965⟩⟩,⟨⟨Z554,Z4487,(R Z7717 u64 64),Z554⟩,⟨(R u29 Z1501 29),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6096,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,Z6845,Z3328,Z3328⟩⟩,⟨⟨(R Z904 u20 20),(R Z4764 u8 8),(R Z7822 u64 64),(R Z904 u20 20)⟩,⟨(R u102 Z1751 102),Z5570,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2519 113),Z6276,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3963 u60 60) u124 124),(R (R Z7398 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1190,Z5111,Z1190,Z1190⟩,⟨(R u39 Z2036 39),Z5713,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u102 Z2776 102),Z6520,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4248,(R (R Z7477 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1390,(R Z5234 u127 127),Z1390,Z1390⟩,⟨Z2237,Z5974,Z2237,Z2237⟩,⟨Z2999,(R Z6700 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),Z4568,(R Z7746 u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1533 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3382,Z6863,Z3382,Z3382⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3694,(R (R Z7173 u16 16) u80 80),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R (R Z7191 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u84 Z969 84),(R Z4820 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1823,Z5596,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z3991 u8 8),(R (R Z7404 u16 16) u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1196 u88 88),Z5116,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6536,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4327,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5242,Z1396,Z1396⟩,⟨Z2242,Z5988,Z2242,Z2242⟩,⟨(R Z3023 u60 60),Z6743,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4580 u60 60) u124 124),Z7757,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6158,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3437,(R Z6873 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7250,(R u65 Z31 65)⟩,⟨(R u84 Z1031 84),(R Z4861 u8 8),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1842,(R (R Z5635 u60 60) u124 124),Z1842,Z1842⟩,⟨(R u113 Z2605 113),Z6352,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,(R (R (R Z4038 u8 8) u60 60) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),Z244⟩,⟨(R u93 Z1281 93),Z5142,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5769,Z2159,Z2159⟩,⟨Z2846,(R Z6572 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4410 u60 60) u124 124),(R Z7563 u64 64),(R u12 Z475 12)⟩,⟨(R u84 Z1444 84),Z5263,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6026 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3182 u64 64),(R (R Z6784 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4683 u60 60) u124 124),Z7785,(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z5503 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6200,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3493,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R (R Z7293 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1091,(R (R (R (R Z4902 u8 8) u60 60) u124 124) u127 127),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z5657,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2661 84),Z6412,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u102 Z288 102),Z4152,(R (R Z7450 u16 16) u80 80),(R u102 Z288 102)⟩,⟨Z1335,Z5176,Z1335,Z1335⟩,⟨Z2185,(R (R Z5847 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2893,(R Z6614 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4457 u60 60) u124 124),(R Z7622 u64 64),(R Z511 u76 76)⟩,⟨(R u93 Z1490 93),Z5299,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z6070 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4724 u60 60) u124 124),(R (R Z7807 u64 64) u104 104),Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5538,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6252,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R (R Z7068 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,Z7351,(R u1 Z101 1)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨(R u102 Z1975 102),Z5696,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2745,(R Z6446 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z332,Z4210,(R (R (R Z7466 u16 16) u80 80) u104 104),Z332⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨Z2219,(R Z5868 u127 127),Z2219,Z2219⟩,⟨Z2979,Z6662,Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),(R Z4510 u127 127),(R Z7733 u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),Z5425,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6114,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z6851,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z920 84),(R Z4770 u8 8),Z7834,(R u84 Z920 84)⟩,⟨(R u39 Z1770 39),Z5575,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z6288,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3635,Z7138,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R (R Z7195 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z979,(R Z4831 u8 8),Z979,Z979⟩,⟨Z1827,Z5602,Z1827,Z1827⟩,⟨(R u49 Z2577 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 Z179 84),(R Z3999 u8 8),(R (R Z7408 u16 16) u80 80),(R u84 Z179 84)⟩,⟨Z1200,(R (R Z5124 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2116 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u39 Z2807 39),Z6544,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4358 u60 60) u124 124),(R (R Z7486 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1408,(R Z5246 u127 127),Z1408,Z1408⟩,⟨(R u12 Z2251 12),Z5996,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6763 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4651,(R Z7770 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5466,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6172,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R Z6880 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7258,(R u1 Z36 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4865 u8 8) u60 60) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1852,(R (R Z5640 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6366,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4043 u8 8),(R (R Z7437 u16 16) u80 80),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1293 93),Z5146,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z5781,Z2165,Z2165⟩,⟨(R u24 Z2853 24),Z6580,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z491,Z4416,(R Z7597 u104 104),Z491⟩,⟨(R u29 Z1471 29),(R Z5267 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),Z6038,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3207,(R (R Z6788 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z722,(R (R Z4698 u60 60) u124 124),(R Z7795 u64 64),Z722⟩,⟨Z1645,(R (R Z5518 u60 60) u124 124),Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),Z6210,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3500,Z7004,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R (R Z7298 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1105,Z5061,Z1105,Z1105⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5661,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u84 Z2670 84),(R Z6420 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4167,(R (R Z7454 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1346,(R (R Z5180 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2189,(R Z5852 u127 127),Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R Z6622 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4463,Z7698,(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3316 u124 124),(R Z6838 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4730 u127 127),(R Z7813 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1733 u38 38),Z5547,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7369 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1153 24),Z5100,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u39 Z1984 39),(R (R Z5702 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u102 Z2763 102),Z6500,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z347,Z4227,(R (R Z7470 u16 16) u80 80),Z347⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨Z2991,(R Z6670 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z563 u76 76),Z4538,Z7739,(R Z563 u76 76)⟩,⟨(R u29 Z1510 29),Z5429,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6130,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3353,(R Z6856 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4783 u8 8) u127 127),(R Z7845 u64 64),(R u84 Z924 84)⟩,⟨Z1801,Z5579,Z1801,Z1801⟩,⟨(R u49 Z2529 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R Z7147 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R Z7199 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z4842 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4008 u8 8),(R (R Z7413 u16 16) u80 80),(R Z189 u76 76)⟩,⟨(R u24 Z1216 24),Z5128,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2133,Z5745,Z2133,Z2133⟩,⟨(R Z2835 u127 127),Z6554,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z455,(R Z4366 u127 127),Z7532,Z455⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2269,Z6006,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6771 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4664 u60 60) u124 124),(R Z7774 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u64 64),Z6180,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3462,(R (R Z6932 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7269 u104 104),(R u1 Z40 1)⟩,⟨Z1042,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1042,Z1042⟩,⟨Z1859,(R Z5646 u127 127),Z1859,Z1859⟩,⟨Z2628,Z6380,Z2628,Z2628⟩⟩,⟨⟨Z276,Z4122,(R (R Z7442 u16 16) u80 80),Z276⟩,⟨Z1321,Z5153,Z1321,Z1321⟩,⟨Z2175,(R Z5785 u127 127),Z2175,Z2175⟩,⟨Z2867,Z6592,Z2867,Z2867⟩⟩,⟨⟨Z503,Z4425,(R Z7607 u104 104),Z503⟩,⟨(R u29 Z1476 29),Z5273,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z6048,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4706 u127 127),(R Z7799 u104 104),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5527,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),Z6224,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R Z7021 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R (R Z7302 u16 16) u80 80),Z87⟩,⟨Z1114,Z5067,Z1114,Z1114⟩,⟨(R u102 Z1967 102),Z5668,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2708 113),Z6428,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,(R (R Z4178 u60 60) u124 124),(R (R Z7458 u16 16) u80 80),Z314⟩,⟨Z1353,(R Z5186 u127 127),Z1353,Z1353⟩,⟨Z2205,(R Z5859 u127 127),Z2205,Z2205⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4470,(R Z7708 u104 104),Z531⟩,⟨(R u93 Z1498 93),Z5308,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3320,Z6842,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4755 u8 8),Z7818,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),Z5566,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2516 113),Z6268,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R (R Z7078 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R (R Z7376 u64 64) u104 104),(R u65 Z125 65)⟩,⟨Z1160,Z5108,Z1160,Z1160⟩,⟨(R u39 Z2001 39),(R Z5707 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2773,Z6508,Z2773,Z2773⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4242 u60 60) u124 124),(R (R Z7474 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1384,Z5230,Z1384,Z1384⟩,⟨Z2234,Z5962,Z2234,Z2234⟩,⟨(R Z2995 u124 124),Z6692,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4547,(R Z7743 u104 104),(R u12 Z573 12)⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R Z6138 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,(R Z6860 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z936,(R Z4803 u8 8),Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z5584 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3689,(R Z7157 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R Z7219 u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z1024 84),(R Z4855 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,Z5615,Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4033 u8 8),(R (R Z7417 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5136,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2152,(R Z5749 u127 127),Z2152,Z2152⟩,⟨(R (R Z2839 u103 103) u127 127),Z6562,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4384,(R Z7551 u64 64),(R u12 Z470 12)⟩,⟨(R u12 Z1419 12),(R Z5257 u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2290 u76 76),Z6016,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4670 u127 127),Z7778,(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6192,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3467,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,Z7278,(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6392,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z284,Z4136,(R (R Z7446 u16 16) u80 80),Z284⟩,⟨Z1328,Z5172,Z1328,Z1328⟩,⟨Z2180,(R (R Z5840 u60 60) u124 124),Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6604 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z507 u76 76),Z4446,Z7614,(R Z507 u76 76)⟩,⟨(R u93 Z1486 93),Z5294,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6060,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,(R Z6805 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R Z771 u80 80),Z4714,(R Z7803 u104 104),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5532,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3559,(R (R Z7053 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),Z5071,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5690 u60 60) u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2731,Z6438,Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),Z4184,(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z321 u8 8)⟩,⟨Z1357,(R (R Z5190 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2213,(R (R Z5863 u60 60) u124 124),Z2213,Z2213⟩,⟨(R Z2969 u60 60),Z6648,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z555,(R (R Z4502 u60 60) u124 124),(R Z7722 u64 64),Z555⟩,⟨(R u29 Z1502 29),(R Z5312 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6106,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,(R Z6847 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z905 u20 20),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z7829 u64 64),(R Z905 u20 20)⟩,⟨(R u102 Z1755 102),(R Z5571 u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2521 113),Z6278,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,Z7100,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u8 8),(R (R Z7400 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1191,(R (R Z5112 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u39 Z2038 39),(R (R Z5714 u60 60) u124 124),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u102 Z2777 102),Z6524,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4250 u127 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z401 u80 80) u104 104)⟩,⟨Z1392,Z5236,Z1392,Z1392⟩,⟨Z2238,Z5976,Z2238,Z2238⟩,⟨Z3011,Z6704,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),Z4576,(R (R Z7747 u64 64) u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1534 93),Z5441,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6148,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3412,Z6864,Z3412,Z3412⟩⟩,⟨⟨(R Z960 u20 20),(R Z4811 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3706,(R Z7180 u104 104),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3716,(R (R Z7192 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u84 Z970 84),(R Z4822 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,(R Z5597 u127 127),Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z3992 u8 8),(R (R Z7405 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R Z1197 u88 88),Z5120,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2107,Z5736,Z2107,Z2107⟩,⟨(R u39 Z2795 39),(R Z6538 u104 104),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z406,Z4328,(R (R Z7483 u16 16) u80 80),Z406⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨Z2243,Z5990,Z2243,Z2243⟩,⟨Z3045,(R (R Z6749 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4584,(R Z7758 u64 64),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6162,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3439,Z6874,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,Z7254,(R u65 Z32 65)⟩,⟨(R u84 Z1035 84),(R Z4862 u8 8),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1846,Z5636,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7434 u16 16) u80 80),Z247⟩,⟨(R u93 Z1286 93),Z5143,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,(R (R Z5771 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u24 Z2847 24),Z6574,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z476,(R (R Z4411 u60 60) u124 124),(R Z7587 u64 64),Z476⟩,⟨(R u84 Z1450 84),Z5264,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4684 u60 60) u124 124),(R Z7786 u64 64),(R Z719 u80 80)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R Z2484 u80 80),(R Z6202 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,Z6950,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R (R Z7294 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z4903 u8 8) u127 127),Z1095,Z1095⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u84 Z2664 84),Z6414,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u102 Z289 102),Z4162,(R (R Z7451 u16 16) u80 80),(R u102 Z289 102)⟩,⟨Z1336,(R Z5177 u127 127),Z1336,Z1336⟩,⟨Z2186,(R Z5849 u127 127),Z2186,Z2186⟩,⟨(R u49 Z2895 49),(R Z6616 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,(R (R Z4458 u60 60) u124 124),(R Z7629 u64 64),Z512⟩,⟨(R u93 Z1491 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z6072 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6830,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z830,(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z7808 u104 104),Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5539 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z6254,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,(R (R Z7069 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R Z7352 u64 64),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z5097,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5697 u127 127),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z334,Z4211,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z334⟩,⟨Z1368,Z5212,Z1368,Z1368⟩,⟨Z2220,(R (R Z5869 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2982,Z6664,Z2982,Z2982⟩⟩,⟨⟨(R Z560 u76 76),(R Z4511 u127 127),Z7734,(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),Z5426,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6116,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3341,Z6852,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z921 84),(R Z4773 u8 8),(R Z7839 u64 64),(R u84 Z921 84)⟩,⟨Z1789,(R Z5576 u127 127),Z1789,Z1789⟩,⟨(R u49 Z2526 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,Z7143,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R (R Z7196 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z4835 u8 8) u60 60) u124 124),Z980,Z980⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,(R Z4003 u8 8),(R (R Z7409 u16 16) u80 80),Z180⟩,⟨(R u24 Z1203 24),Z5125,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2121 109),Z5741,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z6546,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4359 u60 60) u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u12 Z2255 12),(R Z5998 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3049 u124 124),(R (R Z6764 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4654,(R Z7771 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5469,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R (R Z6173 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3456,(R Z6882 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7262,(R u1 Z37 1)⟩,⟨(R u84 Z1039 84),(R Z4866 u8 8),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1853,Z5641,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6368,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4044 u8 8),(R (R Z7438 u16 16) u80 80),(R Z272 u38 38)⟩,⟨(R u93 Z1299 93),(R Z5147 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R Z5782 u127 127),Z2166,Z2166⟩,⟨(R u24 Z2856 24),Z6584,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z492,(R Z4418 u127 127),Z7598,Z492⟩,⟨(R u29 Z1472 29),Z5270,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3208,(R (R Z6789 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z724,(R (R Z4699 u60 60) u124 124),(R Z7796 u64 64),Z724⟩,⟨(R (R Z1653 u80 80) u88 88),Z5521,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),Z6212,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,Z7006,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3849,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R u24 Z1107 24),Z5062,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1956 102),(R Z5662 u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u84 Z2673 84),Z6422,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u102 Z293 102),Z4170,(R (R Z7455 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1347,Z5181,Z1347,Z1347⟩,⟨Z2197,(R (R Z5854 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R Z6624 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4466 u127 127),(R Z7704 u64 64),(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z5305,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),Z6080,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z6839,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4731 u127 127),(R (R Z7814 u64 64) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u38 38),(R (R Z5548 u60 60) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2513 113),(R Z6262 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R (R Z7075 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z7370 u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1154 24),(R Z5101 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1987 39),(R Z5704 u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u102 Z2768 102),(R Z6502 u104 104),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R Z348 u103 103),Z4231,(R (R Z7471 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1380,(R (R Z5219 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2225,Z5956,Z2225,Z2225⟩,⟨Z2992,Z6676,Z2992,Z2992⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4542 u60 60) u124 124),(R Z7740 u64 64),(R u12 Z567 12)⟩,⟨(R u93 Z1527 93),Z5431,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6132,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3357,(R Z6857 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z926,(R Z4799 u8 8),Z926,Z926⟩,⟨Z1811,(R Z5580 u127 127),Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3652,(R (R Z7151 u64 64) u104 104),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R (R Z7200 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1832,(R Z5607 u127 127),Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4011 u8 8),(R (R Z7414 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5132,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2136,(R Z5746 u127 127),Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z6556,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z459,Z4370,Z7534,Z459⟩,⟨Z1413,Z5254,Z1413,Z1413⟩,⟨Z2270,Z6008,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6772,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z671,Z4666,(R (R Z7775 u64 64) u104 104),Z671⟩,⟨(R u29 Z1569 29),Z5492,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6182,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3463,(R (R Z6935 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7270 u104 104),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R Z4887 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5647 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2649 u60 60),Z6384,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z277 102),Z4124,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u102 Z277 102)⟩,⟨Z1322,(R (R Z5154 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2176,(R (R Z5786 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2868,Z6594,Z2868,Z2868⟩⟩,⟨⟨Z504,Z4426,(R Z7608 u104 104),Z504⟩,⟨(R u29 Z1483 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),Z6797,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4710 u60 60) u124 124),(R Z7800 u104 104),(R Z748 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5528,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6228,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3545,Z7022,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3855,(R (R Z7303 u16 16) u80 80),Z88⟩,⟨Z1131,Z5068,Z1131,Z1131⟩,⟨(R u102 Z1968 102),(R (R Z5669 u60 60) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2714 113),Z6432,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4179 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1354,(R (R Z5187 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2209,(R (R Z5860 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2952,Z6636,Z2952,Z2952⟩⟩,⟨⟨Z550,Z4476,(R (R Z7711 u64 64) u104 104),Z550⟩,⟨(R u93 Z1499 93),(R Z5309 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6092,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,Z6843,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4758 u8 8),Z7819,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1749 102),Z5568,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R (R Z7079 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7383,(R u65 Z126 65)⟩,⟨Z1167,Z5109,Z1167,Z1167⟩,⟨(R u39 Z2003 39),Z5710,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u102 Z2774 102),Z6512,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4243 u60 60) u124 124),(R (R Z7475 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1385,Z5231,Z1385,Z1385⟩,⟨Z2235,(R (R Z5970 u16 16) u80 80),Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z6694,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4550 u127 127),(R Z7744 u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6140 u104 104),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3373,(R Z6861 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z957 u20 20),(R Z4806 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1815,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2550 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3690,(R Z7162 u64 64),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,Z7243,(R u65 Z28 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1836,(R Z5616 u127 127),Z1836,Z1836⟩,⟨(R u113 Z2602 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4034 u8 8),(R (R Z7418 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1254,(R Z5137 u127 127),Z1254,Z1254⟩,⟨Z2156,(R (R Z5750 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z471 12),Z4402,Z7552,(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),Z5258,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6018,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3158,(R (R Z6780 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u16 16),Z4678,Z7780,(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2467,Z6194,Z2467,Z2467⟩,⟨Z3488,(R (R Z6940 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R Z7282 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),(R (R (R Z5651 u60 60) u124 124) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6394,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z285,Z4138,(R (R Z7447 u16 16) u80 80),Z285⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨Z2182,Z5841,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6606 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z508 u76 76),Z4449,Z7615,(R Z508 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6062,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,Z6809,Z3306,Z3306⟩⟩,⟨⟨(R Z772 u80 80),Z4716,(R Z7804 u104 104),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6238,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3563,Z7059,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7323,(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),(R Z5072 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5691,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨Z328,(R Z4186 u127 127),(R (R (R Z7463 u16 16) u80 80) u104 104),Z328⟩,⟨Z1358,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1358,Z1358⟩,⟨Z2214,(R Z5865 u127 127),Z2214,Z2214⟩,⟨(R Z2970 u60 60),Z6656,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z556,(R (R Z4503 u60 60) u124 124),(R Z7729 u64 64),Z556⟩,⟨(R u29 Z1503 29),Z5418,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6108,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,(R Z6848 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),(R Z4766 u8 8),(R Z7831 u64 64),(R Z906 u20 20)⟩,⟨(R u102 Z1756 102),Z5572,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2522,Z6280,Z2522,Z2522⟩,⟨Z3620,(R Z7106 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3983 u8 8),(R (R Z7401 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1193,Z5113,Z1193,Z1193⟩,⟨Z2047,(R Z5716 u127 127),Z2047,Z2047⟩,⟨(R u102 Z2779 102),Z6528,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4314,(R (R Z7479 u16 16) u80 80),(R (R Z402 u88 88) u104 104)⟩,⟨Z1393,Z5237,Z1393,Z1393⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨Z3016,(R Z6712 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4577 u60 60) u124 124),Z7748,(R u12 Z581 12)⟩,⟨(R u93 Z1535 93),(R Z5442 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3432,Z6865,Z3432,Z3432⟩⟩,⟨⟨Z962,(R Z4814 u8 8),Z962,Z962⟩,⟨Z1820,Z5593,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,(R Z7187 u64 64),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37410 ok37410)
