import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 7305577264003856629774) (lf 57349)) (node (lf 846763051944411276) (lf 774704907478728732) (lf 8781713129760258621496) (lf 846763051944411276)) (node (lf 1441187619047702584) (lf 864785693971841068) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 16845668388) (lf 7852597349) (lf 7852597349))) (node (node (lf 7305658333200028598407) (lf 94567664214060) (lf 8707754996888236507156) (lf 7305658333200028598407)) (node (lf 127555698213028) (lf 14228258900) (lf 9003056057440805912656) (lf 127555698213028)) (node (lf 15906513037) (lf 98963563331636) (lf 15906513037) (lf 15906513037)) (node (lf 62129856929871) (lf 882806692436803640) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 711647915559436422) (lf 107212987547678) (lf 129753513033766) (lf 711647915559436422)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1008922872280514644) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 138005219836022) (lf 7986815033) (lf 7986815033))) (node (node (lf 30238650327047) (lf 954863182198366262) (lf 7305793448880598712356) (lf 30238650327047)) (node (lf 12416639129) (lf 7895990176750040891422) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 698140415144149006) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 7231952413996934955016) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3391835) (lf 6789140487533087719438) (lf 1335435)) (node (lf 303139) (lf 1134993977180651550) (lf 8781587035567761784900) (lf 303139)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1769499) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 138549405024380) (lf 107762206408726) (lf 2885787659)) (node (lf 59926403964941) (lf 6420241640352802766872) (lf 140753059381352) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 963870381587415094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211025) (lf 1130512371275055172) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 14497120324) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 95667980976156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 1130538762373087342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615985488007) (lf 1135012667535679552) (lf 1153051257985663012) (lf 100615985488007)) (node (lf 1548443) (lf 8265006123018195828766) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1130531059349127182) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 8707754990291166740488) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 1044953870336065550) (lf 9463472261)) (node (lf 15369347237) (lf 954858788178526254) (lf 1153055658179723332) (lf 15369347237)) (node (lf 126458200121538) (lf 8265006131814288850990) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 747687708499165220) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 1008895936929988632) (lf 7674674279463350894614) (lf 95117487743115)) (node (lf 3154468903) (lf 7084369463003828371480) (lf 1153055660998295662) (lf 3154468903)) (node (lf 16309215443) (lf 12885540928) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 1130517868967493702) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 810743601377476654) (lf 127557308317776) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905638552) (lf 1044920334828765192) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195139) (lf 7674512142180183867400) (lf 3195139) (lf 3195139))) (node (node (lf 1261038683667218452) (lf 1597518) (lf 972891879862042662) (lf 1261038683667218452)) (node (lf 4362575901) (lf 9298167906335885885470) (lf 4362575901) (lf 4362575901)) (node (lf 123709890961617) (lf 1130512368053829652) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424565) (lf 1108004264716713992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 134150351650836) (lf 1543626759)) (node (lf 100617059360903) (lf 954868683783176256) (lf 9076843028238220197958) (lf 100617059360903)) (node (lf 12101532530700077023240) (lf 123156980039726) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726059) (lf 891803996086911014) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 954848888547205148) (lf 91270471270436) (lf 1171471)) (node (lf 7583834159) (lf 117657945423896) (lf 7583834159) (lf 7583834159)) (node (lf 121510599237829) (lf 1135023662652096584) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298262528114529304756) (lf 1130533262801600592) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283269) (lf 107214463893556) (lf 17181769832) (lf 117110136283269)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 747682759690207244) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 130851011411976) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667668) (lf 1135030259721961539) (lf 1153029269094957112) (lf 972878684850667668)) (node (lf 16980091053) (lf 810742495758942252) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130504671606538262) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 114358605185036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 90169483231246) (lf 548883)) (node (lf 8117414155484147122316) (lf 954848892573876252) (lf 1153056756886061112) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 94565516771372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 12349300792) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143286557491204) (lf 100066498052150) (lf 9002947938064399990804) (lf 9740205143286557491204)) (node (lf 127555698196616) (lf 1179760) (lf 9003074071839315427408) (lf 127555698196616)) (node (lf 1062970472298791108) (lf 117659824472116) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 110620845065368920025317422) (lf 936849887965347896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206178758790) (lf 89620801781790) (lf 107764488110136) (lf 783713206178758790)) (node (lf 64325255864341) (lf 774704902646890524) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419007622332438) (lf 14227996756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206716105818168) (lf 1071984265065775208) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 87421443301523) (lf 1135007169977540662) (lf 1153029267752779812) (lf 87421443301523)) (node (lf 12953526425) (lf 95668115193886) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 738675560569667598) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 7305793433487435923464) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7674593210272011567118) (lf 7158066364012550996100)) (node (lf 1351843) (lf 864785696119324716) (lf 1044953873959944260) (lf 1351843)) (node (lf 11953940559313576148996) (lf 7822230230848925761582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 15570526312) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 1179715) (lf 127553416003606) (lf 11476787339)) (node (lf 7315234829) (lf 94568200896536) (lf 140753462034542) (lf 7315234829)) (node (lf 62127843434569) (lf 116560447045686) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 138003206406212) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 107213927071788) (lf 134153572876356) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 810733700068573212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130493675550572552) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 140754334679156) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6715326495144419672198) (lf 10939383880) (lf 1153022670817132582) (lf 6715326495144419672198)) (node (lf 1564827) (lf 86866653675550) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1098963530759962638) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 1153030365385375752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 9003083042754686468110) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1135002773273673774) (lf 8781587036667273412678) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 95665028399150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988683) (lf 10200834072) (lf 9002893895968383074326) (lf 11610988683)) (node (lf 61026049777679) (lf 7822284261949826400280) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 963875880890449984) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1130531063107223622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626131) (lf 95668451000366) (lf 135253889826896) (lf 99516339626131)) (node (lf 135802102669479) (lf 85767142047772) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1130534357481406472) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293443) (lf 6124994647185017716744) (lf 3293443) (lf 3293443))) (node (node (lf 84122774184073) (lf 14227767331) (lf 1044953871946678310) (lf 84122774184073)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 9445746397716005191888) (lf 1044920335634071572) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424567) (lf 1153049057083326472) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 7305649324896429572116) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 12886081600) (lf 1153051260267364422) (lf 8486322024707295297670)) (node (lf 1663115) (lf 7084369478396991160372) (lf 1663115) (lf 1663115)) (node (lf 62129722712109) (lf 118758397141030) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 43433863667727) (lf 1134996726765027356) (lf 114360215797796) (lf 43433863667727)) (node (lf 167133283991596) (lf 1134990677303492632) (lf 167133283991596) (lf 167133283991596)) (node (lf 119311307415701) (lf 138546787516488) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 1130537660848177232) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 17181802604) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 10469900316) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1130512367516958732) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 7305649318299359805448) (lf 3195149) (lf 3195149))) (node (node (lf 237595) (lf 1335408) (lf 9076689898154307928120) (lf 237595)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 17181016076) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 108861181181966) (lf 1204357)) (node (lf 10551960982613777399830) (lf 774706006990356510) (lf 8707755023276515573828) (lf 10551960982613777399830)) (node (lf 140750441906360) (lf 94565516820524) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 13154607172) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 13087408200) (lf 8707908119275567382548) (lf 9731907719)) (node (lf 11611234443) (lf 702645109988229144) (lf 1153052360450097232) (lf 11611234443)) (node (lf 1062970471896088716) (lf 138550545711156) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040935598) (lf 1130533261190987832) (lf 16040935598) (lf 16040935598))) (node (node (lf 114908697043081) (lf 13087522846) (lf 127555697705016) (lf 114908697043081)) (node (lf 134702591025331) (lf 774704905331245084) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007731) (lf 1108013062084804712) (lf 1007731) (lf 1007731))) (node (node (lf 100615985504407) (lf 107215269199936) (lf 8781541981979301953572) (lf 100615985504407)) (node (lf 516147) (lf 819741998432305182) (lf 516147) (lf 516147)) (node (lf 2072797) (lf 828747553117241358) (lf 2072797) (lf 2072797)) (node (lf 3359007) (lf 8707745983091911983112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7674728318260832927758) (lf 2483101701)) (node (lf 1351717) (lf 1008900884195442732) (lf 1108004268743245892) (lf 1351717)) (node (lf 14295801989) (lf 7084369475098456277038) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 16846274670) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 878296495538143256) (lf 17181098006) (lf 1155085)) (node (lf 130303739076749) (lf 783709905562746904) (lf 8781713156148537688168) (lf 130303739076749)) (node (lf 12396716473473078771784) (lf 1135007169977909302) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577896691) (lf 1071964473856475204) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 107213927350316) (lf 14497136710) (lf 15944596496403)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 882790748243132424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249042656) (lf 6051171642093026263048) (lf 17249042656) (lf 17249042656))) (node (node (lf 7896026205551489900678) (lf 138551552344136) (lf 8781532975879558823974) (lf 7896026205551489900678)) (node (lf 2056371) (lf 963857187447881758) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 9932333076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 8781587002582412951560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 90169885884436) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1135006071808557108) (lf 1044953874094161990) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 1135002771931119662) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 774708756574732316) (lf 8707800033984021921814) (lf 95118293082253)) (node (lf 855780147877691534) (lf 83568118792216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308434414017740820) (lf 123158187999296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461525) (lf 1130537660177088582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339658901) (lf 95668451278894) (lf 15973679214) (lf 99516339658901)) (node (lf 135802505322663) (lf 10469572636) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 90169080578056) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507017) (lf 117658683834454) (lf 140751985229862) (lf 119307280507017)) (node (lf 12953559221) (lf 783720897994670124) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564909264) (lf 1130537656821645332) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440955) (lf 9003083039456151584776) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 7674593213570546450452) (lf 11208302727)) (node (lf 12416508041) (lf 116557896908878) (lf 1153056757825585222) (lf 12416508041)) (node (lf 15906463941) (lf 100067638165556) (lf 15906463941) (lf 15906463941)) (node (lf 16980484331) (lf 1130533259983028262) (lf 16980484331) (lf 16980484331))) (node (node (lf 87420906365067) (lf 10469531676) (lf 134151425392676) (lf 87420906365067)) (node (lf 3691421747) (lf 6420178592157042720796) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 14362001486) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259798) (lf 140754334384208) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 17044108140563) (lf 1135006073083625524) (lf 17181868148) (lf 17044108140563)) (node (lf 4362543157) (lf 774706002561171486) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1044920335097200652) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 9002749773083725561864) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 702645114417414168) (lf 8781587028970692018232) (lf 1269907)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 8707691942095406694412) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 129751902421006) (lf 1204359)) (node (lf 999886538786652302) (lf 86871082860574) (lf 1153030369411907652) (lf 999886538786652302)) (node (lf 614467) (lf 9298113870836938735660) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 13288562758) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 116557896908867) (lf 1153055654958497812) (lf 10268778629)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 1062977069904658536) (lf 8633859947400709554314)) (node (lf 61028331806735) (lf 100060793208886) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 1107986673805738040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358941237388) (lf 810742494416699427) (lf 135252279214136) (lf 114358941237388)) (node (lf 134702591025317) (lf 7084333436405832597532) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 16912449648) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1130537662727225452) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 963875879145463872) (lf 140751985213476) (lf 118209782161559)) (node (lf 94905178124558540946620442) (lf 9297978755151535980574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 936833944174329870) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 1153029265873731592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 972891878251429902) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 819750799357165614) (lf 9076843027138708570180) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 100067235512366) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 16509788278) (lf 6912794663) (lf 6912794663))) (node (node (lf 1206980094170578948) (lf 819744752580083736) (lf 8560027923010472411158) (lf 1206980094170578948)) (node (lf 1062952877763674252) (lf 7084360455804573614104) (lf 1153056760107286632) (lf 1062952877763674252)) (node (lf 5839167571) (lf 12885491776) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1107993270875504708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 11543085091) (lf 134153707094086) (lf 46731190542357)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441764505) (lf 936833943771676680) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248813248) (lf 9002650693891923230728) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759301653) (lf 123151745400899) (lf 8560181054193896308774) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 9298113863140357341214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 1130494775867523092) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244337) (lf 1044953869933412360) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 14496727060) (lf 1006706695)) (node (lf 11745419399) (lf 1008906381753581622) (lf 1108004268877463622) (lf 11745419399)) (node (lf 44535120437257) (lf 116559910174766) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1107975678689460260) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 85766739353628) (lf 140751985098774) (lf 10537246853)) (node (lf 1071961176664227982) (lf 83570400542744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771155) (lf 117653516173384) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980628) (lf 118761215713360) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136316053) (lf 11677491246) (lf 129757942218856) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 698139315498287116) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 114358336749576) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 14362894422) (lf 9003083055948826001446) (lf 119309428007061)) (node (lf 12685058221) (lf 783720900679024684) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 16845553686) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 972855594232954892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 85771571191836) (lf 7674728321559367811092) (lf 13355835527)) (node (lf 15637880997) (lf 1179726) (lf 1108004269548552272) (lf 15637880997)) (node (lf 15906513093) (lf 954862082686779444) (lf 15906513093) (lf 15906513093)) (node (lf 139104127590573) (lf 1130537658029604902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 810737553727979550) (lf 108862791794726) (lf 96217938927759)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 917582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 135805122822326) (lf 130856380489838) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 47832447000599) (lf 13087703092) (lf 7305739405685070168100) (lf 47832447000599)) (node (lf 12416639157) (lf 94568603549726) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 1098963530625744908) (lf 8389402717) (lf 8389402717)) (node (lf 3211543) (lf 972868788104249352) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 864774701003046936) (lf 1062968271664152632) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 100067101294636) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130537656955863062) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 8707908114877520871436) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 1153002877996924942) (lf 90119)) (node (lf 990878240020267148) (lf 783712106733486108) (lf 1153051259327840312) (lf 990878240020267148)) (node (lf 141300197744825) (lf 9298023798844391161900) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 11141341222) (lf 7047258181) (lf 7047258181))) (node (node (lf 1122313) (lf 95668451541038) (lf 9002902902068126203924) (lf 1122313)) (node (lf 127554490237064) (lf 14362476630) (lf 9076843033735778336848) (lf 127554490237064)) (node (lf 15906611397) (lf 12080234548) (lf 15906611397) (lf 15906611397)) (node (lf 62129856897103) (lf 1130511270958104632) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 783705509597364358) (lf 954852741804097566) (lf 130853024677926) (lf 783705509597364358)) (node (lf 64324987412501) (lf 6641602571436743295004) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672326) (lf 9298167936022699835476) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852597305) (lf 17181638811) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371463) (lf 963870381587324982) (lf 972885282657959972) (lf 47830836371463)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1130485979371716622) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 7674674271766769500168) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7305649321597894688782) (lf 1597579)) (node (lf 319523) (lf 10604380190) (lf 9002947964452679057476) (lf 319523)) (node (lf 1728707) (lf 1135001672419770412) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1769627) (lf 15369543845) (lf 15369543845))) (node (node (lf 80396297311661228071944203) (lf 138548129792067) (lf 108861718052886) (lf 80396297311661228071944203)) (node (lf 4094009381) (lf 7084324427007554584600) (lf 1071986468182671468) (lf 4094009381)) (node (lf 100949364644899552838074382) (lf 100063074959414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695761) (lf 936856485035114564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 94568939323436) (lf 127556503011396) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 6715425576528734748700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 10402988040) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719085) (lf 140754334629998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532423) (lf 12885426211) (lf 1153052357497307172) (lf 118208171532423)) (node (lf 2056381) (lf 864777997390446622) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 1130533258372415502) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 8781541966586139164680) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 1071975468100337678) (lf 10000343173)) (node (lf 12148056197) (lf 963865987433283630) (lf 972891882009526342) (lf 12148056197)) (node (lf 117661100425350) (lf 864786793483468846) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940491) (lf 1008913529116033048) (lf 9076626829067826954262) (lf 9731940491)) (node (lf 3154436111) (lf 819738700300075032) (lf 1153056760509939822) (lf 3154436111)) (node (lf 14430134419) (lf 954868681635692608) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 118760544624710) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321931657363) (lf 819750800632234030) (lf 129756331606096) (lf 86321931657363)) (node (lf 105015777091735) (lf 864776897878818844) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905638552) (lf 1130531058946473992) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3219847) (lf 8707529810309797806088) (lf 3219847) (lf 3219847))) (node (node (lf 10330428896601853558792) (lf 1008922871206674499) (lf 8707800042780114944038) (lf 10330428896601853558792)) (node (lf 8389140541) (lf 123155906297886) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 936833944576983060) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506485) (lf 140751984984072) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 135249863294996) (lf 2617368583)) (node (lf 127005875364007) (lf 1008911879311720512) (lf 1153049061244076102) (lf 127005875364007)) (node (lf 1663051) (lf 1135002771931398190) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130512369261789222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750411) (lf 954870333855924252) (lf 101166076067876) (lf 25840603750411)) (node (lf 7583834157) (lf 1008889886931681304) (lf 7583834157) (lf 7583834157)) (node (lf 134705007239381) (lf 14227767368) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041811574325428) (lf 1071971070926241872) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6641530511650192507012) (lf 954862087988478004) (lf 130857722298476) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 1008892085954936860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 135249057988616) (lf 3326217) (lf 3326217))) (node (node (lf 7969822186296669536392) (lf 15033172035) (lf 7674737348549831868472) (lf 7969822186296669536392)) (node (lf 16980091037) (lf 810742496161595436) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 882790749182656534) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 127552744914956) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 91268994875406) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 85771571560476) (lf 7674737355146901635140) (lf 1302559)) (node (lf 1153027620231151800) (lf 1135001672419442732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 12349038648) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989885655097350) (lf 105564056191040) (lf 9076734914359372414996) (lf 1188989885655097350)) (node (lf 3154485291) (lf 16912613500) (lf 1153051260938453072) (lf 3154485291)) (node (lf 990906280788394124) (lf 9298167918430513791028) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040935654) (lf 1130517868027969592) (lf 16040935654) (lf 16040935654))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 108863999754296) (lf 79724190736521)) (node (lf 64324987297813) (lf 774704903049543708) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 138552693194836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 206716105719864) (lf 1130534363923857512) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615582834835) (lf 12215148598) (lf 972886382169604132) (lf 100615582834835)) (node (lf 864792845495992472) (lf 8264952079822667284510) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810645) (lf 1130493675953225742) (lf 1810645) (lf 1810645)) (node (lf 3440925) (lf 7674728314962298044424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3440993) (lf 972868788506902542) (lf 1089541)) (node (lf 1368227) (lf 94567664255020) (lf 1062968272469459012) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8264952088618760306734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 16846225512) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 1597584) (lf 129752439291926) (lf 13624270987)) (node (lf 59926403915789) (lf 6715398552731947221016) (lf 1108019663248212084) (lf 59926403915789)) (node (lf 62128917192783) (lf 117659958689846) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 1044942876092203076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 135253084520516) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 7822230220953321111580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 747682759421771784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 140754334695542) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7895918115861830975622) (lf 13086867528) (lf 7674728331454972461094) (lf 7895918115861830975622)) (node (lf 2056383) (lf 963857187447832606) (lf 2056383) (lf 2056383)) (node (lf 123160269340830) (lf 1107970730014720014) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227943) (lf 972891877848776712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 9076870019049658892302) (lf 11074117765)) (node (lf 1368103) (lf 11678122030) (lf 9002947965552190685254) (lf 1368103)) (node (lf 44535120453701) (lf 11677532206) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 138003206144036) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 10939990040) (lf 972886381230080022) (lf 86321394720901)) (node (lf 96218744414351) (lf 864774698855563288) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879364) (lf 9298122889031309770816) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 1130533262130511942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670547) (lf 107214061289518) (lf 17181573200) (lf 117108525670547)) (node (lf 135802102669463) (lf 954848888547246108) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 7305586267904576503816) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462613) (lf 14228414548) (lf 1071975469710950438) (lf 101715094462613)) (node (lf 4094009373) (lf 6641611587432091074604) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764496) (lf 1130531059751780372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522871) (lf 8781713103371979554824) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 8707601874500905631764) (lf 4765048839)) (node (lf 12416508069) (lf 9664315464) (lf 9076870049835984470086) (lf 12416508069)) (node (lf 14027415749) (lf 7896026217641687826484) (lf 14027415749) (lf 14027415749)) (node (lf 68727060930605) (lf 138003206160422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448981879698046982) (lf 1134992876326379548) (lf 14496858148) (lf 9961448981879698046982)) (node (lf 167133284139054) (lf 10201464856) (lf 167133284139054) (lf 167133284139054)) (node (lf 134704738771093) (lf 917576) (lf 134704738771093) (lf 134704738771093)) (node (lf 13798700558169410289718) (lf 1107999867945271376) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957683957892) (lf 98966986162228) (lf 135255903092846) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 936833944040112140) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 972867688592605192) (lf 3244301) (lf 3244301))) (node (node (lf 253979) (lf 917571) (lf 1153030368606601272) (lf 253979)) (node (lf 4362592287) (lf 810742498443296812) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 936833944711200790) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 6789140486433576091660) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 114358739402766) (lf 1335429)) (node (lf 10551960982613777399822) (lf 783713206245113886) (lf 8781541999571487998020) (lf 10551960982613777399822)) (node (lf 1597507) (lf 11543363628) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 13154345028) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 9664315459) (lf 9003056024455457079316) (lf 10268778631)) (node (lf 15772000427) (lf 702645112269930520) (lf 9076897076931306881104) (lf 15772000427)) (node (lf 1062970472298741900) (lf 864791191529979958) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040902830) (lf 1071957876786708536) (lf 16040902830) (lf 16040902830))) (node (node (lf 79724123619464) (lf 783720896249823267) (lf 129754720993336) (lf 79724123619464)) (node (lf 134702322573461) (lf 9297933718055750565916) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881991) (lf 1135030259722092640) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 1130538761970434152) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 105558351282211) (lf 9002902910864219226148) (lf 118208171548823)) (node (lf 516123) (lf 819741998834958366) (lf 516123) (lf 516123)) (node (lf 1810589) (lf 882790748645785614) (lf 1810589) (lf 1810589)) (node (lf 3408159) (lf 8781532959386884407304) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 972885281181564942) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 94567664582700) (lf 140751985475652) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 819750794525327406) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 16846323828) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 783715955561054232) (lf 6789140491931134230550) (lf 24740957888523)) (node (lf 846771849111306380) (lf 9297942723055982067736) (lf 1153051262549065832) (lf 846771849111306380)) (node (lf 1513271053890756680) (lf 12214730806) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443662547) (lf 1130534361507938372) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 1135001672419213347) (lf 127556637229126) (lf 29139004465171)) (node (lf 65424767508519) (lf 7084369465202851627036) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1130511267736879112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042624) (lf 6124958618387998687240) (lf 17249042624) (lf 17249042624))) (node (node (lf 7896026205551422750854) (lf 589891) (lf 1153029267886997542) (lf 7896026205551422750854)) (node (lf 1400987) (lf 86868935426078) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 10403086356) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162411) (lf 9002947931467330224136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 107762072190996) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 12080775220) (lf 1062968272603676742) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 11677581358) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1130533259848810532) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537279629) (lf 783715955829489692) (lf 9002947939163911618582) (lf 10537279629)) (node (lf 1071961176664260774) (lf 954846689523990552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 1135012667536048192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 1107994370387132486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525703317) (lf 95665028358190) (lf 16376332404) (lf 117108525703317)) (node (lf 135801968320663) (lf 85769423798300) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 140747891343368) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 91268592222216) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007063) (lf 117660831318102) (lf 8707908129171172032550) (lf 119309428007063)) (node (lf 12953559213) (lf 783720898397323308) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214430691536) (lf 1130538756333289492) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3473723) (lf 1153052355618258952) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 1153012774004375572) (lf 13355786375)) (node (lf 15637880999) (lf 123154966773838) (lf 1044953874765250640) (lf 15637880999)) (node (lf 13624713357) (lf 7822284277342989189172) (lf 13624713357) (lf 13624713357)) (node (lf 139104127639725) (lf 1071947981182058534) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96216999387275) (lf 13087506460) (lf 135250937036836) (lf 96216999387275)) (node (lf 12282405043) (lf 7084261378811794538524) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406084) (lf 1135030259721961550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259766) (lf 127557845606504) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 17044108140551) (lf 12080021539) (lf 17181884534) (lf 17044108140551)) (node (lf 3825639449) (lf 7822194193255813709854) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 1062934733606715404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178773) (lf 1153011673687425032) (lf 3178773) (lf 3178773))) (node (node (lf 1269899) (lf 774702708455473176) (lf 9002947957855609290808) (lf 1269899)) (node (lf 12953575607) (lf 819749695416352812) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1130533258909286422) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 8707754992490189996044) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 130851414065166) (lf 1335431)) (node (lf 999903581552459926) (lf 86871082909726) (lf 972891881875308612) (lf 999903581552459926)) (node (lf 680003) (lf 116559775957036) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 16845946950) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 123158389719136) (lf 90170020102166) (lf 10268844169)) (node (lf 1417261) (lf 8264852997332330070040) (lf 1071984269159415912) (lf 1417261)) (node (lf 61028197523471) (lf 963870381587365942) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211053) (lf 1130538758749208632) (lf 7584211053) (lf 7584211053))) (node (node (lf 114358941237384) (lf 810742501865848876) (lf 17181376568) (lf 114358941237384)) (node (lf 134702591025301) (lf 7822203199355556839452) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 698134917183275016) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347548) (lf 1099009161364930670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100615985488019) (lf 105564055928896) (lf 8707908128071660404772) (lf 100615985488019)) (node (lf 1564861) (lf 100066161770526) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 1130517865209397262) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 7674737322161552801800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 8707800029585975410702) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 864786795630952494) (lf 1153049061109858372) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 864786790799114286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 16846340214) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206988890263601156) (lf 864780748853870616) (lf 6789149499130388987926) (lf 1206988890263601156)) (node (lf 8707709974640019669132) (lf 810731500642664472) (lf 9003083094431732973676) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 954868679756595264) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1130538759554515012) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 11544059948) (lf 135253218738246) (lf 46732801155093)) (node (lf 34638307581975) (lf 100066027552796) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 1130517864806744072) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 6051198663690790535176) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301641) (lf 123158389325902) (lf 8707755006783841157158) (lf 31337759301641)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 882790749048438804) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 1062968268442927112) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 127553281785876) (lf 1543577607)) (node (lf 15503581351) (lf 1135007171320184886) (lf 140751985492038) (lf 15503581351)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1130504672680280102) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 107212853280796) (lf 8707908120375079010326) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 10201186328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 138546787237960) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513980596) (lf 138003206504528) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626117) (lf 13087653934) (lf 130857453863016) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 698140415009931276) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 14496628744) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007049) (lf 123156241973344) (lf 7674728341350577111096) (lf 119309428007049)) (node (lf 12685058205) (lf 9297942734051098345516) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 738675561106538518) (lf 843843) (lf 843843)) (node (lf 3440961) (lf 90169349013516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 86871082819614) (lf 8707745989688981749780) (lf 11208417415)) (node (lf 15637717129) (lf 1008922874427998292) (lf 140751985573968) (lf 15637717129)) (node (lf 14027366541) (lf 1135006070465953844) (lf 14027366541) (lf 14027366541)) (node (lf 16980484269) (lf 1107976778201088038) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938911371) (lf 810734798842003486) (lf 114360350015526) (lf 96217938911371)) (node (lf 16308953267) (lf 711654510547943452) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 16912449614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 138004682965102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650327059) (lf 864791188308672547) (lf 8560118002699601379364) (lf 30238650327059)) (node (lf 101717107974297) (lf 6715398556030482104350) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 1130537656284774412) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 8707610875103090622472) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606868) (lf 954846693550620696) (lf 1098997068683182136) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 864785691690139692) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1107970730551590934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408201) (lf 1153049057351761932) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 82472901722126) (lf 548871)) (node (lf 990895282651873428) (lf 810733704497758236) (lf 1153052358839484472) (lf 990895282651873428)) (node (lf 141300197728441) (lf 105564659515436) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 11141079078) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188963496369373188) (lf 98966986424372) (lf 1153030366190682132) (lf 1188963496369373188)) (node (lf 1044936279761125512) (lf 1135030261064368224) (lf 1153049061915164752) (lf 1044936279761125512)) (node (lf 14832672909) (lf 8265096207105371308084) (lf 14832672909) (lf 14832672909)) (node (lf 62129856700463) (lf 891813891691561016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908618) (lf 954849988058832926) (lf 135251071254566) (lf 783713206245908618)) (node (lf 31339638464533) (lf 6715389547731715719196) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 123159530176596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818216) (lf 17181925592) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 47832447049751) (lf 100066497790006) (lf 8560172045895129923620) (lf 47832447049751)) (node (lf 106115288703129) (lf 783713204097630238) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 10403037198) (lf 1843421) (lf 1843421)) (node (lf 3522841) (lf 972878683709046792) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3318163) (lf 972867688995258382) (lf 1335443)) (node (lf 352291) (lf 783720902826508332) (lf 9076734940747651481668) (lf 352291)) (node (lf 1613893) (lf 11543642156) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1769595) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 1179683) (lf 114359276273686) (lf 9597722763)) (node (lf 3020201997) (lf 8264916047727113371672) (lf 1099008065946943596) (lf 3020201997)) (node (lf 1712209) (lf 12214452278) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 1130517868833275972) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 107213927022636) (lf 129755526299716) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 9127813128) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719037) (lf 1108019659154571380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118209782210711) (lf 12886237248) (lf 1153055656032239652) (lf 118209782210711)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1071941932995690510) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 9002902895471056437256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 140751985033230) (lf 11074084997)) (node (lf 15369412773) (lf 1008901983707070510) (lf 8560226107782356140102) (lf 15369412773)) (node (lf 126457193447558) (lf 9298023799943902789678) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 89620399128600) (lf 7674728322658879438870) (lf 95118293049483)) (node (lf 7449468967) (lf 100065759117336) (lf 7449468967) (lf 7449468967)) (node (lf 8929188018558074372242) (lf 9298113881832055013440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564533) (lf 138003206422598) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 864786796906020910) (lf 130855843250256) (lf 99516071190675)) (node (lf 135802505339063) (lf 9298023790048298139676) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374647448) (lf 1130533257969762312) (lf 119311374647448) (lf 119311374647448)) (node (lf 3227907) (lf 8781316786604770230280) (lf 3227907) (lf 3227907))) (node (node (lf 1261038683667218440) (lf 1135023665269669972) (lf 8781587019075087368230) (lf 1261038683667218440)) (node (lf 4094074925) (lf 1134993975838375966) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 118757658886164) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522869) (lf 8707908112678497615880) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3375485) (lf 17181081620) (lf 4764852231)) (node (lf 127005338427527) (lf 105562780860480) (lf 8781713137456840015942) (lf 127005338427527)) (node (lf 5302214667) (lf 11677859886) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 936839992360697894) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 89620667564060) (lf 107763145932836) (lf 43432789794827)) (node (lf 167130062766124) (lf 9298167903037351002136) (lf 167130062766124) (lf 167130062766124)) (node (lf 121510599237781) (lf 14362001480) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 1130534362313244752) (lf 2023543) (lf 2023543))) (node (node (lf 7822122132367603810436) (lf 963869282075697204) (lf 134156257230956) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 123155772080156) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 882790748511567884) (lf 2056415) (lf 2056415)) (node (lf 3457291) (lf 17180983304) (lf 3457291) (lf 3457291))) (node (node (lf 972878684850667656) (lf 15033983072) (lf 972886383511781432) (lf 972878684850667656)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 129751768203276) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 101164599672846) (lf 1106053)) (node (lf 10551816850382935736334) (lf 1134992877669023772) (lf 972886384317087812) (lf 10551816850382935736334)) (node (lf 140750441922748) (lf 11543314476) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 16845832248) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989885655097348) (lf 10939924552) (lf 1153035863748902932) (lf 1188989885655097348)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 9003083079038570184784) (lf 90068884478223274941366282)) (node (lf 1062963874826322060) (lf 123157382692916) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 131407344877742) (lf 138003206307896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059469) (lf 10940039198) (lf 114361557975096) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 7822194192156302082076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 123159664394326) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 1099005862830047336) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118207768879251) (lf 12214362166) (lf 8560181053094384680996) (lf 118207768879251)) (node (lf 499739) (lf 810734801861902366) (lf 499739) (lf 499739)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 972885280778911752) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3473761) (lf 9002839848374808018958) (lf 872488965)) (node (lf 1400995) (lf 94567664304172) (lf 1071975471724216388) (lf 1400995)) (node (lf 11953940565910645915652) (lf 810743597954924590) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 15838961772) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 734172511369134104) (lf 130851950936086) (lf 13624500363)) (node (lf 130303739125901) (lf 7084333434206809341976) (lf 140753864687732) (lf 130303739125901)) (node (lf 62128917192777) (lf 9298167919530025418806) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 1130531062973005892) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1008913530458210348) (lf 17181474884) (lf 7748434236364146507923)) (node (lf 1499191) (lf 810733702350274588) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1130494775062216712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 8707493781512778776584) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551489900690) (lf 116561319460936) (lf 972885282792177702) (lf 7896026205551489900690)) (node (lf 1466539) (lf 86868935376926) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 698140415546802196) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8560226073697495678984) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 7674521155976508391444) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 98965710815284) (lf 9076734941847163109446) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 954858784151945262) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 10201096216) (lf 8707754997987748134934) (lf 95117487743109)) (node (lf 131403384971407) (lf 9298023787849274884120) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544200348022960848916) (lf 117660629778496) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576181) (lf 1071965573368102982) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 15571026024) (lf 117110136283283)) (node (lf 100617327796375) (lf 85769423749148) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 1130537656016338952) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 972859992011096072) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 14227767363) (lf 1098997067475222566) (lf 119307280507029)) (node (lf 8389107757) (lf 6715398563727063498796) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 1071941933398343700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 9003074032256896827400) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 7231871355800711905300) (lf 9597689991)) (node (lf 11208532105) (lf 9664593992) (lf 1153052359779008582) (lf 11208532105)) (node (lf 15906513099) (lf 8264961099116549947444) (lf 15906513099) (lf 15906513099)) (node (lf 110016824881924623630630956) (lf 1044926383417786406) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9961593105863866925062) (lf 1135014318951071772) (lf 127554355527716) (lf 9961593105863866925062)) (node (lf 167133284139052) (lf 138548666662936) (lf 167133284139052) (lf 167133284139052)) (node (lf 134705007206597) (lf 16912449608) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805995245751) (lf 1130538760359821392) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957885309060) (lf 98963563241524) (lf 17181818990) (lf 7822230220957885309060)) (node (lf 3825655833) (lf 6420241643651337650206) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 1130517865075179532) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 8707601867903835865096) (lf 3293453) (lf 3293453))) (node (node (lf 1286299) (lf 16912769148) (lf 972891881070002232) (lf 1286299)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 138003206029334) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 7305649320498383061004) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 14496677902) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 810734804009386014) (lf 9002902928456405270596) (lf 86441664369572064459407374)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 16845930564) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 13087408206) (lf 1153049057888632852) (lf 84122371432581)) (node (lf 11745452171) (lf 85772107743256) (lf 1153055658985029712) (lf 11745452171)) (node (lf 61028331806791) (lf 9298023804341949300790) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 1130534360702631992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 936828446616682632) (lf 783720904101576748) (lf 130854232637496) (lf 936828446616682632)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 15033303136) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056435) (lf 140753058881640) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834823) (lf 954868679756505152) (lf 1153030367264423972) (lf 100615582834823)) (node (lf 1007679) (lf 7896026205547059920926) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 891797947900542990) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 9002893888271801679880) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 972886380693209102) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 1135001673762045996) (lf 8707908145663846449220) (lf 10773348927599370608674)) (node (lf 1630279) (lf 819750797209681966) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 16509747227) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888517) (lf 810737553325326360) (lf 7305649325995941199894) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 95667712540696) (lf 1153052362060709992) (lf 1062952877763674276)) (node (lf 15101206673) (lf 138550679928886) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 1098986071620747332) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 1135001675037114412) (lf 129755660517446) (lf 46731190509587)) (node (lf 65424767508503) (lf 819740899323330588) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 891797947497889800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 972855593964519432) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1253401) (lf 1597512) (lf 7674737338654227218470) (lf 1253401)) (node (lf 2056363) (lf 1134993975838097438) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178801) (lf 9076734907762302648328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 108861583835156) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 864791193677463606) (lf 1071975471858434118) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 954858786031042606) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1071946881670430756) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11611021453) (lf 810737553593761820) (lf 1153035863883120662) (lf 11611021453)) (node (lf 1071952929991475342) (lf 83570400493592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509764628) (lf 12885819456) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664330421) (lf 1130538759688732742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190661) (lf 1135002774548742190) (lf 16510550134) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 10469621788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 140754333794312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 107761266884616) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 14362632278) (lf 1153049059096592422) (lf 101715094446217)) (node (lf 12953559197) (lf 7822203208151649861676) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 10403102742) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 1153055654153191432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 123158389325859) (lf 7674674278363839266836) (lf 10134610055)) (node (lf 15637733513) (lf 9664593998) (lf 1062968273274765392) (lf 15637733513)) (node (lf 15906463885) (lf 864790092018352180) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 1130534359494672422) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 774708756708950046) (lf 17181212708) (lf 87420906365063)) (node (lf 12148170899) (lf 711654508266242076) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 15033172046) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928128694) (lf 138004280311912) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 30238650343447) (lf 12080930868) (lf 7305658340891777351716) (lf 30238650343447)) (node (lf 4362543129) (lf 774706004842872862) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 7305658325498614562824) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 810731505474502680) (lf 1153035866164822072) (lf 1286173)) (node (lf 12953575599) (lf 7822239236948668891180) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 9002902897670079692812) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 135249460641806) (lf 1597575)) (node (lf 999903581552459918) (lf 954849992085504030) (lf 8560226106682844512324) (lf 999903581552459918)) (node (lf 1614019) (lf 117659287601196) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 13959913552) (lf 15906676901) (lf 15906676901))) (node (node (lf 684626317392527492) (lf 10939924592) (lf 91269531746326) (lf 684626317392527492)) (node (lf 3020251173) (lf 711652311524687896) (lf 1099005866923688040) (lf 3020251173)) (node (lf 100949364644900102929465414) (lf 100063074910262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 140754334187576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114358941221000) (lf 819749693805658147) (lf 108864805060676) (lf 114358941221000)) (node (lf 134702859460757) (lf 783712104586002460) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 698136016694919176) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 1130537662861443182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118208171532435) (lf 107215269527616) (lf 8781695104366632828964) (lf 118208171532435)) (node (lf 1548467) (lf 864777995108745246) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 118757658837006) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 972886380290555912) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 8781587005880947834894) (lf 4630683653)) (node (lf 12148121765) (lf 95667175882798) (lf 1153051260133146692) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 7822284274044454305838) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 2097307) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206988891270258692) (lf 107212584845336) (lf 7305658333195195957270) (lf 1206988891270258692)) (node (lf 1062952877763625100) (lf 7896017195049270280216) (lf 1153052362329145452) (lf 1062952877763625100)) (node (lf 16309199059) (lf 105560633098304) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 140754334285892) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465157) (lf 11543273516) (lf 17181491270) (lf 29139004465157)) (node (lf 65424633159703) (lf 864776895597117468) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493337) (lf 118757658787848) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 6124985639985762959368) (lf 3162371) (lf 3162371))) (node (node (lf 31337759285257) (lf 13087146062) (lf 8781541983078813581350) (lf 31337759285257)) (node (lf 4362575925) (lf 117658348077086) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490649) (lf 1130511268542185492) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 1071975467697684488) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 129752305074196) (lf 2617319431)) (node (lf 12282290311) (lf 12214992950) (lf 8707908146763358076998) (lf 12282290311)) (node (lf 57729796874249) (lf 117659421818926) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 882796796832153638) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 85767142006812) (lf 1153049058022850582) (lf 11611119757)) (node (lf 4362461229) (lf 954846691403137048) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319301) (lf 639048) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513849524) (lf 1044949473161969744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670533) (lf 819754099167117364) (lf 134155988795496) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 963856089681149980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 10403020812) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 127552476479496) (lf 3227913) (lf 3227913))) (node (node (lf 828746454143238280) (lf 123158389456992) (lf 972885284000137272) (lf 828746454143238280)) (node (lf 16980091061) (lf 95669054717996) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 747682760361295894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506497) (lf 107761535320076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 94567664025635) (lf 7674737328758622568468) (lf 13355901063)) (node (lf 15637880969) (lf 116557897138260) (lf 8707908152260916215888) (lf 15637880969)) (node (lf 15906611409) (lf 12080185396) (lf 15906611409) (lf 15906611409)) (node (lf 1135037413930598572) (lf 1130538757541249062) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96217938911367) (lf 819744752982736926) (lf 14496874534) (lf 96217938911367)) (node (lf 16308920467) (lf 9297870667660967264284) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 963886876006727764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913385) (lf 138005085618292) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 864791194952532022) (lf 8707691955289546227748) (lf 47830836371475)) (node (lf 12953526455) (lf 7084333437505344225310) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 1107970729880502284) (lf 8389369941) (lf 8389369941)) (node (lf 3326231) (lf 9002758780282980319240) (lf 3326231) (lf 3326231))) (node (node (lf 10478164998020038606860) (lf 83572548304920) (lf 1108004267937939512) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 7822284272944942678060) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1130538756467507222) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 1153051256375050252) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 8781325797102559870990) (lf 155659)) (node (lf 990895282651873420) (lf 819740903752515612) (lf 1153055657374416952) (lf 990895282651873420)) (node (lf 106115624304824) (lf 954857684640268332) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 16845684774) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188989884648439812) (lf 100065222246435) (lf 8707800032884510294036) (lf 1188989884648439812)) (node (lf 127555698213000) (lf 15033565280) (lf 8781713142954398154832) (lf 127555698213000)) (node (lf 15906414733) (lf 116560312827956) (lf 15906414733) (lf 15906414733)) (node (lf 13503521126143666995246) (lf 1130512370469748792) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 783713206245908614) (lf 1008893184392585246) (lf 17181229094) (lf 783713206245908614)) (node (lf 64325255864357) (lf 7084324429206577840156) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1135023662652325972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693418338862825528) (lf 1130533264412213352) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84023517546404981246148614) (lf 107214598438966) (lf 9002893903664964468772) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 9297942726354516951070) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 16845488142) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 9002839845076273135624) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3375457) (lf 8781388847497343172622) (lf 1597587)) (node (lf 417827) (lf 819749699845537836) (lf 1153035866970128452) (lf 417827)) (node (lf 11953868501719538221060) (lf 138550008840236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449944167) (lf 2056408) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 1335440) (lf 14496743446) (lf 13624254603)) (node (lf 7315234853) (lf 774702706307989528) (lf 1108016364713328750) (lf 7315234853)) (node (lf 53331750412361) (lf 954863184077553718) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 118760410406980) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 94568939372588) (lf 130855037943876) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 810733699665920028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 738675560167014408) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131228) (lf 1130538762775740532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145159) (lf 12885450816) (lf 972878685722312742) (lf 118209782145159)) (node (lf 1564843) (lf 105563719991326) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130534357884059662) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 9076689871766028861448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 1153049057485979662) (lf 13221568645)) (node (lf 99517413499013) (lf 95667176210478) (lf 8707800060372300988486) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246859) (lf 1134996726496591896) (lf 8707745990788493377558) (lf 10537246859)) (node (lf 7449468943) (lf 864774696573861912) (lf 7449468943) (lf 7449468943)) (node (lf 1744981) (lf 116561118134336) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 1044943975603830854) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235091) (lf 95668450951214) (lf 134154378182736) (lf 117108257235091)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687640) (lf 1071941932593037320) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260675) (lf 82472499068936) (lf 3260675) (lf 3260675))) (node (node (lf 1261038683667202056) (lf 1135023662652096579) (lf 1153035864956862502) (lf 1261038683667202056)) (node (lf 4094074909) (lf 10604118046) (lf 4094074909) (lf 4094074909)) (node (lf 141302345441489) (lf 138003206012948) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 8781695088973470040072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3391869) (lf 7231862348601457147924) (lf 2617434119)) (node (lf 127005875298439) (lf 1135012668878323776) (lf 9003074066341757288518) (lf 127005875298439)) (node (lf 1925323) (lf 138550143057966) (lf 1925323) (lf 1925323)) (node (lf 68727060930667) (lf 1130517866820010022) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 25840603750407) (lf 85769423708188) (lf 108862657576996) (lf 25840603750407)) (node (lf 1369155863667130412) (lf 123155503644696) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134704738771141) (lf 15033172040) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 1098992668690514000) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957885309074) (lf 1008905279020490804) (lf 135255768875116) (lf 7822230220957885309074)) (node (lf 3825655861) (lf 1134992876326748188) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 891797947766325260) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 6125057697579801018376) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850651272) (lf 138549404860528) (lf 9002902921859335503928) (lf 972878684850651272)) (node (lf 4362592311) (lf 7896017206044386557996) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 135249326424076) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 107761669537806) (lf 1138821)) (node (lf 10551960965571011592206) (lf 10470162460) (lf 8560181070686570725444) (lf 10551960965571011592206)) (node (lf 140750441922744) (lf 1008900880974069804) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 13153894427) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432583) (lf 9664266307) (lf 140751985082388) (lf 84122371432583)) (node (lf 11745468587) (lf 702645109585575960) (lf 9076870055333542608976) (lf 11745468587)) (node (lf 1062970472298791052) (lf 12080513076) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 131407344877742) (lf 1130531062167699512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 10603749406) (lf 14497022008) (lf 114908697059465)) (node (lf 101716973740197) (lf 7895981168451274506268) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 14362214486) (lf 135804250415315) (lf 135804250415315)) (node (lf 1024123) (lf 1130537662458789992) (lf 1024123) (lf 1024123))) (node (node (lf 87421443301511) (lf 13087719478) (lf 8707755005684329529380) (lf 87421443301511)) (node (lf 1007677) (lf 98966650126366) (lf 1007677) (lf 1007677)) (node (lf 14832803997) (lf 1130494775464869902) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8560172030501967134728) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1153022669206519822) (lf 1409359877)) (node (lf 1466531) (lf 954857688666898476) (lf 1098997069488488516) (lf 1466531)) (node (lf 15369674949) (lf 98967723868206) (lf 15369674949) (lf 15369674949)) (node (lf 7986864231) (lf 15973179502) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 135249997512726) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 7822203197156533583896) (lf 140753998905462) (lf 130304812884133)) (node (lf 1513271052884099144) (lf 123157516910646) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 94568939651116) (lf 114362497499206) (lf 1220629)) (node (lf 31339772796951) (lf 9297969746852769595420) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 828747552714588168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224555201) (lf 5460875831733246869512) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7896026202252887867526) (lf 10939662408) (lf 8707745999584586399782) (lf 7896026202252887867526)) (node (lf 1466523) (lf 10603790366) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 1130485979774369812) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 8707800026287440527368) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 8707538824106122330132) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 954862086713409588) (lf 1153035867104346182) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 95665028448302) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940485) (lf 13087473688) (lf 972891878788300822) (lf 9731940485)) (node (lf 131403384938639) (lf 105563317338136) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 9298167925027583557696) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706483601589) (lf 1130534361642156102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86321931657349) (lf 95665028186147) (lf 15839461484) (lf 86321931657349)) (node (lf 135801968418983) (lf 1134992876326420508) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1107970729612066824) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 8707538817509052563464) (lf 3416479) (lf 3416479))) (node (node (lf 101715094462601) (lf 14228676692) (lf 1108004266729979942) (lf 101715094462601)) (node (lf 8389107741) (lf 7084333445201925619756) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942032) (lf 1130534358286712852) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 1153051256106614792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 7305658332095684329492) (lf 10134560903)) (node (lf 15637733541) (lf 1179720) (lf 1153055658313941062) (lf 15637733541)) (node (lf 14027415693) (lf 819754095744565300) (lf 14027415693) (lf 14027415693)) (node (lf 13429734148749317144620) (lf 1130531060959739942) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593105864873598982) (lf 10940022812) (lf 129753378816036) (lf 9961593105864873598982)) (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 14227767374) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805189939383) (lf 140751448268880) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 107214464221236) (lf 135256305746036) (lf 1237015)) (node (lf 35737953542169) (lf 7084324430306089467934) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 118757658820620) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 8781388844198808289288) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 16912449603) (lf 8707800052675719594040) (lf 1302683)) (node (lf 4228309023) (lf 98967589650476) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3162439) (lf 7674584201973245181964) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 127552879132686) (lf 1138823)) (node (lf 855771350710796430) (lf 864777999537930270) (lf 9076689904751377694788) (lf 855771350710796430)) (node (lf 581699) (lf 954857686519414828) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 13288824902) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907717) (lf 116559172468820) (lf 9003083046053221351444) (lf 9731907717)) (node (lf 15772016811) (lf 6420178589958019465240) (lf 1153056758496673872) (lf 15772016811)) (node (lf 44535523106831) (lf 105565330604086) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856946281) (lf 1130537659237564472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936828446616682632) (lf 878297596391964716) (lf 134152767569976) (lf 936828446616682632)) (node (lf 101716973625493) (lf 6715398554930970476572) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 138553498501216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 1130534364192292972) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879239) (lf 963875879145439267) (lf 1062968270321975332) (lf 118207768879239)) (node (lf 1007667) (lf 819742001116659742) (lf 1007667) (lf 1007667)) (node (lf 1826911) (lf 1130512367651176462) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 9076680864566774104072) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 1153030365788028942) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 11543904300) (lf 8781695121958818873412) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 9297978763947629002798) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 16510050422) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887652997285959254020) (lf 878300893584719896) (lf 972867689532129302) (lf 9887652997285959254020)) (node (lf 1062944631225090188) (lf 6715425574329711493144) (lf 1153055660595642472) (lf 1062944631225090188)) (node (lf 15034097808) (lf 963875879145504832) (lf 15034097808) (lf 15034097808)) (node (lf 16577880275) (lf 1130537660042870852) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 1135014320024813612) (lf 130855172161606) (lf 29139004497941)) (node (lf 30239992635415) (lf 7822239228152575868956) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157438144) (lf 8707502788712033533960) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 13745439023113) (lf 117653516173379) (lf 972886382303821862) (lf 13745439023113)) (node (lf 2056347) (lf 10603839518) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 747682760227078164) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 1153035862943596552) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3375481) (lf 114359142055956) (lf 1105927)) (node (lf 12282355879) (lf 954863186225037366) (lf 1098997069622706246) (lf 12282355879)) (node (lf 57729796874309) (lf 9298113871936450363438) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 1130534359360454692) (lf 15638249700) (lf 15638249700))) (node (node (lf 95118293049477) (lf 864780749122306076) (lf 1062968269382451222) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 10201137176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 138551351017536) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 140754334302278) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 11678277678) (lf 2097368) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 954848890426392604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 698136016963354636) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 108860778528776) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 14362001475) (lf 1153051258119880742) (lf 119307280490633)) (node (lf 16980123837) (lf 7895990184446622285868) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 10067337238) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 1153056753664835592) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 89620399390744) (lf 8781478922788425629716) (lf 11208351879)) (node (lf 12416491657) (lf 138548129792078) (lf 1071975472529522768) (lf 12416491657)) (node (lf 14832771269) (lf 105565196386356) (lf 14832771269) (lf 14832771269)) (node (lf 16980484325) (lf 1098969578946330662) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387271) (lf 783715955963707422) (lf 107763280150566) (lf 96216999387271)) (node (lf 16308936883) (lf 7822131141761518780444) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 138546787516494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 138004548747372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836387863) (lf 12080144436) (lf 7231952429390097743908) (lf 47830836387863)) (node (lf 106115288719541) (lf 9297933719155262193694) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 1130534357749841932) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 7674593206973476683784) (lf 3162391) (lf 3162391))) (node (node (lf 10478020865789331144716) (lf 819738704729260056) (lf 1044953873154637880) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 9297978762848117375020) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 140751985016844) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 17181032462) (lf 1204363)) (node (lf 8191210140077751713934) (lf 1008893187614048286) (lf 8707800059272789360708) (lf 8191210140077751713934)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 16846028880) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 9664593987) (lf 101165136543766) (lf 1006739467)) (node (lf 7315234859) (lf 86871619387416) (lf 1108013066178445416) (lf 7315234859)) (node (lf 100948774286038799349235726) (lf 12214403126) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211049) (lf 891820488761327684) (lf 7584211049) (lf 7584211049))) (node (node (lf 1204243) (lf 819749701120606252) (lf 114362363281476) (lf 1204243)) (node (lf 134702322458773) (lf 9297942725255005323292) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 698139315229851656) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 1108016360619688046) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 1153049058962374692) (lf 118209782145171)) (node (lf 1548459) (lf 7822284265248361283614) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 1044920335231418382) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 8560181037701221892104) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 1153035863346249742) (lf 4630814725)) (node (lf 11611185285) (lf 95667175931950) (lf 1153052359644790852) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 7896071250339426730030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 2097403) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720907) (lf 954852741401444376) (lf 7674593214670058078230) (lf 86321394720907)) (node (lf 1433647) (lf 98966247473176) (lf 1153055660864077932) (lf 1433647)) (node (lf 14295916691) (lf 1135012667535769664) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 936857584546742342) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 13087637548) (lf 14497218640) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7822284264148849655836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687700) (lf 138003205914632) (lf 123159866687700) (lf 123159866687700)) (node (lf 3187075) (lf 7305577260705321746440) (lf 3187075) (lf 3187075))) (node (node (lf 1261021641035644936) (lf 639043) (lf 1153030367398641702) (lf 1261021641035644936)) (node (lf 4362575917) (lf 1008893185466564638) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490641) (lf 891797948303196180) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1098997065461956616) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 130851816718356) (lf 4764803079)) (node (lf 15503515783) (lf 105562780532800) (lf 8781695123058330501190) (lf 15503515783)) (node (lf 12101532530700077023300) (lf 9298167915131978907694) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726091) (lf 1130511269750145062) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 954852741669879836) (lf 1153056754604359702) (lf 6346382602072256233604)) (node (lf 7583686701) (lf 116558433779736) (lf 7583686701) (lf 7583686701)) (node (lf 117112149942421) (lf 116555749425224) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1130531063778312272) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136348821) (lf 864790095440904244) (lf 135255500439656) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 9298122869240100470812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 738675560435449868) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 129751499767816) (lf 3260681) (lf 3260681))) (node (node (lf 972861642219094152) (lf 1135030262339436640) (lf 8781532985775163473976) (lf 972861642219094152)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 828744803063103510) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 108861046964236) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 94568939913260) (lf 972886381095862292) (lf 13356032135)) (node (lf 101166211170440) (lf 1135023663994601556) (lf 8781695128555888640080) (lf 101166211170440)) (node (lf 14832771213) (lf 1008905279020580916) (lf 14832771213) (lf 14832771213)) (node (lf 1957999) (lf 140748629696550) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 864777994370547742) (lf 127554489745446) (lf 6420178585566483398790)) (node (lf 8929043885775664726162) (lf 86871887822876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 135254427000950) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832446984211) (lf 100060793061411) (lf 1153022670682914852) (lf 47832446984211)) (node (lf 106115288719513) (lf 783713201815928862) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 1130538755796418572) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 1153012773199069192) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 10201727000) (lf 1153049060304551992) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 11007123492) (lf 7315726437) (lf 7315726437)) (node (lf 3359055) (lf 7231790287708884205582) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p36832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17423e4c85b0f9150ee3748ac4a873163c96554378bbe1a32a1ac6f30de20d4c2965433869614b2103c1ed040d1ae62d385ca897b12f435c5431814a0402a17c22d052200a29ffc05f27fd50b696b838902c550ae31d868aa8530ccc129542787ea101aa12c2bf0d1d508e00d85faa55718e421dc417087547f6955870323f95086322868aa83f105c035843ca83b01740358fa4a8370bcc1dc541983a606aa8fbc6ff23ed505e11586470bf546e602e805f2371505612994138d261d62a08c12b0a2213129e7c453279d503e1d08572a81b191c345540b857e041a53fca7f14a21b045274a7f8d861b1c53f540989ae4fbaa03c0870f3b1e74a02c8630eb51ee642987b8a807195412894018d2620ea9fec8610f694f3e9e793fd010d4ffe20b843b010e1fbc9fec8610eb14fee00c801f02014fe637e8eeca7ef11742288d36a7eb0a3c16853f389964fc6435880d90b620329f7c41d27db011c21953eb8bf61c5435b8572a79f105c11187a70fde094c374843c855b186439182ad090e4f3c33e53e986da4462433c8730f9908ee110935d04751d3e433874f27cf20a42d953e58782100242cc86b0e121d463a88858a7c71ba49264429882a10a29f0c8610fdd4f7e2af857109154f7600180baa7b7088411b471d8e1e1c729ecc06f01394f5e168868e8e371c3c38d53d584b21a3a974c70f07921c72188c63b0cad0ab615686190e4619f4399831107524cfc96b86da86231c8c39885c30b7a1ccc1e9861927aa122c2b78107267e4ba4998828f06214f5630c84750d661b6436d84d90ae60eac96b46b38e2a1aca156c6190e4619f4399873107a616149e785cb055a15942b38107267e4ba499883118db60c441dc53d3882a180c22b8428a7a31dac3cf53cf8e660f4c083933f25d24cc414786db06320aca359c6b30ae54f361828605007608e29e5c6d50e514f260918164a5e30fec97853c783d60fbc0ba8210a78b07ac1f880e904254f0e36886cb0bf51d0e41788310fb9086e0f7821a8a0f141c395c8170f2910462c8872a82db1c4c394872b0d6218642fd416782ce00440b6440f88220e6c207474180161d0c3a0444980fa11223c1c85b0f05112620f85290c9211229e0c605046d4efe20f939ca77b13ac2a153bb8a32111a276c4dd09da15ca9dcc35327454ede17d83b8a76b107c31f8446a39f1c048e753b385e60d5a9d8c05102d14ebe00f81aa8887107c22153ad883a08a40298028a75712ec2b953a9851e0aca423c861108d4e9e6d38da50ae51fae41287eaa74b218c3ce53a38d621bda9d0c3010715110e28d8442a73f18fc9c8539d8a36111a9cdc12507714e660919397809e0c7c0b447a58a321bda3a6c74d0f4902be0f980aea72b02ac0805393883e110a9c8c41f08894e3632293858c9a0b4a3ccc41f27191d5e3cc85b50eae20ca3c8d3850f211e5e3a98796a71f1974345538d8c9a11129c5c22b04d14e2609481a88f1b16243c6538787be08129c2c873104d4e0e0ae814b00514e060a3815700514dfe2f886daa6fb0a3c16b42058b1e08129bdc58b09e94de620f8448a6ef4d8c2da5375883e1934224536183da4d829b9c22b0c9a09a29b8c3d508194dbe25d84faa6db1f9c3b5c8530ed54d7e0f6935e8fff21cc3ff47e982821fa43bac84b0ee9211642988448f8b1d5c3e2536b8b0e0f749b4c7130e554d9e43187e4a6cb209c409c8731025200639f88288ea71d4c4005363a5c220a240dc8311035205e3a88816a6a307b49a853618b264d7e1ea8206a6bb1fac41287a2a6b71644248535987a64c92968c59325a14d5e3e0885b0f154d462ca9350a6ab1f94431883ca6a707bc0f98100a6a30f8c103534f8d860f2438f534d8cba19f29a5c6430d154d2614782d2a68f18f432b53458c261b6c2f58656a687177c3795341a29a1c0c887533f8bd617c4345533d8bbe1784345533b8eaa21ba99cc0b1266f199499253358c861bca427c753109d4c261e59308a6674b8498b533187a6101a98bc3c7262d4cbe1c48406a65b0e1496a532b86be0eb416d532981b2081a993c22d045e0ee2992c28f05714c8e3d388610fc54c8637f910ea63f11a42b9531d873e0b4a98dc71307c219ec39652f58e1e4bd298cc6fd22994c5e38785810d861c7a3d9d2ff08011e263ec873f90d21e22146c73f0f660a3298ac23d07b20aca989c12b04351efe43487bea62310842118572911b22444468028a61f12e4267530d8972141a985c12f0d7613da984c5810cd61c82983c2f3260b0a3c1ec83b8a60707a42c081faa60304bc0e052ffa5c21f6297ec3db02a24b2a50cca6b01d2286297dc20704060f6c0b452f985e20d0297bc38103c94bd62c0871ea5e705640f352f183de064410d52ef8c26195a976c61f08654bae3cd869390c21e9a348c4b514dd041e34885e90d2504160828017020d1f7e3ab87de906b1cfc41a85dca5d30fd439952e7824600a2972c1ef04394b8e25d84f6a5c321a443352df8fae4b764398790a5b702c415c52d9873a0d5a96bc38325ab0f4420352d387b20ad2968c1ed01ba1e361ef82068eab1d543c652cf8956166c2da52cd8be217841f185952596081439681510dbd08160f6815304094b2e0f68204a59307a42bd83c103f54b1e0f5859d07d608422dcc467091116de2dc854b0b6d4b1633183b30ae5) (ReplayFast.packedGroup 6 0x1c5c96248698e2e4b32431d34122a521860ec948890b70164a7848538d36536a428c05d292920e620e9474906f01aca584761882e1d82418c06b299520be37e91f6904b08849e048238e264f2a0fdc1e903f508360f5820c842707ac10948218b264ca211ac221046908ce11082328473088411c41fd83d207f20ffc1e903fd07de0f481f683f307a40fc4427882a109a216c415085908560f58214842307ac108420f83d6083a12ac22304a90936111824c887b105c21e425184460942127c223049d207e38793088fc31c3c9a7471f8e1e1c7a21fc417087d1c8638787208f971f843e5478f8fc21e3a3c2c7e10f091f56418882e8e971f543a547638faa1d8a3a4c8250e911fd641287f48edb20943b640a390a2028a3fec8510ff91f0642d87c08f9f21a43e7474790d21d1a3e8c8730fa11f1e43987c6900f214c403476990c61da239ec8610e79177641c85dc8fa720dc2ee4555904615523e8c81f0aa91f3e410855487331f441cc47658fa60e623a3c7cf0731028e3b280a280171d1c00547458e8a002a39ec73d00151d263a4800a8e971d2c00553ed8e4618649f655158c7201ac24b843aa98b07b4a6255138c8a1102a66c0652999519629b9464a93301aca4c435d883e0d72195c41f065551561149454897b1c5425e42378c1208daa08c42328214aae03592aa88231c4c20853c58b464f12998c3f52661110e03e8442a77f01f49df478d83da1e32096c1f102590a661168298840307b4100420383da080a104c1ed0411092611482488cc71c5c33147298e261ca2393c7130e4d0bfe11782fe898b108c262421983de086210fc1ef043d085e0f782168e5b1c4c39652f5879e4bd29b9c07f26e54c6e2c8931aaa230eb41d38356aa1f12ec29545d7831200a215ec5d70d110ade15b839f05795436039950b8c8a4e42a84c41f0a320d72a83c5a70a8d4c1e1fc93068f631f543d855058ab214aaa81c469091d540632186f0a807088c162869f280553fea00865490ab02ac081477d90aa1df2a7ec00f02055206a408654a8b3164ca2c545f8c92517a9d1c829101721a440546b38c960d249d1412b8d6615cc09584c4a9f701fc9ba5453824e15ca277c4ef28a553e611182c904a110ae20a842a84a7088c12954bf844618b4a5f54058c325012a7bc051005151fe111947ea9eb13a40ec8544a9e751ec1ad54f18c5a5252a77c0a70ae553b603c9378a9d7180c313869f0ca952ae358861f295553a632586f0a73b107c326939c90831d8c4208654a9cf21043b154e58d4a1952292d4130109147e292851ea97301f4a5c54e389b615caa33c06728cd53862c584f6a9bf18fc222c41f00e61112a6ec63f083e01fc222484390c6210a3b7c8610edd21264298848a9b70aa430394bc9097017c0db8121109553663d382e890970cf4280884b29314ff611193fca9af1854a4dc4e929351f3643987cd0731535631f945ca9a70f64194549584465252a68c0dd02c9533e1a486f4a99b18c424d843aa9970cc4a4c44fd83ae010c04e44f989f2156427e54c9861227d2219c41d0865531e07687710fe553162c78202a7fb094417587a7a7fa1e9aa61c39f05a153061f98355073a101a3bbc8610eed52fe1988252811b088c04654bd8cb619baa5dc121030d52e631f93bea96f12fc2b954b58bda17bc01454b3857e040aa58c417067a1d84a4c9487a90e1fd2242c48508e615ca28fc51f0ae54eee20f863d277552be0cc81e4a95b18fc32b434f869e0d441dc48558faa2152a55c4f106361b7aa14c22300ba023631b94288117022c000808ca9531054019842aa94f18ec347547da8fa1c8c14793150db9526e20e949aa94b184432b54a38c2252863208656a80b1ac439186d88fcb50143f2549f844618dc19e8252a93b1ac4378549b80a210caa4cc2230c72094aa4bc41d0c2a10caa0ac22303760cc4a0a808aa92b0b0c1285493857e0422a48c4ff0de9523e006801d0c3e139c21947ef8fde06ec4308759011152362748164a9174d9c3f8548989d60c6c0b45487904a1ebaa42c5630911520e32186fb0be21a52288c5170a2215caa40d3e1107551fe1628250a8fb1c8c9f6c67d0be21b62299c41f27d914c629885610a6551ee03f8798a8f314e4a3bc4bb0a5d51d6358861f0bf551ce30f84e727dd4bb620e92eca8e30cf4a344fef806200b47f747618c6a140421e4447904a1d821aec64900e6111a1adc35b074a0d729e6c221279951a61119468a8df1eac3b8c8530ee151b6008800d035151ae00681aaa8d318b403382528883107c2205467844604840dc833104a6212e0c387ad0ef7212c3bd432b80f21112193c32b073a0c9aa32c5830b4a172aa31c1930b5214baa30c1530b1e13daa2fc5190881517630a86568363443c0de9058835b06c400c81aca8b745c487a830b20c91b8e09181628dbb1b8c2f186dca8b3007c06392faa8af1ccc2e854558c460922a29c4df0ae5514632e868ca89f029406f544d8d621b6aa25c6b10c3e1b6a10ec3a10736169c10e544987f20d52a23c5f90051511609181aaa887177c2f0868c90831f544204237844200dc1558236a883048c0b4543f814a03fa37cc7130e691bd637a85eb0df150f633d873090cf0e644338864a62707bc9898572a873052ca1c42698456192c13445d3874e0ad22e8c5d30aae)) (q (ReplayFast.packedGroup 6 0xcee3079564866f0724a22429d80b202120bfc1bd2ac61e7404540a38442105c3ad8759274a1a4c9f093db293210ec21e82a3053a0cec19b817f0eca1d0423280a2a5cf01d497348098c720942269c7d11012134aadbd4072ac956d603b94e2a72f13ac9cb55b38062501cacd55b18b52086aad7c62d0c0a56b63548654ab5701e4a854bab89922eaaad4d3672b4f00ccac255a587aa101aad1c3050465562e311958aab43183418580850f3a08e2acfc5a925c91ad635a82feab3b2054281559b8c0a5592accc3f32659565e3ec8400ab2b18ac22a80310c0a5622ac9c0330111564630286270d3e5534ab2558f805a563602c8086ab17014c21955899082021aac3c5130a1a15ca3d0c7a1047156163018428a903189c34e849529014f2e02893caa8ff18cca3f558386be0e2aac0c63310a155f6183957caaff01f49cf557d8c1a08e2abdc60f085155e6318802d092a4ffaabbc2f306b155d631f832a8f431e840a05573810e55c6a098250aadf1aa42288654aadb1cf43b380baa7b307449ec556b88963362ab4c06325d65252a40d481087552ce036810b014a52caab3c06d0216074404e5565806e0a949ed5563807a55861828238aabf019c1988252aabb146c9e0555b901a1552aacc2f307f20d62aabc5570a5d55561ec9324aaa70354246555182b24b8aaa7c18d025955369d2883d0ca9552e2b085caaa9301ac31c947eaa8f018c161862d27f9551630793db26ba10aa0b8c1710e79550e1e984072a830e9c15c47a18eea1e82a9fc15107b6164c965553d807e181464dc655107a4d9c21444938c5a326a246c48d0ab6124a3d8c63900d60b1424a87b0a96718e4035869329660942a97c62b08a254baa71c2cf0c8e4e2a8c0d1810fe5139627294e2a773192c9dc553386fe101aa8dc3f30811532e2d987cf1051531e03294cd058e531a9d8c123276153261798320a97f0a5c2fd536d825a00a29aac3f7081945ee303809f00720aa405d936d085143c62798168a1c3164ca9d4ca18ede03aa5d8cbb102ea328285cc5870e4d42de39f92c8a16b0e7c103502180ce52fa66cc0632995326ea7886a922f52b462c284888ee3197441c44b1a01243c413a90e9204243843b890f1096201c49ba8ad121cd32660a6812c8fe700e49e944b1a17201c49ba90b50c56019424b843b0fe6201c85b86a909612b46874849719322b425d5c60b08552e465c88bab02ea326a5c8c17902ee2e4264cccd902f205dc64c9535175143c68789008a31b05e421e50f1a7821dc4874918d2a35438e30191f699030e6c1af47458e8a03b23b8d35504fa438c874902127824d5487090eb1902426c13e877128e6535c19390e320a2532487855318ac6173aa64c1b929914aae16193cea1c3402487593c12a664084a9881db21d209d487384972136438c95590e0aa63439c03290e9092e54c4876553b87aa4b2aa9cc3f7042d54d61fd8216a5570cc49555533a1d254cca9a9008aa6f18f4a4e5535aa6a075c8755535a78243a487581db28e60c9c873905121c643c424b830901362932a99d3c10ee3439c22590e48e8b1dc43a2552b807218ac9e9948b087954a62b4848aaa43158c2e5551d900e1f9aa83c593040553962d38218a803048401a809f0e814f2e27892eca78301cc9c953b580e64ed29aad0e92a3a01cca72534f88d202ba995ce471c9215ca8bcc3f9265545d61d6835ea0471d243d7502180de4084008934f035e0cb40d5820b22f24ed402090e904ea4f04a9990231fda4d548ba53c1a042025c9e08a6aa69f4f040379179276a40849a790e8a78301bc8bc93b52042011c00890e9279607440d581af07f6541c9725355813e018c1619520a2f345e40379021002206bc0d583fb008e01049728557230b158c2455179a30a43a4810804722f24d3e04a8a6b2012463624b90e6a2f301bc8bc518580de4e4a8c0d3552a4545eea009522a2f34e4c8c2918d08ae4602810d3c1204209f4871502180de43a49e093932a5254ac04e811922f64d3c1389021092e45e29a7d39321d24d3ca99c497201154b69b3842aa69f46348119175269e18b4a78869310761954a9185ff2302121c8c7517b80de4e4ca968271204245ec8bc80652a631aa4315952f88761fcc40384aeaa5b4e4ca8d552b839e438aa94c06f2a3b547487455278c5610eaa78c06329e154963168250aa47180c32a546f8c8a4de2077c06305860944a3780eea78301bc8749393278243ac0e88c8101394aae955951fa90e5262640c36121d240248738119092e547c22590e528e6535c243832721e2414487783090d4e3202a90c0eb28de0932a8fc2752a354f0603793932a3e43ac0e8900921ce125c9e0551f80de54769c994e4a30b11442259184aa37402487390e100ca18e416187b18f624aaa9e0d00921da439c032862b0d524f02a8cc6a90d4e466aa8bc3f906ad5396876845121cd536e05f8028a997545431c82c30f6152c699e8310a9134cfca80547d8b4e4b92a3ac63b271d50d62c48202a807125c24a9026a79f03b4a3782508f631fdc3d88250a797462c2259182a78310ec3f98807096312c42d68546a69f1aa48c653418eea002a994c61928f94c2631b93cea5f715ec2d9412ba62204aa966c64b28694b160f692faa3ef18b4a0151cf8bfe5392156c65d0559469e8e791a690e7) (q (ReplayFast.packedGroup 6 0x4e2c6f38e85868e3a12b6cc5ff0ae207c42b3855f0ada07cc9b393a5046e4cac9d68e9f08b610a2b6bc45d2b563b1ab6acec308a63b62b69c63b28b95b46356863b0ae2157ca2e8490ad8b10a4b5cc7e5010d36d60f981ef059e04226b9c5710abe1242429c5710abe5b12356c6ad057e39446da802b2d721a6c4298d1b008e01146b28d731abe181c17493db2d9b4e943db48538d360aa417487b710864e9442982372d9a014c0238d26ad9b34c40228e44ad7315c42af96c51a8d36d61d983a90d5a0b4c16b82bf1ca200acb5c8d731b6a18249ed879f0f720ba4352869b1e1235d432095751d9a017cadb844f28ba3ac2b65c34728d9390e326832a9b6b00ac2b885670abe15b46b98d5f1caa1a6cb6582e90f6e1eec421844710a639140288db51bb6021402f96cc9bb707c40f781b5037a06dc7218ddb068e06a2356d6b90d5a37fab67c59d2d095b36195932aad97189432686411c8e393402f85ff08aa5622b64d4e7010d1ab635696b91c5e35cc34d82370f3e1ee4b5d81f303de04246c256c7ad7e044a356d6c707420ecc15c8e512d7238bc6b9855f0ace15c42b688730056357c68d860927b61e6c34986ad1ac24eee02e947e8d5b196c34d8d5f0c1200ac9ed93a5107a1e6c3bb8221002600541d083af2d9235c432082731ac65b2c6b28415277620d435685fb0c2635e4191830717d54eee31786311afa359c9dd8d6ead97358c6af83a1075e01446ac8321060a2fbab64c6270caa116c22a8d651ace35bc028939d26ea4dcc6ac8d5b09fe0cb4a5dc05b036e52eab63c55f0ae23944b62c04709215aee16382e8ad5b04c43a456a9858a18cc02e82e90f4e0942728d6b92d5935ce72896a91ae55ab6b5683a107660ae42b881f10752157c0f98491083a00a411582d32d7e5b0c48b8e512d7635ca728c2a505523942b61d6c3058e0b0c73956c38ae2159c2af856d1b1a5b0616293a6ad7f07cc0f78108ad7315c40f8855f03e65ae2b5ece5d0586364ab5dcd611aae357c16182a7122d5ae69d68490ad6f07cc0f78109057e55cab5ad413010d5ab62b8855f2d5a1242b59c3eb08015ab6b5685710abe123c0f981f1083a00a42fa85ef275a0ea4b5782832d625a8434756b1821e4d4ab57c5ef0bce195ab56c57103e2157c0f9822b0052107424856abaa9a209248bc1f103e6245c48a8028ad530a9c6af56a782ee083a411c58d07ba208ab52c25707020a1ab51c159070e078ab50c22d04560b42b4fc58f015602942b983a3040d5a762bd95e0ad374d440249666834706740d180288da70a5416b46cd8d9a1b4c2fd569987f616a40d2821aad2f17ac2ef86dead2b0fec0c88216ad2716a40c98218ad23127c3a98818ad1f16a40c9821aad1b0fec0d08216ad171e442db56898c3e4f2c219968781b20822b42c2132d071e442d9521d8b3a2e9a7d6d21d1f5a113c922568184ba0d6ab3fc091023559f61f18728ac7f1654b1f56678b2a599ab3dc25704fd58461cf839b04b25842b3cc621049159ae2ca966aacef096413f42d98702097413f42d585b20e9c16a567582a65312b29c3db2ca559ce12b835aace35444169566f8c2e0922b36c58925f959ae0a89666acd3034c9a8566787c64b2ab32c3e326a21204208566381a6080ab30c5a50a76172a670c6c30d8e3382816c0e920591ef63e387bcac9f161cb27565f87ea0b4ab2ec5790fc1596e261812cacb30fd49974a6b895629aab2bc3d70e5e1d92b1bd63710d55956398840e969312ac5a4565382a20802afcc12f2bf159461fa932cac9f1cbc9b446b7824e1adc262564d87a2102ab25c85925e9571e2c195c6ac93095c16956478c861a32b22c6210c3a1cb2b21c0d326c1590608392b4ac7f0f8c9b4563d87c60812b1dc12f099958e62d285ceac6f2034267563584c25122b19c095023954ce1f99532ac6321c4aed562f86fa101ab16c5af0faa2172b15c23d05ea0c82b14c4b50b0a172a060c0cd0181589e11e8320818303040145625847a09fab11c2f30649588625a80d50cf657cab0fc469091e122c408c61b08651f163e28810ac3b15a4247561b81aa04723e0c3c90f811f263e48794ac3314ec2e8560b87be582ab0bc4b50b95585625f812cac270984b08c0f705a1583e3c78810ac1b1f7c42f560b8b1256ea3e0c30d0f8221ac38f5609879e16043328720ac0f05441925605847a5804b01c7230569580611e8322abff0f4caea55fd897614b2afdc0d126a157e635d8324abef12d42e855f58b4a14ec2e655f3aa42123aaf8c15906490cfe36086c318f10b06160833eabdf01b408455ed81aa0ae2af5c57d0fc11e5e3cb84a0abd3169c97855e787ae5752ae5c3fd2b9557963248440abc702c433282b8abc304dc0fd55dfa5c21f822e9c5d3080d57762be86c10e3d576e36092f4abb3057c96555d7901a132a935c43724d557561fa840caba713642b955d18b1254eaae7c1790681571e2d295c6ab9b04fc0ff55cb81f251f2ae4c389081d571e29b85cc8e0f1c1c3a8886aab8b026c08955c383ca57063248444ab7f21ac3a8870cab7b0f243f0813710de1d540fd55bb81a2081a96ac3f306ee4b52adcc4eb0db942f612b82d09eeb16249af4f4b8b12081a7a4c07d27251d961f9837f08151196232876500d601a47a4476588ca3dd40338f4a88cb016c02e805f2179) (ReplayFast.packedGroup 6 0x34ba8dccd2b1a4e55947f7d2eb28fd353e6988fef04f234bc6a987231a96529431e86ff1a9d30a6264830918513fbe6a394a51a4e1894320863f1a5634d4162806b0676220697582508f3322043cc4c2d9d86113c7534953806200b46af4799816e11e40b88d711a823aac01687991c9a0cec30787a3088e254cadb958f00ba367c6da8e6c92a7113ca858ec68f33350430e8799271e18943228647237239b404387592d6e1a4c4288d9e910351d405b479983e607c49d6950b0f320c446a047998f32113c1888ec68f330c447554171816e1e644a9817108f2542c440845b08aa5bb2440cd35089a34c20b8c9530f3207c40f98e85275a05c468d8d271a720a9401b959b08a21e7c69a876b2b56394468e417187420ecc0f981f10f323a149d682b312a607bc22e84551db235ac7f790e91d7e0884152959b2b5651bc3cd87a3022e366428d84471102284404f80591bd605c414e49538f3207c40f98953185a4eb4742ce8508b611747514e859a72115c6984c2d92a61e640f981ef185a346c6a38d270d3e0a94acd879f0f725aec1748d1d057e047407f4c2d83e207cc22d845d08aa3a8c76c8d6b1fde3b8c8748ebf083a1a7c152959b0f3e1e8c3dc844705d20b14732822b273a00a46f5805114bf45ec6e149538f3202dc4a98c2d08b61154b7e8d3d1c5e297c23c869f1c8a364c152959b2d9a5aea69ec4791d3d30b64a98799016e346c6a38d270d3e0a94acd879f0f725aec68e8a5f1a6a113423c8d3092a71e641d981f1075207cc9d689531a8e34c434f844d1a6a34f452f8d1d05ae0b1c0f981f10452107c014804f1a3e07b458e8243185a04fc09b8c55156214e49c9495383e607c49d6822908b611546b28eb11d3e1a7c20f802912a6297e1d983a903e607bc08493850655254e0278dbb005a3ac41d981ed07520b5c6c9809f00b20b1c4a98b1d129e090c6168133026e1d043ad80848f3307c40f98d230f324eb4ac8802d2832297c742805f010e111c41f96feae0353aca668d92adff38bca758e1094bf506471183b3075207cc0f78a5f2722193416996fb8212044ab7ccda51b9a37d442d8121036e39cc0c3832d27153be677c94eb1d4d5b9602c805b1b3a4efc6c04e85805a07cc0f893ad03de3b3474f94eb0c0620f441f9367088e10ac0458087098e06d402e805b2dca39846f38dbf035206f474254198f3250646919591005a02dca85938f0c4a191c730805d2d6e021c6ca87590d26216ab76d50b1d3d506669187992b2200b40f981f1275a18ac02f80870eb24f84b7384ff2dda3a9c0f881ef29123ae438087611d0250646f156ed9a461e64ac8802d2df156460f981f1275a35bc6b296ed2b2235d2b76c0b70d3e5beaac8c0332a165be46b34799ab22348c05b87990d3e5bb46af8d750062542c6b396f92dfb11e46b256f980be021c3ad96f7a6ce5612b76c7990d3e348cb76970700be56cc6ff56edaa1638ba3ccd5911a46194405b96ed005a5bdcb83879905055bde315805f2b2a021c223883f2a4611e472256ed9ade357c30280312dee542c6ba86270caa539cb7e55919a4602dcac88d6f1ad61aa4b7655918ae2157c0f981f12e06348cb8497071bfe566cac897010f465be422386a92dfe3b8ab84c02d03e607bc315805f27fe56cc8749579092e39546c496b702120b3c72057078ca215c42b3855f0ada4cacad9959100ba016402d8ecd1cc236546f394e3068e0a22b82c57103e2157c0f99703a75a122ab80d5b32b22017402c8ef91cd236d46ce56ff805a022cac78087036a017402d96dd1bba36d46c056f9854a566cad9879f0f46016402d87b9088e0ba404582bf036a5b74b5f8d80addb5be4b7d8d5f0c0a00c4b7e8447107e195431386291aea5bb428c946eadfb022c04381b500b65bf2b7dd6f9083e07c40f982290c3a4eb40148d650056013c6ac96fb011645ec0da96fdadba356ab7dc75b088e4d9c41f8bab29d6548c6bc8d750c5218b432e8d7d1ac21ac4a0b56f983e207cc6b396f70c56017c9d68d6500665b26b649522adef357c6b3959580be5652b7ac08700be385a52fd35307660e841d483af05ae28f4b61864d27164dd49df851906b209ac1be82b314be0b7451556f380d647daa63c09f0936531ab78c643271d1ace28c86b2addf19149c756ed9afa3964ad9959100ba016478f8e7b1b6a36aab75d6eb0c8e190c73d56eb9e3e192c73956e9a84a0942b73c05f08795b960f881ed009e0592b71c04f02d55b8632e9416adbf0d2437956dd83e207bc28d81aaa88f07c40f985f7288d52d60f881f329695b6e1d983a903e607bc31d86412db30b4c08456d183e20ea41d781ef035606cc0e98356ab131e7404240b7816e38b28bdc05b036e0212728c09f0175214e2e3840c816f394405b88531a4535ce70b844d1c5102de05b8d5c8d5b017c0f981ef02120b3c6b086392d6d02de3568e5100565b446b9805f016e21046cf96bf057e0b3c736863904a25adc3d4844f274a3aac11b80531c99210602f86a50bfe11543159588816f017c20b82a90056027c420917b1d56014c0288e4d1b92088411b879b0f3e1e8c39e876b088e02dc0988084a2f7113c8bd48418d4a17fc22a862b1082563a6b9c02b2a160aa476386a52db21d6c3d487b705d20afc6b980511b7e5afc6ca94f1053a39840db81bd0c8e)))) (q (q (ReplayFast.packedGroup 6 0x5b3417440bd858a5364a3f40b7a6820502001c0b7000602f423c83b307420ea452382b3048208fc11e8675045209ec13b94b5288e17ec20f8407124607c40f9888d12c22644704809b06de22f2523c0b7000602f40f881f3148e08a430e804504da09ec1248029083e11e40f881f31612248c4464b0987660ea40878d8505a24b5c4918e03058630ea523c0b7017a11e47088003017a357401c8dff054a0cec3cf876b1ca2291a402c03f0c1e201419d4a47ad6236124a4c4071465251e7538ef3089a3b0a494c5e50bce00a2491cd731c2120169ae84288f77566c302954c857b114422b8e9e817b000c05e822b0f7502f615e8171057a02f4ad58e168fe715c42b3855f0ada359c152932a857b02f41d997051c3a000c05b83a905a20af440296c3108e248c01b82a5124e566c3cf87a30ed61fac49487f32d7924a67288d95008e1962493cd9f058639b2491ce4105863622423c65d294d201615e83a907660b4405e83a12e0a0acc40285ef122a0a949c88e46900b000c3ddd3df0f3b07c40f9841d008e00a215ec0bd0006359c15e8659a96a4e4215ec5710abe011c24540bd9c3a000c1d981f1075207cc05e82bd05a219646b08d57092e0b0c4a48a3f012e00a232cc3b3057a15c405e83a12e0a0acc70e80030abe122c1d483b305a219640f881f3008e52d401485f5128e1a54b61465983e207cc2258659008e52d401485f50d1e5b0c48a8949054a500a32cce451b26397415285f1892e0b0c5e942bd817a0e841d997050566387400180b70ae2157c6ae82bd091607c40f98047005217c449182a51bfd17c61d083af08a220447268ef309ce13a41528f0d1b920ca4185891a857b02dc30896db0cad05c61d983a9148d02f62b8855f083a122a001c3b3075207cc0f785f126fe000c75f80bd1dc605c41698e6502120b1408b8d99093628fa0b8c5f1000634e49bf8ebf00be0af46b581711a8207c40f9822b0f3a43a415282731d1220143dd8029083a3a8c22786588f77017c3dd8051089e3a8a402ce891b8646e4401d5892b451eee15280872b6e1d6c30793a51d46568c955479d8be205c49bf826f1a811ab631c93fe857b07c40f98953275a1e62001c0b702e217c49bf8d4103e207cc0018d1b0d5a349c9d68d3128ea34d4225803903e607bc6a386a1092a18c4a6394191a3a2014401810926ce211c15f82bd08511ab61d083b304620acc0018d1b054a02dc0b885f126fe350430886ad1a3e0c4469a81f103e6351c24a8927125253dc9ef46ad87420ecc11882b31a360a949bf8d3502e217c46a083a903e607bc09780bd1a8e1a8424a8a2d1a5e5b6408b40bd816e05c42f8937f28ea3502001c0b702e217c49bf8d410c2215c40f885670abe15b40f986ad08a61164b6a8d671d3e535c9d68dbf26560a9400180bd06223b3205ec1f303de1a84b5d82e929263652001c02d0f6e1eec3b493a5088e02ec05e8233000604dc04246ad8be205c49bf8d410f3a359c02f81f103e62c246af93ad0f323594043875b0eba4d9c4038429283217546ba93ff092e1ab46ab4b0980be02dc3088031010e1d744039419062235d23cec5f10ae2157c245938527a210741d083b304620acc2f881f103e61e74014811d10fd1e761d083b304620acc01685f126fe07b4028843114562c24603811728de36fc09c813f01161e74119546f805a07cc0f7805f2af256dc04385d50eb64e9411981092d6e04fc6db8dcd04ae538a9e8c5f102e24dfc6a080b70ae2159c2af856d28de4cac308957927a151be2f89704a8331a8424a84aea70b0a942f880b702e24dfc6a08611270a55e4b8293d1862239529c2c2a50ae207c42af81f32e06391a6a0c57103e2157c0f98d711a820a949e84d419ae2350476e8ec70ae207c42af81f3270a4f46b818e4ca73b1f94213538580be114c01681f303de55e404395b71e121d6c2ea87691ca2367cb5b8109059e39b29bfc171273e38a2697cd1f07420ebc1398d2f06420c145f55329810e504ca3f52ab80a2370a8dccdc3037a3a22292c05d0a4a51fa2f8c1710be238a26a7c1f103da013c18b81d902c517c605b83b3074218442f882b30cae08fca5a4a659ac239cc73094c71b19291e16996be8f3300b40198d648be31e6405b861107660ea42f894a105a528ee708844f1c2d214e1d083a9080d17c63cc80b708f217c43088a3b2d8e5afc1d083a91a9e28f4a5683a1075230b442984b694775afc0898a33947628cc51482df14c928ce16e82e1146528ee5128a3b148d353eb618273080d352e9bf867c94770b8c51d4c3b97a231241718c3a8d7f18c49ff46598c1e56da2f8c7991a8e346c1d983a90be234ac16986332d7e347404f80632556126c9cf8d348be31e6405b86111a36353c33e865903e607c42fa85f300521afc6988d4b03e607c405b86110cfa17d42f980290be209bc02a8d532652058436d4d4b80725afc1378d1d1a4e027c152860f185355949e880ba8d7f34c46a383b3075230a435f8d1d05ae0b1c8dc46bfaaea34d4318827304de34bc6a5860b007210541d083af1a4e0c8c11082a5060e55945f6879b0f4620d43f586bf085946e66a583a1075e09bc1398d271a5e0c8c1528307179530a66988d4b0c16351c1d983a10752157c1d7856d1a560b4c16296bf1a3a018c8dc804f04f2347c27d83251852) (q (ReplayFast.packedGroup 6 0x3afa3b7c481090e3a8a12cc4871b2503b60869352810338b40018057124e020403b82591db203b46b08e611ce600b4abc80871cca111c41f8479180d03b6001808100ee096471689271db21dbc03a80570c5a20dc3cc802d005e359c6ad80ed1aea3564b7994150c02358ca558d78906f000c02b80870eb21a4ca9282c50006015c043875b07660ea403b82d3010638b40f78105023a11e4ad48eb08edf000c02b8d711cda3c24016932884b3249c7168ed9010238b432e800300ea01dc49380570ede09646b38e611bce00b404387590d265494a3882bf2c8e3b4a12cc00300ae249c040807700ea38b432e82590ede20dcb7880ec906f00b4043875b0eb21a4c9f088371bba502ca9248379c5a19743b088372a4a0afcb2395a908f23ae241bc67f1c5a5bac9c7476f9d8e35c47368def005a18e441b80871e221d649e7964684b338b432e8003010201d403b89270ede20e412c8ec71cda37bc41b96471e21096649380810ede000c02b800d04b21ebc223808701161e64016802f036a35644468d6e84b3249c040876f107238b432e800300ea01dca28964704b239846f394711da50966001808100ea01dc02b82590d5239946f588371dd520e6001807700ae0afc07b88391d8e39844a995249073000c02b88391ae239b401686392ae520e6001805710721aa453649538006015c3d78447010e00b46ae48399ad6399401696b52a491dbe6b98edd08aa3afa12cce2d01da00b412c8dc91cda37bc41b8f1084b3189422a9595010e1d6422393e1107e1954a91860104b237746f593091bf5096631287611cb239ec77f8eb91e4a50542738e9906325a5a076cd711ab635846be8455106d0206493800300ae38b40408ec71b2a359c04f8e852b1e1d64349876f29e2398412c80ed057e0b1c766843b8c8e514212ccd951ace38b4742958f0eb21a4ca788e61291a359c6ca8e2d1d9a291c75f825908b634f212cce2d2b1e111c41f94eb1a7902067168259124e000c02b895308aa18ac040843b005a021c9ff875b0eb2111c9b393e1107e355c41c89611b4a11e4b80483980ae01ec6c087611b5618ac716861d003a19fc32e8839282e5534ab74d57800601ec7168497093620e4a468df4907318ac02b843d09fe006c3b095851aae092cb758e2d1d463b8c775865d10723b9c38194cf1d11355e12596eb1c5a11e49c78eb0887718ac22a8e2d1aae53dc3ad875926ce4f8421d84971ad611e43cc95851ac9020622a8e2d01021e640168d571ac2336423c8d6a81030ea41d982d10106000c040862b08aa015c71685710ace157c2b681ef010e1d6434993e1087a13fc6cf8d8d28fe52649d3832d035a36446d5864328a1364604387590d2602346ce81d31b21367e22a800300ae021c3ac869307520ecc168845529e2041c53249538006015c7168d711b3e00b46e480870eb21a4c4a98def00f639b4428c63910a1254e6cf8d710006249c041816f12a60202723c2bf28a1254e7168dc9298e3c243238771a71e38b212cc9270006015c71683b30752254c76c80870eb64e94723877104b20b42723cec70fe6209472347718006020c141825f00ae254c71689271db2021c3ac93e10ee239346c495952b661a7c6ba4e4da8a238b23b8c00301060a0c12f807b00ae254c71689271db2021c3ac93e10eb64e9400d8e4d1ae2367c6f7833b2b6e531c3b08eab0c1a3c2478887711e193b6676c84551b9337242298edc9db33b1c742c45d08b634f475f4dc988aa113c23c8eaa9b133624a668e549a9f126c9ff49278006020c03f82830752000c03c83b300fe0b4403e8057010638b41438e85294e11e44938d4f1b4a367c6c690e31b25353ea7b8759088e1a4c41f8c0710b656047844c079cda39cca758e5c924f38b423c87991db2249c22d8c071cba378c6a7885b1b761ebc223917a924f3b643cc8d711bde39b44938dc89db3367c22d8d929d0b020c001807f050e0ea403c83b305a201f402b800d022e4e147428d9f08ba3662742c0831c5a547422e8e851bd635ac73288111db200b404f82c309d203ac6e1875922f554766b88def1cda249c0168dc9813e03ac77987591a9e45ec6e4538580f201f403f80572a3a35c46f78d9f1cda249c9c2551d80ae01fc03e807926fe5474b618a3ca6ff36646f58d6b1cca53dc016809f05864dfaa8ec01b1c5a197430e801d0c8a17ec03c807d00fe015c354951d1b1a36046ab862d005a021c3ac84470d2620fca3886551b56553630086b11b51547603f94f70eb21a4ca788e02a9ef563c6ae54e3a6ee1c82a53c65d29271914347548d8c8e4e3aa37c0511119511e0cc81e0a8334d4ca03c10b0005500e0068041000524a60f881f312514f460f881f30be617d401453cf857e4f3a3d0c60d06161e829e7c69304a14e16016958f013e4dfe0758758a6830b0c0dd8331053a504c12652aba5d64f6a8dcc04901bd3b0e0f881f3045601fc0144ea7a80e4f6a0bdc2c90c6612649e740eb84461dbc3498251049a03ac2ed817b0e79382629d84409ae7114cb6b4d5faa3a10a26a0c5ff0ca934be03b81089a4f3a14b648ea29a3f3b8ca3f8e649a3b16041e787209a374f1461dd2df0801301e22d8ea696132584523c499092e3b324c8c5810e4125862b885670abe15b46cc93a7092a3652446c1f103da523233ad59b0483) (ReplayFast.packedGroup 6 0x5c4020876f010105c67168611296a195a040cd351a72351c6988d2b08961ec2015ce2d0102528c716808128ea38b401581710d621afc17582c5084d1afe730844f08a6397423c8e648d6330b423c96d4884f38b4015817105d60ecc1d482d30102020c21386b1090e535c0018057095e045c03a875d0f5e111c35f802d005e35623aed47f1a3e114c73046bf8d7e114c6df917b1bcd1afe52f8dea895f07bc0828a3f1612258424d8ebe884f38b4015817108f228ea175cecd089e114c75884791dc509a6162895682e338b41348080805738b40408611295a38b4040802b0d7e05c4175800300ae021c3ac8693084e01dc730947f28ea3b32213c56702e2157c2b8856d1c5a020401584791d3e0bac6b386bf0006015c043875b274a0cec99587590d2620dc766947f04de3982015c1711c2e1d740158e2d083e3b0c2438427095e254c708841f1d8607cc0f8802904521ddc01980870eb21a4ca3f95ab0ee112be20f802b1d8612bc02e80591b1912be1d4841f00563b0c1d982d103e607c4213802904524f443ae80811c5a121c31f868f095d109e3ae80811c5a121c20f802b1d860ecc1d4805700fa01e416887992d8612bc1588279111a00cc043875b0eb24d9c34984270852201c26385d527da094473f488d9bc639747588e810c665052403c0330852175430582511ced1e6631f9450895f1dc42578ea31a3e00ccb5a47719caa1dc475844af8d421ddca3f87ab0f5e201c22384af010e12640198d928eef390472e877180625ae4abd475d82e200ac001875d00ae007475f8ec300fa01e49bf475da7be0204a6a800300ae05c40408e2d1ace51d401680870eb21d74349880700ae3b34350947f095e398403b8b0882e302040b8802d005e1dc43cc8d5929ae35ba3b8ce2d111a05c235fc47909021e620b8ce2d0eee12043b8877700be10d401580810d7e09bc0b880870eb24f846c4892712c22c24a668ee2924f017c043875b26ce38b49ff8631090e55ec758417184de08ac0f881f300ee00a420e817100be021c3ad93671d4655ec87446bf80be021c3ac86930d7d1dc6040863b0ee1216e00e9422906f18ec32e83b307524f5c31d865d27aa000a3bbce2d010251d402f80870eb21a4c3088777294210d453296c310111dde02f80870eb21a4c00180770d7f38bca3f8e028d6710a49ae93da805738b404094a3005505c671780ed892a1afa015c6b301da38b40409475001a000c0268e5d1cc2113c0158e7302e218c46a78d8c8d6703b471680810d661dbca3a824b005600340b887771b2a36643d88da48eef017412580870eb21a4c9f0947f1a3e5454766476f801a120400146b3801a000c02684810d631ac422784591d7d1ac674f84531d4518a6307956286930d244fa813914090d2609f813b13e109a631f94a481db00349cf80819c5a02040768e2908ba116c3b742598452012c01440ed81da38a20bfc49727fd03b60408e2d02fe03b4019876e81db02040bf80ed0ede38b2076c17f106e0204716826901da015c03c84810c523992076c26902fe20dc0408e2d04b203b4732805d069103b61d983a9294e03b416843498c5a0d22314cd992d6a216a1a4ce2d07660ea4a5396b705a109661348603084a05fc12c808085d71204716425985d65b0c12c8059010e1d642238693107e549460342599b1a096402e91f685d7020c070935304b20434313869f1cca01746934269906e107c76180810092012c3018d3d00fe05fc17587590d261ddca85807f083e3b0c025804901060ecc1d4826905ae4dcc14483470c9a5b9403f94eb2df213fc9ba426981c209a2175c41f1d86012402586031a7a193403f808700b25b946da8269a9d609662b885670abe15b49d380ed1dc505fe41b8081124e0964006804d0092012c52386a90d6236d46ab86031a7a53aca918e551b9a18a40bf8f1f1d260d2413482bf0d661f9c3f687b90ec61d34175808b04720ffc0da93a08d6753ac5d58f1b0d663be269ec00d107a20fc9b393a5088e10ac043808b00b606d469e8dad2dba371269ecd3d1bb5355e0f78e451b76181475886270caa20f441f93a5088e4f34045917b1d0206d4b658de28d631aa4026804b0092107c7168d571c8a36ec6c9860500b2021c3ad8447274a20fc11c8655061618a43138eb51d721ac47584d578d524f4c0f787ed26ce1d8c41e80870116548c02c805b036a18a46c08dab06a651b269ec13b04711ac632e86b10c32505a523c259001a249c41b8a47010e022c02e805b036a3774b6e8e68948f020412c804b009201340098927106e111c41f8a471a7a111c41f875b26ce107c7168e5d180e36dc354865d0c8a2eaca918e770c52186473d86b10bf534f6223883f2b5d291e7228e410c061aa4316865484b3249c41b841f010238b40f881f31d86121c5238d3d010e1d6c3ac93670d264f4c7228e5d0452216c014807904b134f60f881f300ae017401482291c81291e0408927106e107c7618a471c5a121c3ad844726ce20fc9e995af1cb9291e043895380ba380a493c837083e02040418e2d005600cc018802f1d86121c7228dbb0c3a0ac41248317050d20de0408e2d106e223601984871c2120de4468e2d106e017c043875b26ce56143b7488d911a1d6cb7a488da6ce22349e98e10911b121c71648398d52565241bce2d0902))) (q (ReplayFast.packedGroup 6 0x51660068164a8ab0b5c169807728613a4e1218e92a8a30f7436a858d0e59508e2c584910ad213eaa0cc3d1284d505e14a80c7269d505630b8613064d217e30c867c8f971f2c42f540f8c3a19f2106c7470419501e2f4867ca80706840cd80289bb71c546ed53ab8b164eaaa00c00d020539862c983db1cc14ffe37495ce9d3f130c2b9415b87b6056c74f53df8f2a379e3c181c09aeb35641ed81ed0b2654fc4108d751bce36626dbc2f31b6d4f560979666a7a70f34aee53d18b221cb29e7c61d26993a660aa8e98a77316a410f53a7a5fe4bd29d0c57f027213529c2c1391dcd4dfe2d481a5043d4dd61fb932ca6a71ce441153418f121002995c6e90972141e2d08506a6531ce49b4530d8afe4c32744c3c11d1147ee39c91faa62715fc1e0930d827207ea984c06d00e20b42982c1952c6947f61ec83a5074e5814207430f8e260f6418782b50abe0c6439651fb87b2201a8c0c139261d45ee2f685f30d15438e00a802702c942f62b180c5015d3c961e793029e3f0e0cb2a4f1b889a3e6a788c2f306a93b1e1e78ec69cf70f3c2c08e7a9e1b086c03a92e49e131b641914eff875a0aca77cc04101393bae31e86f29dcf0f3c981878f2c613b8e26285729dbb1a1467a4ed980de06ba736c3cf1cd93b4e1fa92d69d9b05bc10d4da58b1e36920afc58f02bd3b1e98192f5025e37aa761c3c30e3d3afe39a911a9d731be471f4eb5820e45b2758c159064d3aae11e82b69d470deca23416da62205b274fc24306413a6612183269d2705541904e898afe07f2440c06711013a160e9821a9d0315642b48490841b1e4c1064e7f845e37ba73dc72126762232739c3a5064139b6970873f07b21604603888d0e420eb4af14e698aea4bf22ebc18f0bad39960c496149cbb07c417a93049bf716041e78e5d03f503f607e8dfa9cc3056cb434e5da6764bd272cc14902b600a272ac6d9064d39361f58375187626a2722d2df04252e0e1f483eb170539060d1821a9c5f0124a684de3875a0e7c1d98de29c070eb41cf83229bf703ec0144df5828a00a24eec21b262606ba496c6c122e124ae495892d0bf5276e4ed89dd0bf537be17a80289bd71aec1944de7829200a26f1d327297e0ee26eed2e1124d376e17b83b88def178c2ef86f69b3f367c194430f87b20c3a6e6cc3b278d372603a81028533007c0d740a981520a62187c2b5061e0ee20afc15f041130b62c78c2c9b8b1f7c2004dc38b42084a6dfc3eb042536ee0ba820c9b6f0fec1dc4d5987b635626dac1850b4208426d6c3d9047a254c1944dab8ad212226d2c3d902be03741044d9f875a0aea6cec15107b608226ccc3db2595365614782b49b2700ecad04d318b2234c20bdc06302f5364602e93409a8318b46a04d8d83da5a7a6c4c5872c41361622894809b0318acab74d7d88ae4602249c457092535e6228952a9aeb003ca2c46bf8b324c32306c60d0d7d0b6604982d89ae703dcb3f4d718b425a9a6b7c02f22f535ae1ed96069acf0f1caf04d6587b258026b1c03f2a8935860319494851b0894146488d879e22326aec03f2af520260358808975700f45d5433780de0cda6adc3df2b7535662c795d89aaf14749dc4761883e517a034c0690ec1353e1fb947c9a8f47f437e870123f520860f688208fe70f5410243138c3a1fca092c313024934f61eb964e9a731654b3e4d3580a65152698c71308f211aca0793689a570fdcb474d278b4e14f42e64d1f8af60f1c2d988012d3930b69658207014a4e0a603c3cf0b021cfc97081fb2bf24bd2584c57d02720f3c0fd4a6587ba056436a832494bf095ca244a47891212342b480b109f604bc0fb4a3d8b265a2251dc0d32ce928662cc92fa940b12ac2db45078a0e08424d5c3db040902de04f8035016d26a62d08177042125861fc90bc92a70eb41ce823d0569249e1e195dc911b16040fe48378b26081a403c67b08211fce02582b10491120e23884830ae51a1e32d86868d6b167c25c96910a09049609286b48f330174a924777807e183c215477180de048c0e481ae84b307c40f982588edf146437a475d8e46171c39846bf861608e2358d48f27211966a7f8250895f01d408443af871209fa1d4c06d280d00ae0158e2285d7183c257402b85d600ac03994030cb10af60ba8dd4810302740ed8280805700ac69186b11c5a500c04083a90006121c15e8e171c3a0ebc24b94191b090ebe0f881f3135226ac01442bd857a3afc2268ea287530204a0186b11c5a0ecc1d083a9075e07bc038806d05a21d747308ebf1b2a53c416186a90f561afc3dc82bd05d2186ca3993ef090e0a6c3f984e9049209dc192475d80da36143588081075201c41d9806d05a201bc02b81ef0d7e105c716844d08a23a8c7328deb0c364fbc243822329e213a46b587a92802370a35fc0910d67286451e4081810238b41d983a908f21204001807100da0b44359806d1b091ace03889231c060b0c0488a3c8d63020471444af807e1aca213c63900d61a4cb7440819c5a1844a508e2d0c220c441d983a905a60204175806d2d86109c257809107660e84512827b056512be1d083a90536024413e8948884f38b404082eb0902121c0368091084e15c42b3855f0ada39cc7588ee31d9a55ac9d34427ad860ecc1d482d3095d0bae0158d2282e300fc30793da810300ac7168003090e) (q (ReplayFast.packedGroup 6 0x1ac32c53db854e4f6ab66c06305861962176c2a702e25b3417657a38b82561abd0c3d5040154a62c5952909f519663168658869b0eb41a6579f8272379c986579d879a19aca71579b8b3a15e4b80579986d6528abcbc5a707ee086abcac175278e0d949ef423b8c1e08ea3d3c7a724b55e4e6b08e512f231dac3d5578f865a52629eed3dd01091e9e7e1844f24650b9e03582c528fe1e9c173578d81a61232bc5c06d01395e260168086af0f00c4043578580ba021aa0fc639283d5e0e1839222a0eb43a48f9830b20e95e062c58490aeff53ec1aa564f87aa593abbec5a52bf95dee2b085c8aef3162c279423b847610b2bbbd0e9252a0c1c8fa545980325162bbac0d5056d4d769ae842c88170f44b9a840a9c830fdc720577382ea0fbcb4157718e5e1ca2971c5830a6e4b8a6cfc3d9047a367abb7c5810b5e4d8c97a576d87ae1cbc206576b870a5952af8c2f306f657c2bb4c8591d855d9e1e99532aecb10043a185b690bb15ec507481b90362172bb1c5ad0e715d868a0912f2ebf18fc220575d8cee1b44396575b877a53423cbc0e90f2d5d662d697578e72201ab1bd5eb0d9258dabaac3c703f536de1e08db6842b0fbc10a54cd8702533274cc3871d3139960a38e649a4f160c693460d80761832b4ec3c72d395d4e1d9802b0cca0e8415c5751806243a2051c06b014503ae03080eaac0b0f64b0254e38af2538aba1c3c12e850bf60f882fcae9f0fa41f38c38ae9b3e3422b8fb8ae970c8c9e58320ae93472c81582c520855d1e1e6871eae8b0f2c0fe4db7879636daba1d34103f9553e0a2954eae8316742cc8bbca88b167451153e587d626a203dc07b28894b6e603888d075a4b6a509c3eb27c91b3e3678a12ae7f20a42da573d80fa4de2b9dc017001a037a3c8c7910b695c8eb908f8d2e463ee2b9cc3cb03f55cde1ee872cae6b0e941cd8322ae67049c0b2572784525c9ab98c5950e592d3e2bc857b169d36de1e78c0282bf0f6c0af40a9815236da64cc4bf193112f617b84bcae5f116c90d4db783de36dab96ce5925955cae3798534ae530f040fe5721ae4248a42279250ae4f08b415a5725ae423e34b91c44d1f395c8622a845b24195c7e332802aaa9f130caa7571d83323c42b8dc3830e695c662bc857719895c5611497148eaf16743ab820e8487090c02a55d3819e00a264cc2f51931553e17a954e948706b409646cf947236d452144bd8d9e12f2271c4e32ba55c5e40584ca96b315e42bd857716b137d60248df4ae2b08ac13f5713a48649cc22a8faaa6db07540e7936c8f231e4410856838b3a5a0c1084e4587d63912b88c5990b655c3e2f584c4ae1b01d403b8f109bdf4c9c6f783b8ae1701cc08d5709858e0b0c88151cb858e0b0c8e557078bd6177c36c4f09845208bc784483781a620da784c5f90bce3c22b82c92707861ecab81c59d07d65c062da879104255bfe61d8212ad0b16741f59684adfb166428156f986da2952b7acbcf079a311214cc01705315bce2c78d5aade30064006816a842b16840c28214addb17dc2f286deadd70fac5e147bd8f7a0c32b74c37f081d58862c693c30e5126461e7873f25c222344c880b12c414d5e3639356adcb05dc9ef89a884c30654130835aadbb18449a656dba6ba18a2681c6210db532166428d03191532163618c84ac9f163c10340ffac9e03fc2fd56d980ea06aab6bc61d04915b5669a82490c3a12220a7c0d7029e0802a00c00f28015b2e0e7821a90b7003c006810081ff216c01180fead93195c14056c7870e090c04c827e8f930fbc3e455cd878e15fcae656bd8b26053cb5e54cd83165332b26c3832c995b0e0cb806d03c939062d48e40990b1b04642471d8cd61c72b5fc3bd06195af606c8202ad6f0f0c39056b589764dea9f5c64927d55ac64098504ad4f04ec987569f87de32ba9aac3d526a91c76361871cad23020c0e25437801e007c0b4465da69a1974a1b55af897656bab44c26b05655a1e1f083b8a6670f1c99942c185821f32b3fc6c322e159f609f9060a6af0f1c9ab94acac9f008400d80feac6b1ba4384434186ca0d02b18d37b289613dab17c58b0ae611cc27d4d038d8e340ab10c665056d581e99c87d8ac03095c1fc9348abf312dc8a555e3ad1e1bd2af0d2850e064a5217ec71505fa0ee2aecc5ef0bea1a2aae7c3d32ad51f06364857d02761f02adec7312bfd56ee1f9962e900f0f8440355af8a7213daad4d4ad267657aaad1c36f2682359aad0c22904560a02a92d52518c14d5e09f9356ab2308fc06d82b6a65f0fdc997558f85f20d62ac0c3f72af70f4c20655798b0256f2811c417204555be0bb81c0aad70fd4b1755638dea193aaa6c3f306fa10222eec6bd0d8a1772aa2c13f0d8e0c32a95c63f0bf5549676e8d14aa3b1a14250537f87f64dfaa8ac25722f1408e0359023101153fe4b083ad14bd379e6f3878aa9ef18dc1285333a6661f64a68c3710801533e1b18caea6070f3c98154cd85f2297a3a5c133027a1d2a6a5c6191a95531e13082d0869b0d3416854bf8f1e21c43f053038e7e4b84981830925e952b61e3857f027e07eaa55c7d929470f9c2005339879e160439f92e1267136d61f78db4a92b177c36d5339911a4ce4390548d8e7e07ea3e4c1850b420d043e48210a903184c36d5357a6ae0c32a36c04b00920c82a2fc6e91a19) (ReplayFast.packedGroup 6 0x35a4a38810d014a37246f451a7aa023b5c316805d28fe193c41d883f088e5e24795864327c2094ca0f847b0dd235fa795c47b1aed193e02e947f2a023b5c6c782791e46193c3218f2aa1e3340c78e464f9e460174a3f95011e5619143274f2b88f23c5a791c6a51a81193ea808799057e041c3274f05862e34d2778c717076a0eac3228eebab564f5a05ec69b01793b5e6c782791c5537e623d8479057137b638a86f10de613fc1968e869b1f363c04682869b1f37b4745808d07560ec474e863d0c760d5c6c783a30756360c2048c9f06d632e26c7c3b107560d5c11486171d2e363cac58ed71bf23b5276bc4531b060ed41d183b11e0a3bc4a6b84e708f211ec19282b91a693a7630b86569d0f547ca0f4ded9d0e3a2c0468d430c2e195c69683b507560ec431e863b06ae35441698ded1a913a5e38b8715083e54aa706c6230e2a1c4c7064e9589ce562a748c63f050d3a3638986fd2f663a5c27397069d17360c74e4e87811a19441434e5f8dfe3c3c77a8e0d89ce1b626fec45b2b2537e61da83ab05a6398c7678ded866637461628c389b1f360c76b8ebd089e35526c1c3a307562eae38984070e650c2638a8eea811b09b413b808d17560c246c795c11b05370675484571db5360e6c183b107560d542b2856b0a5a1bd26c1c04507460ec4a848dc10c46562ca3984e9064a09246c18ded1d0d360ea848dc109d251ccbd883b107560d541da83a308a21bd427f8dd11d223a2c3328d829ba31c0c73c8dd128ce37e26e0d7b107620eac1aa8dc1089a379472f8e830e2a1c4c38186f30dea3adc2ef84ff0db2519c2758dbc9b835ec41d883ab06aa1c543898e871cc637a437a84ff28ce370438186f31da2177c27586d89bdb1c0c7684d8f975609dc70687011c751dc629d93c086130c242218277061211246f68baa861309b413b808d1756389c02287711b1e562c9ec851d09d20c226c7ce15089a386a3b8c04507560ec46c783570ee237b40e893d9035a0c246fe8e5b9cb6114422b8ea09cb73b042268ea49bfb15941d5810f25c90c2602283b507460ec43119473064a092406a82b90cca11e418484511dda1c04748430987460ec419283ab06ae3a1c7318ed51b823b44760833306121aa46374dedaf563a326c7cd8f1c4d36e6762844d1d51363e70d8715089a1144378804503a20e8c1d885df0c86151c2a28d8f234e399c7728ea50d3e51cc27480bd064a0a6c1244d8f808a12d49ec4d8388f60ae25d5c27b1c55023613b826d04f60eac1d897af0d262eac7478e6f1b0637c40468ec91b1e542478983571e564efa046cbab04f65ebc349826d1cde4f8403588092932507ca3f82bf065a023427f94831e15363e13d8bab1de9360e38b80672abe0cc4a3f8625049a50947854babaf5e4f84349827704da1c5c1d583b117560d546dc862d1b06363c6f64de18c920caa6c1d4f10c5a396c6f08d831d2a37f41999499049e37a416295ab1bed3a56a848de900d62024a0f947f057e13fca418df69cb718b438b8d8f80ce557ca38825128fe3a5474d82bf2c8d2eae13682771e4620f49b38d8f0c4a18b45d597b09b1f5ebc34987151b1e36e4129832d011a396c32485290df5396e9f0869328fe094c1968251057e1bd438b84ff087a5eb2046c2771c1a5ebc349808d1c7536e61368e0697570ec41d5826d04ee11241ab841f008a1c5c38a855d0ad608a4a8085fb1cbe18841228e79175636e43b881c90246146c8784d8f9b1e112472d57adac8e3b3a72dc26d2f69363e13682771b1e396cbd6806b0e023b52bdace1b00d6381a72dce8700d6396a8d3ce6700d63b026c7c26d04ee469c6c754938d76199438d51a7aaba469caae94932f663a6aa49d55d06663c026c7c3b1075609b413b83572f5e1a4c38b83b52f6a0b446198d8f29e20b14a498da69b1f1c5c6c782c7292639d2bdac3b1075609b413b8357076a5ed461995ab05a55ed61368717057e5ed473e82c529263c82bdac2772aba5ece3808e8caf5f09ec136827710763c8c71557a98bbe1bc2a80c7170e2a08a420e86230bf53cae7378333076a0eac32282d31e160b146194f238e2e15bc1db85650aba08a4791841f1e56188c9f597a89e571c5c7958e8329d6508474a4f2b883e1c5c2b78715076e15942ae82291e564fac2fd86452a02548e3808ebaaa0353ac3808f20a39f3c5ca758eae9e5718743108f2b0c5a1c0c73c4f2ba39e1c0c78c4f238e2e3c8cbd797b1020e0afcbd98f2b26965eb2795c703239e3cac7658ea11da2548c3548ec51dae1d747604f2b8e2a20243d787f5283e13fc79587012a023aea795c703239e180c6c087012912459c7808eed1e561d7479357b38e263a1c74186031b023a2c74e86910e615ec6315862d1cc55ebe38b87150452107431185fb0c865ea2bd6c7011cf95ea6bd48e8d1d3651cc37e8e96af531c0cbd497ab8e023c02bd4d4730e023c9a791c3b507560b4c7918e871d9e53ac3818ea11da251cc7624f238c565ea474a91cf0e063c5c78e8f231d6651cc77d4f238c06360477d8ee50eba3c8abd4c62b0d3e53ac32a85ff0c025ea46af8e5f1d5e1ec47548ebd0eba3a92bd4c69f2f520b146244e919d2211e474557a99cf251cc73557a79d923ab42278d429abf180c3008eb68967181c6af84b2af4b18e46b092eb02e15dc61eb97708cb3))))) (q (q (q (ReplayFast.packedGroup 6 0x37e634993e1231a094a6fbc05f00623a9a6f8c6050ca937b601881bb011119b63048843274a19b411a871906021b6a6f2c3d52ba9374e2d385cc9b9f1b54af84dcb879a19ac2bc87209b930f546164dc7abd2578a690c6071a4136f68a6913f08a244c26d7c60927b5369e8858d8f8e0644e26bfc5830b9535ee207840707ae1cc26bbc6051b0135a62c397708f670f3c3d98d1c9abf017405e4d578c5a1aa46d347e58fca5e126aac05d2ae5354601c95849a9b1bf477683171db5350638b942a9a6f1c5c1da83ab0d16041c32382d09a67019424b95269a4300e421447f780be00bc0de80888c971c5432596de8fdf33743428cea8edf1dbc229844f1d491dbe69d844b1a651d8e2298e1e8df7171c38987308c9f4fdc69d84551d81190e24b8a3e8c631a841628495189d18862ae848a876f088c8114245858e2f62046c24528f6386c1db808d048a09ac6c18d54876f10d4122826b04de02341d183b1076e188422997a72b163bd476f84e709d20c946e44621848a09bc1db87170e2a188431286350c623c4c78586f304ae1a52310c24504de09ac1db8e8f00be193c31086231e1e3ab437f80331e263bd432184ff0a3a5b9c3f78df08c9f0914137826b076e3a3c02f84350e2a15942b5864f1d5a00cc37d8f0f0dfe3c4c32184ff2dce1fdc3b18089259a14740dd8df08df700cc122826f04d63a3c38a87131a061b6418f84c71b9606f49ce80888c9f0914137826b1d1e1c5438995010c96397c78943b7848a0edca80864b0c9e1c0c3808f011c1a3c9a327c245076e5404325826b1d1a3a6a1dbc24504d63a2c1db824504d6193c37d8d831e511bee02f82450e2a1c4c31086fb063e1dbc6fe875b26ce1b642638df68edf06f40dd8dc71b5e355c3808dd28df71c543898d028c9f0edc75b864f036a06f40dd8ea91b7a379427593988c9f115431586fb0c9e5b9a37dc7f70ec6022a327c4ff048a11543278de52a461c5432583530df5193e27f871500d253a475d43b7848a09ac1db87031d050ede122826b076e1154ad346438e2a53a21dbc4550c561c543f193e12dce1bf438184ff29d23a6a18bc7150c850c4e37e8e78848b381c189883b0d2602346c782451dae193c6a686fd1aa234fc18b832d069651a469043178e2a1dbc99a8d372a923522189c08d1b1e091476b862d0e2e15bc1db85650aba1c4c11483131a66107431183170c9e353430086fd0caa354469f8d5527d64fdc69d85c72e36372218bc6a90d4a34ec23c8d44862702346c782451dae0c4c6a68d3f0e2a1bf46a88d55062e113469b86438c92146437843178e2a1c4ca758d490e660df499a43138c9e363a122cd8f0c9e3b5c122869310760c5c22a8d411e461ebc223805d2f121c5c3898d5f06261bf46bd8dcf1e310c4e76b82450d2620ec18b845500ba363c6a091f71e461ebc22397890fea507c27f8d691afe1bd43218379239e0c4c6bb4d7f8e2e1c4c8b38d7f1b9f0ac4a074d698e2e1a2c6f68f209a83363c76b82450f5e111c349883b062e115432787f5283e13fc02e97891e463b5c6a08ed71b1e0de479586f50c021bf46c0916708f23bb26a0cdc91a8236043008d7b06263c626a0cee1062635b218bc2450d2620ec76b862d1b1e1c5438983171a8237e46b48623083a08a46e786011df935066a08df99d52116ca758f231df63b14b778ef69bef180c22d94a89a831c543898d6908f20ed41d1855d0ad6562c23d84f705723c1218bc2450d2620ec3d784471dae18b46c782290c9e0c5c20e86232a0235046e784791bee37e477886431c6537e635283b507560b4c6fc82c518c937de38b856f076e15942ae8f191d964fac6f4c6fd22cd350602e85ff0c02350478c845d2f1237a26e7cdcf08ba56b26e7c7170ade0edc2b2855d1d823ba49f593f8862f363c32782450d2620ec3d493671dae357c18b8dcf08ba116c7524dcf8c5a1954ad386a91d490c5e6c7864f048a1ebc22387a926ce017476b8d5f062e116ca548dfd098e06d42a485c71c7d0c5e3898ea11d6e1bf475e8ebb0b8e1dbc1be8734848b017476b8d8f062e117422d84550c9e373c1228eb31d4251fc6fb4eb3883a18b402e8253065a1c54114947f1bf23bc499a8e339da21bf476a4df98e2e15bc1db85650aba3c7476793eb0dfa3c826e7d4f128fe373c6e48ea11bef3bc47594dc99b9234d26e7cee51d8256ac6cd4dc9876a0e8c6fc4d418bfe180478c84791dd10c5e6c787150e2635a47198d8f1dae0c5c02e8d41107e111ca3f862d04a60cb437e8dcf00665e126a0cd5f00ba51fc3168253065a1e6415f86551b921bf46e780330f320b84bc2875b26ce3504a544dcf8e2a3aec99a8eb29b93041c78e4d418e261b1c3608cd707063242327c7150e2635a218bc05d1dae18b46c7947f0c9e372477286a91a820c6418b8f1d1b9e18040178da78caa539cbc24d4180ba51fca788da70c4610743168253065a1c5c2b783b70aca157411490f11e424fac76793ad2f12022c6bb83131e2e350441d93e1283e05e46fb8075234d4eb63ac93e12922507a878c05d28fe1c5438986fd21e1469e02e8313014a3c5c9d68d41024620fc6e78447005e021a795c3191e3237a62438d7a9b933b5ca0587989ad30c64681464f80ba51fc76b94f12a021e6415f864f107e111cbc48f2b0c8a190c8d38d971daa) (ReplayFast.packedGroup 6 0x17dc2f280ff22f6107c8b6913d112a407a876d0ed1d8a088c25b50eda1da40acae450ed8712026c2f685e5003a0f5cb2c95332716195c1434ed183b6073c298449b8936404a762c9b51d8a3b42871c3d52a6540ae1118730a04b189ca9e5023811a0a9c8744f1d876a3c727c4c45108ba3e2280bc3fb04353fbe1ba97429fc703e49bf4fd986fe4cc24e0c59b138136561e88d949e57251cb4e4edb938223cc46789790b363b6a794c3d3265d104e07c84129e4f02c408c4421a2e6458437e9170883b108420e97809e4734e427596669e4300ac3528e2893b3263c37489d89e3b023415a4f1b913609c49984f1987960aa40fe4f13a7ca4b7cb594f0f82ee42c2768ced1083e107488f912f089a45024a5c41d129644b2471c57b0aee238a782c4551f153c062a480149dfb1d0c2004ef58b5e3bc6aef88289203166c2ce89009db716c4400969c9d9f162c27d4ebd826e0702753c57f1d431b1c9874e8fa95a387eb0784ce85830bc4160415f81a6057a708d2ff2d6508262c980d3041136e61f182089b2b0ddca8d498787a2261a6c7c5932cc5276e1ee83248847107421186d50b1a13ea4e9c44f1eb91f2617883670dd21f224dec421083a19ec06a935a9377163427a499d8e2607b42ca931092a7254c6b2498785e60ddc192496f886e44f24b4c2f306ee0fcc1aa494b883e44f4762844d22c1251e40085b6841f0384107493190524b84af54923a5a219f245bc5a50a5922c61fb959e8ba70f4c2e9489b87ea4fd243ad76727151f9e2d385890b991a261eb83d129010056458841d002a3b1443a40159d8a0052271c2a702e111f615397a4802b1074458889b002a11f44589041253245ec94d849b0d3626f2011c2cf0205005620e80150fce043c45b841f128e138c9504015803a1f9c0878023020622c4226841d002a45ec9164015857e11f420e88b1089a48ac3158015003a1f9c087809d00461a5c32d8923235a01ac12887ab10921a2421b810113a624ae1fe968e92471074915827104da095c8ee9183130e0a9c4988d9507a60f644ce836312dd11f6240847c9187155c965447d88fa230c2f985ed1d8a1a2c94d447d918622c43f3841d0cfe11f4087914d04f609d416a892320663f64812902b067601ac7f749238cfe126c8e5894a88fb108423e84230cca00ac4958573124612da495c5f30bca1c4c1d183b5011a0acc33e4923804600742d381011162405444ac49b1129230e458844d083a448245bc41f083a36e477a44e389c612da458c41f2261226e226912090eb21d490d844d24e521d6228844b245121369d184cc8fcf107420f87e71d8a5c8211dc03f04751fa624093508fcf107420f85ed0bca5c9432b8fb88f234484898844f1eb51a3e2ce83ef0f2113f6398914a88270ff49724223936a107c1114131883e26d40988223844613f42098e231c2e112c70f44fd883e386c2268ec51c55104e20984210846138c27e85bd0b8615ca27ec41f1d8a36f2271c421084616fc2e2857288273b3c70f91568447107470a912d1c223a848904131936a107c20e8ed51d8a138c88e911f224611547aa912109fa1fa42db88290e7e4b8479292f51a3a1aec09881db0e064422098c665006a04bc058841d083e4474209801d002a0274087900f0552019404f87e704461d240998131116e367c45842238446088434747e989fa138c20e841f223a26d476a8ec5224611547aa911f082621d444d810f201e019404f809b11861f9c3f49053006a5ab23f4c9b5083a138c20f911d1d8a448c22a8f552242226c04d84fd016207d487184eb1d791f9e3d787a329e2566c347d0f704da439227ec4e3083a107c88e89b51daa3b1489184551eaa447c4468fdd0e7e04443f444e3936a3b5476284e3089e11348a08f5d09fa02c4088888d0e7e1fa227ec9b509c6113476a8ec5228245342278f5d1246444400e80151fc600e434784fd27b2027482d90a9036a04843f387e9905216dc44d47e79d1e4c0c3f48d8e8d1f26d476284e3089a3f8c38c85f30bca1a3c14d82a90cfa4562347c9b509c6113476a8ec5089e3d748a0810f202e3f8c01c85f30bda17942fb8e510ed61f9c6c78829109a16dc49589bb13b6126c8ad86ab0d1e19943039555085a56a44b44d8fa5c23a3c97a860b0859248e00e801503b60274088810f04ee09c47f1901721da43fc15297a489c726d476a8ec5083e007400a912f2266116c3018f572262138c88581db013a0444087827704e23f7c80890e721f253c4975956489c726d420f8ec5226644c470d841d12461c642f284210bee363c36c84e30e0244ec28a8ea69b1f107c7628d8f22653b5e975957c9dab26d47628ed1883e1074768911d08a2448a768c44b08ae44ca767c41f083a44b4225913c9d8b17b42f286569d83116c78d4ebd88421074211858b09f6124409786651d373a6c7924ebb85e60f64b134eb786f65c72759c225044e1d1a756c84f0d553a2e24d86aa9c3f3a2c70e8e1f1d42452a754c3fd04353a9e2f685f70de13a862e185bd26211e2e3c5880d09993a6e99d8d1c9d1f1cfc9708f2509924bd2746c6bb025e37ea745c5c71c7a171c2dd85c11c7e4c42741c0b11cf539e6264842c8fcb180c22d87e52951397e01e860f2db610b2719cd610bb219ba127c333058a093a706c05908ba021a6f6c05b1bd9)) (q (ReplayFast.packedGroup 6 0x1224310898f008e186404683b507560c4c138855d010215bc1738edf1e0e3b24153864f05a217c46d042e79c7e0c2424486190c42263c18982710aba011c04680810ade0b9ca3981db0e2e0ed41d183ab0e260ec432782d102321a542ef843301a613a419486f905861d8c4d682a708a23b2a3b1cbdb17962a84abc8b008df3366c2288d9685cf0ed41d5871305a61ccc1ff82e7048a193e085885e85cf3b7c7838ec91e160a9c35382e68adf39bc73184511ccd15766de8313931e18641da83ab04e20c4c76f8f071cde0a9c35383172b563c2c1698936862f3b7c78386a7054e39bc1da83ab1b420b441618bd8862709c42ae8e6b062e51cc1898e7c8abb263c13880470c320ed41d5876305a2542c122c64f048a15745ec8c4f0df20a9c24c8da28abb15bc2b2855d0ad60b0cb604245935a3b941228d9a8ec70ed41d595ab05a6191e323885e8c9f1aa43528ee08c8f15941d5810b0ec518862448619061202344ce86470c42193c87495191c9e256c694464f8c9e26c24dac62b1be126c676f8f071a863b24304883988a637da327c64f1819191e30c87170e26186c04689ad135e191c7298f0710723b2a323c9af011a0a9c3538e4f1c9217fc02f8d852a5e1be424b8d8b05061c5c32382cf0d2926be0468d29054e35124cec309133926b68118ee0933b02344bcd47b0505256e22e8c0890bf15bc2ae848e8c43186438b87130c37186c33e4619811a0ed41d182b3090e3c72244c3091c561224046895b21d23a943108ee50c4e1a7ca9e808d21d21884772869f1d4a183c01f83ab0762396c6e0845b062e34ec03981db0c32566c11c8d6d0602010404e810b04e2366c73393c12a8e146c1ff95828c330234874860f007e1c5438987a30fd6353477486190db2192e263842c8c433a9404690e90e2e1c4c3108d3b08b625e414d865d10be0afc7748d5d0fc61a4c3cc864a92f3116c04682eb21d1192e37e864a8c4318841d58713020e26742f396a1269a56ac14d8e5b05d518862b7862092b715bc2ae86a91c2a115c4ad8979135e122c4cec99d1a6e005402083b10ad6042c052936d013926760368d3692f338c44c7862708ae1aa4a9e495b8612385422b86a90e2e256c4bc899d281a35224cec08d204a34a24bcc979131f023470049798612256c354959528f6386a4adc08d05051d8e04e96cb287d12262ae856f0911192e776864b1ccd18c63528607007e0a9cb55434b8d8e08e2184c2731c7e1c5c1da83ab06120d2c31f8eea86971d8c0468717076a0e8c2b2855d0e2609f41a58efb011a392c7358d3f0c623bda4a3c2c50c660174ab897868ec70ed41d5831705a60ec41d594b906be381c4a387631c75251ea5c8dd88ec738c419e8dd08c630a9c6af43099c7e0c2413e86fb1c360ed41d58d4105a6251c3b18d3b1a5a18c46a44947876a0eac169876f1c610c2638b942b1c7e0c2470d8565076a3bec1d582d30ad614ac3b78947129733c462e86851a1d251e21b8c53058a39aa3b7c7ef18951be60468e57054e3c5a1a5c6110e6219f415984810b950c262b2856b0612251c1a5852d1c36005437d894709fe0c24196863d0e2e1c544a5827d06fa1dbc37c86150a6e17ec009843292973a1c70349478e2a24fe31e86f0926f0b145ec492582223be2488c04300de072404e433f99c20cfc63d490186de3c4a12cc28f12c20fe41dc8a5f005601d43328259056923ce00a83f9051e0bcc9838e5d03e65d4ca3680292e1a531a336c2a70cd923b61d6839f064119d6152867491c7005406195d291b7005406594da919f005430e96e084b3005412c8002917b00cc9ce808691570044a3548958dfe4a22448c37b2ab121d6280913084470dc477e4015936a088c00a47e98fbe1afe1e097988bef0fec0c8837b2aed17ce04d96a48937451424d912e8bdb1b9435f45e58cf651422d8d0b7105116ae07c83fd26f904c61de836f080100762d48412802b005439c894a802b16ac098822313ca45ec00a8ed5120216d441392dd0b62007421189110bca5c244ad45e584260fc44ad45b19156590c479801512223b542d5822313ca005448085b510521cfc41392dd119e4f1cb4e898f25aa25e22d5c8ab0262088c4f285750af215ec6ad89bd11d9005676a801507ee04c41e9840704462794479857b07120e0c76d402787e6009a00ec13107a6596409885ed003a21d2211c3f52691107e06882b2883b05d43474131927e088c4f285ab0af6107c76284a521da0054098841d10521cfc1e581fb025e108c2528eda883b3b1425282230b6e2792098c57b0be6179433e8131126e251cba280b1083916ae00a88f2883f088c87685ab083e3c044d645ab844643b478088bc883f088c4f2801511c63b1425289c121da16c4414873f1e02236c49280ff87964c32013c3772aed00561ea80ff0b2a107c39680152dda088c01383f306ee35ea013c0ff0b2a107c1ea872d133a088c00a90ed139e2254013441f9d8a1fa407fc0ff002a43b41118f010bca17dc36c89b1135a1b048a940ff844600548768548802b03fcb2183d50b1e4b2c762935f090240ac39684eb002903feb21935507aa575407f4015802a2242013c5ed0bee1bcc01385a913b24552013c41f004e00740d485310b55273e4f289cf0aee233c4889773131d22561ea85a9277a4b2a07fc5ed0be6) (q (ReplayFast.packedGroup 6 0x83415e83f507e60fdc1f2839b0bde17e4379893b12ae24340f5828b045608bc11488a707065c541d78321010623a4465812f02ea0db485d90b32186377c0e1833905461e0c1cc48e9803600940e481a891cb0af41f9898a841b0af41fb890d123e0af41fa895712760a2c4ba83c507e6262c17881eb07ee0f9400d80250352232c0ba88e501c2375c10648e587ea255c1f9898b119605d4012801b07ee06a4115909d058640121d7c09b075d23460ba90b090cf0a2c433455f89ae121215ec21f057a08b411783d70772157c01586650e5a17bc97782bd045a08bc1eb83b911a23c8449748d191ea00aa15ec5e70bf223447008e75057a245c1e883d5080a247c36d8e1511d237dc84c8e1f026e394c47248e99c2a386c474866b1ccd247e1c48e74922f0af4468822d045e0ee447ac229115f0a9c6ff42bd9cea08b400d8025045e245c1c292d507a222bc48f83b903de23d40d482bc922f39d470085e70456004c116801b0bf208bc73883b9000639bc36d810b05a2245c49a8e77058636a2738c5e70bf20f5436d89351c2a0e247384e15802600940ea816291d308a44b88e1511d139d6b5795a09c2b04dc73e4e0191a2380473a840f07aa0f442f38013004a17e411483af285a1b6c70a8935054e43d270ac229234a385484c4e7d854e414273ace01081938561538e149c032344116822f1c020ee47008407045207b42f38013004a17e46ff82a725ae0ebca1689350db639c670a90609be337c46f1c6c31bc538062029714928303e416848d180562344993491ba2fa0a947f848d191a20f541e885e7002600942fc8941080a50b448d86db1c0125062fa822b002608b42fc8229004256847389481062e037c085911321de44048b282d120320c1c161894092370f541e88013004a1014a168e7d12e2246c73a8e7a9cfb179c2fc86db0452516a468c3d507a208ac0098025045239fc48d88d104fe0ebca168e7d115d39fe1ea83d10bce08ac00980250bf208a413f83af080a50b436d8e011cea39fa700c2291c0139fe73d88c71cfa25c273ac5f50bce08a473a4e7d8bea179c09b867d20b939d633e8df4875f08ac11483ae9ce317d418b85f904523f9488990ef1bea520448d830722c939be009801b004207b406f80029cd708b411783d32e4e5c7c1dc4e6792d61b0c4f3488591421b0c4424e638cf60f84b934e5d87ee0f5c99348ad916a04fc45648df826e237a72dc5852be539661b18e4a9caf08ac11795169ca723a433588d09c9f026cb8a4e4b932252aa724c5ef00364e42186c6bb061939061f5890c9c6357ac97f813091ab04e409d88d492bf16840bb8d429177257c1b283631175257e45a836912bd38ae0f6871307c64c9a713c6ff2235387e4b8866b12d524d648d86c31269386e45a86c3118d385648d88af026e2342703c59d0b4633d2700d45b11a937de462866b118d37d615482a521dd37c64b886c7138937be1cd83549bc71b044b1434185e20d026ecc099047e09fa6e8c6d52aa129b631f94ec94d737245358a6c9b9312b42538a749b83095c9d946b385ae1acc1684da7984e306c58a93851551368e6f38f249b430fdcbb64d6d830a0d9c37483ef25f130ee61d8210802f005c0068d6c9b370bcc1bd83249b2f10dc92c4d8b8b4e18ba6c3c3fd28f936160bb96829aeb0ff407c82169adb169c2eb80f5043135361ea85891e9635349654d5b8b3227026a6d79717a2353a467c28f05a24c9446782b29a930dd4bcf40158b4e51f400a821a9a870fac6a0d3df042134fe1ba83c31e2534ee39f92e11e4a4c2c38f4d379c3e07ea696d2dd27891e5e3cb93c49a530f041ba8ce1a6824c3263dc57f027e3a3a616c03100ba4aac129402380ee008a604c03308b20174b624bd9855202ea5e8c0a5009200525e5d2e50736081a5d5c5870b4e0f8c9658f4b2d3651f410d80a50029279603c939293b353c4a09829c939f01640168084938315dc2d940b79e4a02dc44649bd8b4a543a317c585096a173a127c62f049d005600a92e6936300546e449ad802a39024cec0152e59263e00a8e7e92b700546f74937802a588242fc0151be91d8e00a8e588e2f0054a0145d7802a175a37dc0151ae903f600a80fc8df300546f146cd802a30b2359c0152dc1068e00a81a28d2b00549c04659802a1b32327c0152705030600a80c08c8f0054a174643802a4f0a2fdc0150bf500a600a802889331264821849724a9126624a8499206918866d391328c3713a42a2461989d207349d845f18082559a2b7c57d2c6d1226ae0852c843f0eac71f821f09111576021806f024606bca32816889130e8c5d543178c2219f2189d38519c50c2602e978685cf166c68f421f9c7e087c37d8e26848b171c2a3421f8e2e1c4c24486190c36188413882e7061212244c78619076a0eac10f82bf05a60b44ad58c0d135a0a9c7838ecb1ce218143548658843f0c242448621131e087c17380470c32191c2ae8313048a0c5c1618cd917a20a9c76543179cde398c3548065092e54ba122d391062e1914122876f1ce915766d182a71819087e1738621076a15941d5807100de01b410f82d101221acc6c343139dbe3b8473386050d4a5b32173c309091218844c78619076a0eac173807100e601b42b782d101220c4c1618a25135a0a9c3218eca86271be46d042e78612) (ReplayFast.packedGroup 6 0x107e332802b045a08bc1d4828b8516220c170889c87531c4cb43428b845208b4201828b11de0eec1ec897507520fa417089e70b0217e4ad1868d11890ea6114822d080606944778955129a34742fc886f12861d546fa888a85470d846e2401b80360a8c4d242bd91ae0aee2c094bf11190a8e49d822b2bb2108a00dc93b0bde006c1ff82bd0546006c11682291142160415d86651a3a21bc3aa888d01620acc1ec89751ace21da15dc22d03ea0ffc0d28013004a08a415b92d30162058c4ba888d0f1e21c497a86bb0e76516a151c22d0452107c477401b845a08a420188ef045208b420183c100360a8cb5987d90fba26443ea8e63075e15ec2ce85b28547398c1e08229115a242c4c887d91c82100200dc361045208b420188ad07fe179c1158013003600941179715043e1b84151816312c2096472b944907c20aec08583a9289a06ac28e84f909760adc29384828dc30d8411783d904b222e22f7c93b10fe17ba346cdf5130917be1ff82290bde0af447783c1114239d41b08e4b070222222fcc3c11cb117be1168229083f0f7c06e82b288070f7c20f428b845a08a406a82b2835300dc61440218806229c01088ad1cc60a2a010c8a708060e6c0d4868d00420fe42fc83e5106e398c47783c10e72100425a87d725ba21fc47494650dc20b8c49d40218bea17bc345822b003600840848957110b5c2447c468d880626922fcc3611ce9109e08582b284d3019ca3f916b28e2456a0d4c22b220e229c2fa85ef035222b4346826922d906a620181a9100e0a2a0d4c4031cea0d841159107084e0e6c48185ef003600942fc83f90de60e2c0d49173104642c419e88e912f9109e21388a690ff17bc2f3822b0452026c43f4427836a17d42f7822b003608a488390f501360a0c7b2805d00620214292875922da109c9cf913c88071c4c4598885080639d2459ce6b041922161eb840d2bce17d42f7868d07e62214115910722da0b1400d802511ee250cae481a911a222ca481c837114d23e680582c52035239618d838a91ab4b4410648b587d2255a44bc37506e222d215ece63057922160f787131cb91bc60e781db0a5d1b8648488c5135227421d7c1a513bd0aee4ba8025002605ac4778df10bce17e4370967d13950696009802505761bc40d2853702ca22141d785371be2179c2fc86d920c122164f686f10576069429b88f911a9069647781a513da225c472888491730dd41b588b891cb0ffc4cd839b13d123562f38013004a17e411481651ca9225e4f686f1057623bc2f38013004a17e446a89ed034a378c47741a593da1bc415d88ef0bce004c01285f911aa23bc15d86f113da239444b85a511f212ec29783e71c8206944c548f986c21bc447785e7002600942fc81650db2375c4ea8da691cb0d841e08401122a1f6435d873f1e4a04bc97188e4912f27b437882bb11de179c00980250bf2225c46ac6db02c64b8c6ef48978bde17e41bc86f2910b1bc415d88ef0bce004c01285f90db6058c9718ddf13d91bc615d88ef0bde17e4378888506f6225c379853b1c9226f244bc2bb0de223bc442837b11aa0d8429d83c111f227142c087b308025d0c33287d901624b846dc889691f30aec29d85a511f21614b0b88a091f323bc15d86f1110a0d841bd970511ab0f94b4788d4910b0d842f385f90db622146f883c111f2271448a83e507d65a3c48148f9878223e44b894ad26ae1cfc1c8959691f30f0448a95a907ca0facb4788f8910b14ec2d292e303963924afe46f18bce17e437886db057623bc48689ed126a22146fd812f25c6258cad4897492c70dc44b148858de2393c44249358b020f041148401122a1eccba187d90552264449a490d87ca0facb47890c8de323bc37889ec9beb17bc2f3822b04520e04b644de387b2266a6efcde3075e37ea6ebc22f0452534a6e0c3791b8127a6115822d0516576416946f193d20b8c378899a9b7312d472d499b845e08a4465c3231d1a0c82378c3d912750ca62d3821a857723bc19485f90bde1bc44f682bb045608bc114836106ea0dc41ab88cb133625d215dc581045a08a44ea893b1b721cfc970888d1a3a1f840588665057625d26dcc3c1045608bc3ec96b3080224341f295e906ae232cabc837912e927561e088a713aa1f64b598401121a0fa4ae5895693ab1cfc970888d05523472194c5f90bde1bc447783c1045e08a44f689d5131636e42c083e70dd21afcba187b3122a1f6435d86c30e7e25d4792812f06520f6449d82ab21e536e61b5898a9b531ccc69348979142576c44b42bb87b20aea670c57d0d825da24cdc39b06420564784495d8af225461e183711c221f824a2c579122e25069b19710925f37d47f2892185520a9c7ed47c19c620e443e0491f8b3a4f1a48bc5791d8524569d3840091fb061499548f587823382474c8d511de23961e084010fb21cfc46593131395237e7e190d9036e423a08bc59d0af61004ba187d70fba02c496e87d5042616d407084a5022d23561f583e711f9234e2d285370b9122fe2ce88bb8af216ca456c22b045a0ff44a0488b91665a74469487f8cae0a0a1d7c3af115a22fa1d7c8d511be258a1ccc5951b710ce6200960d0e150af6445887f05c62272151c8bb12ba25f41b788b885170a2c48a894505c62542145c28b12420b84497428b85ba0b7c4cd420d91ca)))) (q (q (ReplayFast.packedGroup 6 0xaa4bc9417f82fe08ce13a9105000e09ec879417fa0c6021c80e84971ec600bc22986ad220a09cc88c87f702fe1d6c2ea93a504e609bc88c956121e505fe229817e846309e488c40878c2a418c11890f304de441413d82791ec6446401780870a4a1eea118d063000e4414118914908f655d47f3913b054a00ec13a8f6300be09cc88c8087100508c68318007220a00ec30a825122aa09d47b182732232021c182823109ce10cc0268fe7054a08cc3cf87a30ed6111c9ee4231a0c644641828f63046245bc1938d9313ea017c0ee94b92275094625282751ec6047424394dd22ce44ec30482a71071092e09087a0810f06f48aa94d720c502068aa94730e0645ba003c0072276021c7b194df22be094c8a486a90a664074ad5916b058a020408586751fcd0206128912b010e3d8c003913b29be011c0398231049602048aa4533810e3d8c003913b04a244aca6f915f04a6452435482c329e219d43d58fe70f72121c17482a722cd094e0438f63000e44ec128912b29be457c302950d08f245ac8b3869f054e094c80e94f10f52210ca5e4253810e3d8c003913b2a1a45ac128912b08f2459c32d94df22be1a7c02380730462092c087832b0502020404e93c10bd6177c0ea81cf0a6642bc25d826929c219b43d4425184a220948a4425184a24074003913b04a656ac8b5425384a240740438f630c661a8412988051fce0104085953d1062457a129c0072276021c7b1807308ae094a412c251203a00fc0438f63000e44ecaba950d22be2144412879b0d2609a4857955d22a9214615382a5128d124e2408fe684a3021c7b1803f000e44ec03982512292124c129d39f22bd09460438f6304a23f9c0318007227654348b5947f0f524e946d7885084a3018c0438f63000e44ec19d879b0d2651fc051d50d22d5021e003913b0062094c895808722be18fc8aa93bf2aea42bc80e825101463f9a043c2532256183c02e8007227618b422d8631010e47dc8b382bf294e45aa129c05d000e44ec129915f12aa51fca78916b2b5640724aac0310f524e94acd8daf1fce121c8b34799aaea44ea184d5752039094e00394d522750946003913b0c1e09446d7825322cd021e02e845b0f321a4c0434253890230248a442518586017471b8e3b0f361e8c349844704a25634312845922aa4524237844101d711fcac340a3807e0b0c19d809f01d61e6a003c06b01460c240038f6308a6113c8a4912b08f63f9c15296d322d602f423c9166800f0c24051863900d6001c895803f0c1e112c8a4915512aa09f488c82530f524e94ab28daf128f3f9c428c48122cd094e1288d612abe0afc80e90af00da53f49ec4007814618e403580470c2a10cc263885122aa51cca6b916f20c600ec306879b0f3e1a4c3b58d6104a640740858fe7054a02ec00387a104fa4fa2428c0a30c2a011c21984c722aa4f6413e947329ae42bc88c916f20c600ec09081b90f411eee188916a861308c41848f6312ae45244aa87bb225611e423d9167056e24845154309814618e40358031061245244288fe7083e35543048947057e459c423916a861300c4051863900d61ec48b583090c761d6c3ac93a50d2636bc1288e4722cd214623d912b0f771eec3f18d5c8f7718e4035869328fe0944a05916a814701ac8af860512ea1eec7b180311aae107c05191488f77457c4ba863912ae452442887bb0d4a459c23c8805225525d68af86390462092c22a8451089a3d8c8a4912b22aa255442880470102566c036879b203a1a4c6b04851a2be3f9c051844d08f644aa051cfe70c0a18e40358e351c7225d47b18031010e1a4c4288799203a0afc08680a5020601d48578df901460222043c0310eb2021a4bac6050c72258c3cd87e310761954352916722e611e4895803f02e21ddc11c829b098e1b1c9f6916e92c71a4ca5994f12039255e31c8cd9203a258c8af86051b02255c41d94b31fcd258e66c901d12c63f9ca59879b0fc63574895848722ce09f43048daf054e446401d823520c60c1c9e5916e92c71ec44b1916a92e34bbc8b749638c72255c8af863b100a517489549578d521eea4aac6390222043c7f3901d054a00dcbc94831a9be20c44a6d3d922a920c689d827d215e446441887a912874d9c6ae493b8e06446249ac5790d8621643f0490d86e61b0cadf85ee92170f8cb984909886611de23b846b09ae15ca481c011001a06ba480c121066a06e40c348fd83e20304ba948f99052286247bd69d10022862474c371045d235e3c992dd25c2209cb5b86a70b6922be457802a91a714e46e848d187de23f245cc3bd120122ce09f8ea6914300f473c489d88ae3b021a6c3a50699222e2c188d2911314dc4de48839c562eaa43bc3dd1b9d1c762288d328df31644bae42bb874e0aea370cf0d13b905b6389816c8d1b162c52345f987b626722f7c3c50e39149e1b693fe883f00dcadb42bd870e3a4a15dc3b50df10a2e25f84f4845f3bf42d9422d9a5a209a06ec3e10cf657b200dc93b045a08bc00d83d32e4e199401580dd00420ea206ec3d3045a08a415980dd07a65c9c332822d04520acc05889ed1cf623ba00dc01b127608b4114828b2e4e0adc96983e107be02c44ba82bb057a267a15dc97501620aec1f480d511de22842c083712e850aee47782bb12a90a2e00d893b0cca269420f80210515) (q (ReplayFast.packedGroup 6 0x94c10689a51c8222d445688a684a70a6c00d425185c6006a122c3dd0dbd08ce1ed8836846315e49bb95ea84570ff42d38e850fcd06a625d85370a5d05fe0dd8f5a8147091c4c74089850e01141404081a39a1c8c8e84069a91601a2029c7110dd500be09080610e79008e030809f0e89001e029915f004644ac040845b1ec6115c8a4844d227654348b5808922aa028c88c800721e61a7c01787ab10921c0c8b9916f0eba459c1369105058a1a1a017c05322be008c895808108b63d8c226913b000e43cca869155005e146c857826904da4412017c05322be008c895808108b63d8c22693c12275001e05191190102008c895805322be113489d808922aa116c7b1800703a2075c8579063279a1e6c349955f005d001e04080232256014c8af84572292113489d845b1ec601cc4928fe700a6457c011912b0102116c7b1844d227654348b586030d3e001a051c05322be008c895808108b63d8c22b9149089a44eca86916b00e6455430181db124a3f9c34f827721e6001eab28007054a1e7c88287b90c9a5aec195901c8117230c10d408980a6457c316802e8103014c8af8023225602047b180332dee20f43f8875b004644ac0408f630066014c8af860329d656348b5901d2b5644ec02f862b1b02455421e8dfd229213fc0da817e810345540409105011244ec029915f0c56008c895826d21e618c48b3827122321c0c8b79173128620f46bb875d22910226040802e810f0be4b2d4081804644ac029915f0102459c043913b01124524045901d092653c43d493671aa1022e043913b0112452408784b722e6171c8aa408980a6457c31680232256180c6c086a9107635f44b18fe6810f0224043901c8113008c895805322be180c03191f70145021e029915f0c5a008c89586032b5645ac8fb869f0002326a040c00721e60114029915f0c5a008c89586030102195441e883b26ce1a4c6908fe704ee4464a789021203a42bc085894c8103014c352915e80a7014c1198f6280a70204882808b04620204882805d004644ac019805321e606a404387a90f5e4d9c223808922aa06d40de81bb20c642bc091939722de182c21441a9804644ac0198081220a113c89d9155297255d40d490ae810f0204882805d004644ac01996b9010e44ec115957f215d08ae043913b01024414011912b006655d40d4cd912039021e040910510120afc0439167108e4eec8b54087804644ac01986070851014e0298081804644ac320827504de09cc7b190f3223200cc040844f22764554a5c9575215e40740dd829d0eb64e94abe8970810306a48318023225609bc879860f04ea3d8c13991190456020489d805f083e3f9c04389430eb5021e011912b006656346f680868103008c89582751ec600cc139911904de43cc122875b26ce4e943bb8daf02e255f42639167053602048b74245804644ac13a8f630066563418441a9804644ac13a8f63006609cc88c826f21e606f431487a3088e0a7480e8799089e1fda0bfc24522e502069f691728047008c040915f29ae4552045c00721e5021e8578bd12039020601193cb22de1c0c011808121e6562c27491548103446401193cb22de18040288081000e44141388f6300624554274881122ce36bc35282a70f3e4e94422883d0cde176432a408180a609c47b1845504a5014e0039104805f51ec8824023810e457c017915528e645bc01190f304ee24ea017c02321e6014c80e808722be418c71b8e3b1ec600bc040817f2276022c22e958b22924554270846b2b0e2792045d1051ec6457c195808b0c8a45aa0bfcf6301024414043915f20c600bc22a817f22921ec46ab916b0c0217fc8b79167055a45ca0bfc08722be418c01784791082459a045c62d058a3552040c08722be418c017808122ce022c420913a8117014c721901c8103014c80e808122d60b3c21d4081810e457c01190f30c4e1a7c0408447107e11e48a4845d0caa18048b78e9522a90206043915f004643cc831817f08ba022c0de826b2231008e029901d010e457c831808104a2459c011883d274a566c2438fe680473d8c003910522be0c1489d84551aee017c0d491492b661a7c7f3916b014a04340114305800e390c88242519ec6001c882915f00761a946d793a5107a06a4721913a835311544da4081800e44148af808104e24462029c05321e6021c8af9063007606a2120cdaf054e09020d4c007220a06a47f3825104a751ec89d41a98c0a027c15281a884a3121c8b38daf0f364f84129405381c2021c8af906300a600d40178fe71ec609b488282c329e21ebc3fa82512276094e38e847b2291014e0298f6304da014c7b180e1010e457c88282c329e21ea43d787690fea094489d871d229211e423d91671fce027c5ec4251888a191416a827704a2110c8aa4251a2324414043915f20c642bc1ad81b906621c0c555916f28e60782029c62300a6021c8af90631c6e38ec12881bd036e4464857915504d64414a7887af088e3834bc2914908aa242489d85131e91094614e875927c22764882947b2276210438e916702ff11e48a44087a0c6021c80e817f2276537c7b1802f29ba441400390f3273e01f48578d91046105fe043901d20c605fc8a4847b1fce00d4128910508f63f9c04f847922ce2f643b687a304de08dc879425188f63f9c31c847922ce) (ReplayFast.packedGroup 6 0x163c266890482c705bc0bb81632c8610f20b1c3d502ba0124482820707ee058a21ec16f02ee0ffc0bc843d2a7219fa21ec66f087a2262337c16f003201e403b84d102d225a44c044d1882a105c88e84e92261070624f849d11e2105c20d85990a0a205c41585b30af219bc0e08825134107060e084d1132907062cc84170836141440b882b0b6e20743c289a71ab2599c09781c10d6a12acb2188928d6b0dcc4b6467f91fe590c43d466f893a166420b841b0a0a205c41585b30af227bc24e8599082e106c28288f1103a1e141f18375038204bc10488a88cdb0834a6246438ac617fa2a0c0f50fcd135622f85411c4113361fb81632a75127e478849f13de117c26689e289a7106c20b96fd26ca356a266c599138220a4405866e893f105420d859507c612742cc85770ec6202c9f3449d93c6117e22f8745100623c222fc80f099a1684269845f02ee233222fc745099a16842698185131a0fcc0b7845f0afe07a424e837f0eca595c1ce89ef093e0d62269c45f0afe07a43a284150836105c2828703102a1c3c40589ef09aa132a266c90f0c861d1422f84170832353cbcb80e102de1ad44df449d8c86134c3a2872f08be26cc4f788f113d6576c24e84cc89a71d1422f81f50b1254ec097866d101e1b340f585a109a519b63a2872f13dd190e4d989bf095227aa24fc70f0dca190a24ed2e10ff5117e24e89a7093e273447884150cfe117c29e88cd0cda27bc3978d69104613ac2738977026e414a22fc1e91366117c4eb85d10e5e27ac4df89ef0e1e2012336c45f13ae26cc0f4870f0b0227ac3fa89be8c87106c20b8642893f203c4e681f50fe6356424f872f13d627bc36688cd136625dc1b986530d861684336881b0e19127e3f983d50b1207d420b8419106217342e886cd119a165c252866d137e20643a9849f01d257544ac48319ab21fcc2c4953b03ea117c20a841709d63c8c27486cd119a25dc4f781770d8643247a49214901f117c4eb4777896a1ae222fc45f11511bee397880688bf169431787770a6e273422f87450e5e1bec4f7445f88be203c46c88e709522372407c7451007590c45444cd882a105c3b4445f899a203c3fe88030e8a105420b9643111e117c329889e9007133440787fd082a105c46c845f0ca6239a266c7450eee14dc2d284cd11c2200c43c872f0c5d13363a287770a6e1334268d643113113363a285892a7604bc20a841b099a13442be86bb1ad22096b2188a2900719bc47547f98d7619946cf466f882a106c337477793d626cc3298415082e1dda3e0c5870e5e17323a2c49d134d1c0e20d84170e05127624e89ea8e3b1c744eb449d937e20942c3880311e212743e089cd0e8a233433f96608f83519433fc4b5115112764d984a90836105c20c89d70b3e1f043fc87ff1026127c24e85050a060b84070867f02de1b9437489592a2a2632412c8250cea27ba412c3ff0e66200c4d989ef104a571c4e648258e1e23c44df89d703d220162c087f490074b444f582e312791fde25a94648feb106c20c87c10b3e1f443fc47e781e208346c747cf8b0a1a442e547c1882a105c32984a908bd06a62d281a88f77092c014843109e91eae2d087a1830a36d4395c72b0a091e7610f85728f33378429646438c8656723c5d55b09991dde890914d29aa44c23b6c0470ed701cc04e47698ca6117a3b1d63b25951d763638c7a8e8b105420d857f02721e2c989471d931a1c5e37a829c8e230dacb8247038c86205428246fb8b02105420d95db0d824fca366c6cd121d1bae2d385890b9d1b3629788f08d5b0f0cb594695930e2632343c66526b1134e3878415083610642be86c109a519d620a841b0d8215f49f989268cdf1b042be84ca8aab575c2aa466d8836105c0bb850489ab1aec6b444d189a2153426a4659867a30b232ac3710f81193e17989da8c87106420d87ce8c630f3ca71462d8ce20692315d5eb0ade21bc2a887d51381188e1ef80d12649180e1b5836d06ce2ae2300c5870e5917fe27090b5015d17ee0a184e08bf3169c182821a8beb1c6418086c30dba445a2f3c1912d2a077407880f5049517663b7916c8baf3ab443645d58baa175c547813f15a5175e09b813b169517565938abb027231e2126c2c300c60932009c01311f914ce0098bd0802f004c00b401580260052297c0131a99149600988f289c3004c46d44938026238a21ec013136110ee00989ac8853004c74b441f802617e21d7c013126d0cc6009885e8613004c3b1430580261c5a167c0130bad09a600986fa81fb004c07e416d802605b2129c0130d990946009879c8347004c0d1424b80261a52114c0130cb10836009864e8183004c06041f78026190a0d2c0130bf500a6009802880cf019ca4f41638aae086a076c03b049500862bc859b094e3bd200dc453006203b2009c01311aa17d42f392d1004219f4399822922d243d4153801a8043008471540258b125982009c01304a60832009c8ef134a09a416781a506121c4c114801b115e004c1ee8021264d004e44b8013004a058c128896b0036094411481f7054a0c1482841f7878210043ec873f2e8607dc2bd813711810c264d28269059e069439a822921ea006c15282a71cf60ebc463857b1fdd0c1609b88c4834b26940d28e63004227a2167c87f114d0ab625d853929c10a76374800684d3))) (q (ReplayFast.packedGroup 6 0x24fa42fc019001a05a2428d6650ba12136363870c90930ff444140d781ae00a2422c1870ef6002a420c739229519ce33c8673034920fe363813b2d7d20f61fc964890770bc41b3935690730f54b2c483587ea1cc49b8483187fa0a3c1ef814f0116155407e82cf217a4b92045c1890286022a412c3c703f920762c285bf0f39206629e8d7e829f0f7c0a7481581b24d82407c59326c25af4a9d80c702860b3c2aa48058e7e4b6a401c3cd071d1c561b690c288bf1c549db402f88be10ca002c005005d008e0028022816f001405b45dd800a17723a5c0050e95002e002800a8e7b001439e47d3800a1f4a3fdc00510691d2600287488e8300143a047f586fa55341ce8a5e8fd3194c38547e787a257523bed12d0ecb171c890475f87b6144a3a1c5811acd0d061f683408e3b03f4a0b4703929645b2378c6f50d9b517c0034695a6c22084a1c80c7060a155233fc3f725ad19d62cd8cf08cdf0da46e64619a67220a22f7c5791de222fa2edc5790ec9167e36095bf2bb5149e1fe8d870436062407e45138b123d2c965804907f617e4052947c8997599c2999350893b0fcc1be95a488bf0044262441b87b208f417988ca8833150c8ab4415a5c217ba1cbd66702864d44b4d8555018e0b3a1cac375045d0e3eaee936313810706255979c80131cfc004416387e212ac074979a804f209c45d4009800a0f3c2c08f2503fa048401a956c800b127430c80050012269c4e6867513de1f9c4bb8163093a15ec20a841b1382167c0e08829025e0d841b5880b131a19fc26540058a26275c25d80050b520e5c1c781630012269c1e0849d0af607a420d8419299616cc0e08027072a117c4194513872e0e3c0b18009134e0f0424e857b03d2106c20c971129960704419839506ea117e1b587df0ff6233220bc7432f310e5e30c849c871f27bc24e86190e1e058c24e857b03d219ba002c005121d014e3f4883280130024002890f1a561b340b1849d0af607a420d841708321c74a65969513ca3862004c49d02c615ec20d8419001227bc38781e90c32532a004c163093a233400489cd027218642cf4009800a243c24e80090b5212ec30c80278b1a001448781ef0e26058c24e857b03d2106c20c85b32996347c414838f12ee1cfc0fd94510daa04bc24184fa8013058c24e857b03d2106c20c86cd13ae16cca658d1f104e20a41ca838f072e25dc3e3873f03f61b54293812f0d290016002849d02c615ec4f7870f0e05001624e859d02c615ec01380050e0616cc1ca838f104e20a4b4192dd0e7e07ec09780090a7223346b393c7037225dc4c681c10daa261c4d3400982c612742bd8e250e0500160b1849d0af60024002838f0e0500260b1849d0af60e543814005804e12742ce81630af6117c20b87030b665a0c414873f03f6389470c85130a3214342a484ff1c72014c70584171c32002400281b50de234942ed8187067a51ec70245db8ef61d7c6b74053800a176c19a89010efa014a24fc09b03c5009e3fa8027093d19fe35d864e893f12744d3849f13ad009e24e859d0fea058c2bd8703072a5a0c0b785b3104e204c20d841713ae19fcb7e86e5139a26343f3802712ed1fd60b1849d0af61fd4381845f0a8e38923fac49d0b3a058c2bd87f5100626640e0836b06e2260c43b896490071fd424e859d0cfe058c2bd8703072a0e3cb8888330fbe1fee4d3898d29a21fea3fac49d0b3a275c33f87f513191fee43b89768feb0f5ca9946cd8d9a127218cc31925a51f9e0b1841b0eb91f461e081850b4230ea32fc65f26d11d161fb85a90e8a22c23b1c3bd2f3113561f18763147a13541cc47a1832e4d4406cc0c701b200a23c5c6130c22242a3c2c20507365a3a366c5990d9913461029675073a0e6c06580bf09a1190e6c780d30b265af40a18642875716a425d858f03da08649728bcb03460eaca7747659de216ca3b1c05127962044485459f882a106c2bb884d13811356243890a82c723c40b184d50b3e27ba3a9c5a911620fdc9a896670e8b14cc10d44d593ae127426a890f115216a420989592c86269c33a89cd2de60b7449e4703883610640f5859d29951b362cd89b68c33166c4df459facd222a226ac59d0b3d058e0b188f089a7062c0ca84e089a3399435a82cf042d058e0b1845f0b2622a451d80d325fa081c9a88d8f2d7a0e741cd81430c86134448389e109aa270c4b381eb09a5134609784d10c3227ba321c20707361ad410b8bcb031e190c16746b581ea03c40144619883624142b788fa89a3166409784ff082a105c0f5859f138e13447098e191c4a19fc30c81d92efe26222cfc1eb0b3d19fe20d84170f4119be20d84192995167e20c841b0e1e15e4a65455587fa03f410b44d588be167c4dc44d38e1e105420d84190afa1b242aa44d1882a106c20c85770f15127e4e68599082a106c2bb89c109a6070441486ff2e2d058e0b188cc87270e341fd858f042e4b940cd856309c217fc336438d81ea5a320b1c16311e1070620d84190b660e4c413838f071a1f420b1c1c102ee12742cc849f09fe058c4d384d5139a243c0bc816f13de2634268953489ab105420d84190e1e15e41e194cb072613547078e21037213a46d844d187c6599c129807909a113362bc89410fc110f635d931a8727106c20c822f07260e54a65416387aa05dc0b781632596) (q (ReplayFast.packedGroup 6 0xb8416f8aa29abb581c3564d3b879e34ea476c23d262a0ae474688ec8c8b19142204d5787b636640a484e1040d355639795e693e70b8c4f94d51800e4c648a94d4d8d42456a33cc3e10cf2184c3964d43a7220cacb854ac98b4a4de2322c9e50c892ae64478ab4951b2a34564813f15711916322947b05a902de09080b698530f646144305860a359a690cd211acd34ce692854d2ee524d637489349a5b15e4b5b4b4b84a62d2c6ba4d2587de1ba42834d21826e0dcc6f348c386d2230a66cc3fb19650e4e1b78ebc860b04dc6f34253871a0e4c07882530cda08341ce80cb09c20c14b0a4409873e10225b6cb8505c62db264dc2e1162131ee1f48130868305e4374834098f316b420c4c73a5c21cfc7634c69852a291a61dc9cb026117fe5fc82dd1871107e07c8413071a35d42ab8563033617fc20f430981a20de411e931511da0a44184809104ba5892616c3ad073e0c92614c23d2751254e97083c3122e1c8411786bb0cca0d844a94c098e72208c20c4bd98a8e455a5e8c6e5041d07160bb81c497974c04a9d49a5820e26925dac71716752eb61b0969097571c5c5cd4b4bad365104b334b2782f205dc5cd4ad3874a301a33ac5990ce92b061f88d84957712b42db45b1878215ec2ce83eb0b6608bc2d89682956f4b846e54aab895626b2547c8bf26c6372a527c59b19810d3612b8284841f095cb39835702de083c1a64a4787f2506a3acc73d0eb128f607980f70051188e12b917512c1117e1df8c2685670fe40f683df051e0344311845f05661aca515c2e31609287658182e31659285e1ea964f287213824f7d5bf0fc127b63428bb493d71cc4ac049e98b36200a4f3c1070e6245b24edc0f108750b1e4ed82c7058a40a24f1d145058a43ea3f2d12722061f947b049e196aa4f1457f49df86e63af24eec13918b1276e8e282c32079276656a9773175916c60dc85b0907f0dd441f47d187de1f4249ec6a71279275e1ec962a8383166c0e047a1831a1e822fcc3fb0bf123fe1f588fe93ab036c54149d3851e2582450c3f91b81182e30588a0922b0f0448a49d187d630ea2aec1c90ab927361f596828a4b0f6429242ed8d4a0bb24e5c3e907d62e224e3c3e91495270e2bc89c2938b15e41e1822e93870f0c1ca49bf900227024dec57b078208ba4d3c369134d26ee07496ce9373166c5db49b787824b240dc96b2936b1674b4593c68eeb166c5bf400b8eea002a4d9c2dd154d26c63c1882b0b6d26b61ba9764934f0f04a5149a58e7245b4660868519a9268609c8c728b1f030498a43ab8b1e16a41d580cb1795267e924927f089a488244dc249009e012c1cc40db9276226caff893b1136573c49d80db113526765258a23133703a453c4805a5c220124ccc63f0a5526364c68a4a932b351c94e498d94f24f145114805ac12201246cc05b036e364a44dc89b12760f4c4c6889b25a2087c49d85ad07120e0c46c858b280229ac08284b7128e44fa4c6c40707ee041244dc5ad14d612dc0838a4b228a0b1c809488194a652b450746598c6e19623f2c0330fc91bce2c5842f09e9189e7db90d5036e42322b3c6f30a61108eacd8627058a22021d4c639087d0c3e37e929485ff4bac6d740fd87120a1a06dc5ad287a4d6406d933101fa50f49ac828f07ea51541e982b50e624cfc99e931b061e4cd436f826b0976226c9fd943105fe01e403a83a90ace14d217fc3f5051e0f4c17f933f08465154b44498b8af25dca4c4c4bb137526160dd90ce9307155ca4249818bc64d0a4bec69f228925de2f185df2e551bce26086f292eb08f44b8c8ed262925ae25d896d12d602724b6c047008613d24b5c06f00e657f24b2d47b12c9259ea3d95c106b5067e34d9276810f067c04349659d22258e1438e9d04fd256613f86170621255e2bd89558aee2d6a4a6c5ad096d251e1fb85a903de086c21d80ab0a2106c60d88f5a9287155c2b1849092834b7441392fa927f24f493e869f250d24f634d86a524fd18760f8939a857308f4701931485670ae430e82b292775d8c48248ef91de458249bc705066a1c32116c22d259d234e2c688d2921f15646d54907857a228a482c5ad14d657e2480c4bb0a5601f4a3b48ff87ce2e6a47ec5511381197e31f853082db197c0b648fb8e7a1d9a479c5790af62d12478c57b0aee2cfa477c44d227923ae414873f11cf331c63b94ad168d1e660c985a90f32518a46cc5ad0a922362471c8e315011a5e94286972515238e5078a532b522a2a470c8e111c611344e948e3a266116c7ab48e1a23a448c22a8f5491bb07c474f48db98fa2d4409f8ce291b3059c1a490589147228c064802886930d2450489fb026e293a46ac3eb2eb523361ba96f891970e2c301910e918f1674b8048c58c6e183c32c48c382ea350a301c8c50c06230a462c6031189069e0d3819f005123161ba8371156d230e560837318d123062cd8a78916b1564aab48af8a92455a456ca1d142e249c510435f85e60d7a451c8a3005122a636084ce914f3eb444e8f05241518ae09d862a9147191c9a7489f870e08f40499676913320cc449c7df2eb5035e0cb8892818b031406b4223877a088c2da4897877a23a207ec5a907fa4b9410d819d01f9224e0c68028911f1a1456d487fab8251da43dc3d72cb121e64769603064d21b611e9315056e1c8c70142fb85f6) (ReplayFast.packedGroup 6 0x2ac41718aa0979b30d41718bcc9bfb30f462296f5071d37d64ce901498131404003414b8b5a28cc06d814b0cff1cec5ec414b8b5a036c60440a9829602a4617867f188d375e398964c98e7562c70142698bd652520a5cc731bae041c1fb82690b5a052cac083d3080e320c647868518fa50f4329977504f2456a0a5cbef05be323a08ac2530a82052c10b8ed90229375e13480a918ed31ce1348a52989b0a0404496d693d32d1459e8b0713d22cfa505c38306491d4e50082df141509a613480a926ea1d4a4d2c6e914b91d4e2d689a484d302a462682690cfe08cc5a34269989a02a46fa8c73141e16b46ac87530a8609a454181071bae1bd453c8a5d15121a1437492a69beb31cc2d691fb146537be3428cc098e731cc5344dd787ee0ddcb86968c8e8b164ca9d8745040d31ce2d6873126aa283a626c0a9189a31cc6eb859b0af616b433f93530b6620a439f8cc701fe47ec6024c73989a02a46394dd78cfe2b3a670c59b094e16ba639c67f0b3615ec66b83cf0b6620a439f92e1111a1c84058866519aa07047558c0498ab1ba465a4c4d815219fc66047f9911a3c9438f8721016204bc3fc40a9989a02a46174c4d81520af61708c8e84030dac67040a99be20af41198b2101520804ba78bd50326375c04a815518a607742cd836113792f5637a800718721ba462e40a9846602a459049dd886e496a054c0a907fe16b45ea8c5d26a627725eac0a9078215ec6338c5d2e2220a439f92e103fa34b4058866505523aac5ee441198aa0b8c5ea42479c223132054c3ff0b5a02a41ec91fb156a319c9c28c591bea383c41482f326fe37f463982470d6902a61ff85ad0e7237bc38983dd082219c470780a926fd37be5ee8c670af637d4414873f25c237ba708cc5518ae07045ea4e0f9bea5d3c1e088330fbe100455a8369187137d62bd85b30b36314a15ec2bd1be10cc604b811c857b0ffc2d68df50662080439c8e0f16d22cec15e8b610dea1ba40838b550d0a4b0a707cdf5040215ec15e86f5000e38346878cab0d7e1f743ea92cf19e1383637482e119650af66eb968f074a0e6c15e4e01983a1ba45fc4201ad2a0dec0c8838d040137d670083ff0b5a1ce44038df4872b15dc1ca4e0b85ba2aa2700cdf525a2380454a8e011bea4b441f48dff138638161708b669c0337dc1e0857b07d226b41ca859b19f212b466e4dff8b362d5264dc2dd1935308e16e82e1184537f60cd8c989beb0b746fa4df999f61a1468c4df785c22baa198d2fd2ca6032c05f83309beb0b846124df19bda292a6f7cf191a59277650c88290e7e4b244ee8ab499c31ba46704ded85c22a226f3c3bf16293746020944e9acb0ffc5194d2f8a0244f25ecc5ad17b13206402882888bf0f0c22f47cb9ada1f2cb1a47bb8b161eea43cc18b2b1d03960728061001121b62a083aa8fcb3e8c7e3844d1f251bc61ce8c8085ef0e7409642f580ea4ebc2574291ae9a3eaa135d14322b2115c892425f8de2097c06e829105260f8406a867b264a549408397752636374417b954304ee044c07a82f503ee0df4ac8827904d610ec9c9956285ef1bc406e8291263619ecbba83e101aa4c94a92810705ee131c4368277022634bc13c915109ce1f948ad486d8de2097c339c0dd074e0f8420342f78de20f8406a867b264a54940838dd105eb06d42a4915084bf5d5c3784165abf60f8411e838310da21e4066825f05ea059212fc3832c0a0e9c96b416582ca514436a886d1aca030417b80910ce6097cb1246e392061b8a6f1c1ff025e227a6efc1e50636077a6e8c6f101aa19ec6e88ae719a237661c495429baf5a4caa786b486630b3c2ac8557043608641d280f50d6a0cc40964dd18de2201c1ff87389b9f4d3c0144dcd813607722f3c5390976179a4c4c539131137161ce8dee828f0be40a396149b8314fc69b4dab91ba124a497c48d1a6a24ba6c9c4931b251bc63788d149a6f026c97b46f18de230824ebcedd18c11bc63788dab07ae275c00e95bb0d991bc63788c20864715fc17994c9064604bc35d8d368de31bc44eb887b1b551bc66108bc31b5637146e0969f0e262b9c657817506da1644b218b6507965e7c68286d528a2199401586f10976381c67a8ce70952350409784f709f611c423c83830a2243026e2cdc11b562b9c6578c8d2c862d9409b8e072f2937066d5837d07e635ea6d5cdab19a119be1f3866e9b631dfc2a696b09b5734541718c209b4f0a5c9a54d9f87ba4ca23e2c8b30f8a361a366c6f50d9a32ba6ccc2dd18c1364e246848f086211a40144d9184c652724ebc2df18c1211609a884492bf0dd44af462387f2188a44dc3e30b2a591444d42d985b20a4434145e78f325a4a2c7c12f0d761634ad7420181e2026c34181dc829f026c1c085e6828b0e1c0a240d187be053c06882012b8a050c51e41458b1e05144eb4d87878e55126c2d5cd2c1e22ca6c0cd7501f206240c780c12b8935f612b94cd13a60e046be4d7f811e00a26bec0f701e63764014458f851e163a44fc53f03c11a0e0a2815500510a161ad95370509163e44f858e8d030e04a7f45dd8d061a042ee4d77a99e32324b8c23d070e25c26b3c5392a1d1d660c087591add1f461b587d0954712e43ae422780160502112c225044e1f322e7c5870e5e173a454c4b911510a0e697828293672a8c4d98aca9547)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x590c5588aa105722dd45e28afb01aa2aca15ccab115420ae44dc8bc90d9e18c45bc866501aa3aaa559c38311d90ae6b218a2515de2bf406a8af5259e20a41c18eab25c2524c15c4ab1954205945bc4aaf81b62ab65bc8aa185be2f1a483c3cf0b3a5b3c4839682952f0f3c1c748059452200c53042a387b20f0c4148833054620120c1c9bd06c2060a547c2dd183129d60748c1294835b3c0748cc0932723cc1f8859d2d9e16ccb4180e910522cf465f89930e7e36dc05b4a258af215ec57e4a03823257bc08e49bf8b6626de414873f25c23c643904987879a48741c7494f8af615dc57b49178af215dc68348fb81d229d245fc5790aee2ee2004c57b07e21674b4196cf0b660184071882925c200223a3c2ef0e8e22fc119891711f60b844a78cf90af616749e280e925ba5c0c253802719d1253e2ce8b67004e4b749e28b5291f70bbc47d8cd30af2253a47dc2ef07e2167442288fb0af65a0cb6785b300c2038c41492e1197e264c004c81f0011245e3a382ef117e08cc48b8953130e15ecb4280e919f1261e5a980e92d0a15dc16e8b570bca2c424a9c2e105dd245e3a382ef117e08cc48b8b430af6253e1f896cf01d232f248bc2ef0e8e211466048fb967a21169e284ab2d151d1e05482ef174e0b845e346cf895612b45d4441188220b8416e8b7488232e8c16f8b6e872b162c69d42ef829230ba156c12f108906061f7859d0af216ccb4196cf1052060439f8009013e22320c1c3d9190222ea0afc8fb1ca105260a48395030602a45c4815f055a0e14acc8bd50a72026c97942ad8b3a56645ea82ad16420f3c1c78c58855b0e140a897a11b9a02fc06580d6854316b4bb5415f872a057c054814903060e545c4838507a210443f982a116020f3c0ac859d0af216cc413882925ba4b84603871f05e61aec15686ce85432e24208838507a2245c1e6859d03d615e438785b310521cfc9708c0703fa1c8417782f3054228e41f78746922f1fcc5014411944a16741e6838f14810e56054814903062e242ce8579036a10441ca894f18862c741f583c3004e0e3c96e92c70426241e05b873f105222ea05bc061016e07ea1cac0a90292060c2088b890b3a15e42d988290e7e0e5448383eb12a5241e2bc8b19079e07f40fd80b1025e25c21cac59d0af216cc41492e11b961cfc38c83951602244c1e19685139a07f40308729813e0022208c41104130f6c0a8820888232e24208859d0af216cc41392dd105228cc1ec89d50e52241c1bd95f11cda1aec4a28b18920f036c36747298b3a15e42d9882725ba28cc4ea8db501b620a4394837b1cda280a394c729186110462088b88917f2754519441182a216742bc85b310524b842088c431a5a245c51986650d7636b2208c59d0af216cc41492e11b964b445124183829202a40c18b8918ce10441e8953317a91046b3588d308220e145258b21117e47f499648bf8b3a16cc414873f104e4b741c28bdd079607ec097884507de30e40cc8dcc908b0e14108816f1b99089e01a82268e5322fc54144118af615dc58d431b87965d1405981fb006a21120c1c0a902921044394859d030631146318c5b07d60c6c58f87d1143226f461b882905c60d8439f8bdb25920f6411e812f29910c6e1ed8151041229220c1cc650292311c0c185ad23f5060eb358907063659ac48385ad06f621dc5c2857b07822864b4289cd10520b8c0b7818302fa1cfc4898de3259200d4728809f11f50c6e18d87d70fba4b743ea8db514322c5a483c2e317ad22fe45f87d1147122fe58d88d1162d1ca65be8b87170259ac578857b143220a439f92c92e5204bc058897116d910460a480a917121ca46318c452a9e10441f5859d2a7e2c7c2bd89bd2d0a0d841b582e301c230dc5ed82f30136589412e83d9120d104606d84108eeb0dec0cc86ef06b6193429847298b5a47ec6328c4705c62f7218dc31b0d7e2e120a4c149185d0e5662285790e9e0e52208cc4518c60b8c5ed43959886372c5e7431b979a30c20a4c0a902922ad452585ad17120e543988d952c860c6a1cac39502cb059440343958b3a590c1ca86d50636261c0978b210af616cc414873f2e722f7218dcb210af60c6a1cac59d164215ec2d988290e7e2f7407f8c5886375dcc61c426782ee34ca0afc0db25aa2f520a5c99d2d9d0526054814b0b5a052439d815f04ce0c6c6d28ab5072a16741f585b113862c7a1cacb8706ea446c3ba89c307ce0de45bd431b86362a5c5598aaf0b3a0f0c1c7431b971216741f589c318cd099e0af83d902922df45568c450af222fcbb9882918620bcc1338da516320de46034267955a2df40a48c450af25dcc618815f187a4e141848b1882bf0524133815f06362db455085b116022c745478b1e86372df46218bcf151e3112133c26716da16741f58aa117ba270c1df839518ad099e5be859d1bf905260a480d50cf63aaa0a4c5ad26a626dc2d685911b3e19c41ee87390e5208a49a982090636311c4e58b89154216740a48e6101a6099c4e0841084cf167441392dd258e4f9448f821302de2f3407082670dde3172133d57706b60e9c1338dce936f26dc4df8ab1154216c45c249bf96fa30f45bf859d137d26de2db8827105220cc96e873f0fbe2dfc5b692c7154226dc5c2cb0105c62c725bfcaad179e30f407f8b1895632e142558b7e9543) (ReplayFast.packedGroup 6 0x17de0c289d08be334ec41445ed85e64c1428b86828a9b16744dc451783e631a228ac80514cd011603480450136011403482639aea063c0c480f90926044a07dc44f227901161fe80690a2a0bcc0c885f706f64c14a2482632d1e4bc4b4a856101f61a0c0ee812d0aaa0114a4e83268a2b0ff4034968f0a232a0c27dc6f5134a001a034c069060201ec27d890489fb0a3c06e4319800e4294280912e82c701a41ec830100f60a3c0b185ad06321cc4aff851109fa275406d8eb911f638f452345118b5a0c0403d816300d20c6439895ff07b20a3c27e89d50b323ae471e8a47174e2f2447f89c289fb0c0403d806909f70a3c06a931486330a3c8fd931b0cf60c64a0c435f84c60d7a25ecb6f130e2e7a21fc16f0bd910ae1f78ac48487166c5b84161966615d45f8411f8cfe2b82034c30100f615345ec84ff1c7a38fc4828233015e058c2d69157115e131c2c58823097601a408f914b1ae6058464c814d010e147428b851b0a224194003913d08ce18d412185f10856458413e827b282a0c9c33e84e7091910ae3548451193a2d3c4ec4243a29638f471f901f0232125c032848508ea10fc89691690fe2181c225803d2a59047e034854d17b216b4482830100f622bc25d8e3f0b16455c71e80af057e043c088901f1fd2027c0488161023e32640a684430a3a1444832913d097a119c2358035076e13ec88386d704b60692034c54d17b216b4482830100f622bc25d84c722ae38f471f8f6500d203dc121914b023a124c64c85170a36121489e912d08a6141a121c30100f624142a68bd922ae16b4457806901ee3d9471f858b098e38f405781611932110c288913d08d6017c896844f117901a67b2858b098e38f471f84fd0236044c8b4846f08f64eac2889587225a1454858913d0066181c003844f00d210aa05cd791017102be14a80f308d2030c0574161892600a42188161012e090a4bfcb5f1b6a2ce24a6c3cb2f3d16e62dc868a922f4fecb6c49058a9a241247dc1ad1e1e19fa467d48d10511fe69c694ec8ea7114c92847478ab2587215dc2d505a218ec15d467f89fe1bd4a1d80068aeb0f2c2bd81fa8acf0de4a7f41638a9a058c27f8bd88a9b16b439c83011da601ea27ec11b0902044a0b1c163060201ec1fe92d6887b253453584fc8573159c296416382c60ae421e85ad0cfd150e07c83fd03de0a3c1ec85ab01aa376c467443d8602007403d42b982c60c0403d801d05710dde57584ab15b5058e54185ad02c61cec48241638b520c0403d83fd0b5a086c0f787130b22367c2d6873922ae14442368a6b229503fe2558a7880f7058c96a807b0ce60bbc05484ff0dea06b42d680ff06ee35642a18c79214e001c280913126e61cc42ca8d5700f2041cba44377953e2a542bd83f12d06061456240ff953e03fc96e88271ab62b7c50c8d591529099e6da818525ba209cb88854d1a4903fe6da89f680f719cc0b182ef01520f442d680ff1582099c1f9837700f6588c21e86d50e62365221ec5770af615d4a9d8b5a84cf03fc21e8d59158215ec1338b3a887b2b042bb8267195103fe96a84ff0b5a06b437a8bc701fe1cc45cd81790dd2437a07fc0ff0bca279a07fc5ad01fe1c6478f40ff8e8e253cb888aff179220a439f880b177603fc8c0843d16f11d1e9688aac854716b49a941638ce6166417780a90ea61d1c151816307d21fe41708a9303062ba23fcc16307d235643fc82e1122e27f4b418185061232ca3fcc2e11539058e5658a99159a058c56342a38ff24b441518ac10b6215e470242a387d22894b8882e115f60a8c5e247f9a5a223cc5609711174a2bcc41483cf0e7e4b843fc47538ce60bbc054874713661d4c47d89418af2308c47948fb958210423a9c9b3082235641f889a925ba209c5608d5b0af22a3cb8c47478ce613fc15cc5ad0e720ae2283c05f117901ee09783f10b3213fc56081770a9a350428383610dca55dc03d93b28ce70bbc05480cb177a343c4228cf0864b590c54142b9904631e20b2cc2702ca2c52156c2df16d10a8608d8119011e124a0b2ca971835052e50683251411032e3a3816505720bbc0a582a1070a19cc46983850196255c3a98b6907e21674b6785b301d20ab4608475391a60e1406589570ea608b41f8859d0b660ab4609475392ae08b45aa42ad90521cfc41392dd07960ab40fd40cbaa9e0544b2980bf0196138406b808f03b9052e17782b902ca54fc2d6814b0ea614e43988a6b096e49ea3a9c0db16b21d4c1f8859d12fe23ec4a0821292ff08b453c414b8572059405482ef2a7e234c4ab814a864b200c50041658e8e0ae419282ef2c8605942bc83f10b3a5b3c2d980e9105227b4558897e93db0f441798377180e2d520b2d643155e27b4074816519f52abe4f680e9155d2ac6bb98ada955f33e416f8c1293db16741f8821325ba209cb6785b70af6266e5a884ad16d125fe651897f00122cd2192c2ef015216b40828a6b096e266c809414b87e2052a15cc74705de02a419282b8812b02546bf49e785be2de2192ca230b5a0c9438c89e7176e1a145e343258b5a0c945e289ed13cd0c961c2867306491b3e29981e4864b54fc469894f137216cc414873f15fe2de4ba283cb016207ec09795c9070a234c1e88407074a373419083252b161c8c9ad846901ae12bc04a811285731d1c17780a9155e)) (q (ReplayFast.packedGroup 6 0x5b3c074806907a201143f98053098e06d40a595f10d760584ba38a7682c328d4500887d120d052e1f89683030a296c21f8887120d014e029830100d201144d5814b10ee009c0a4867309fe15ec0f182dd02c9014e1808069008a26ac0a58877004e05241f884c70ce6166427f81b52d9e16ccb4180e3104e20a40c292dd0e7e014c16e8b3302c25d1405a818680a701a402289ab10ee014c582414b80d201142d6838514ca0e946bd40458602009c05480690ce6166415184bd008a54fc57b8aef10062bf2022c4bd00d2145c02283950602009c0a484bd054619cc2cc80690b6620a4970820902960b744f4414b96262c344938b06808b0c040348027029219cc1ca804506f60bcc25e82a30b32052c28a8d6b05ba1aec4a28a34872b0c0403484bd0a2e009c0a483f1054619cc2cc84ff0b5a16ccb41882902de06144058395025e0544acc8b3911522cda28bce6916b10116022857704ce295a022c3f12d0601140c282dd14a912f601382a300d259ac4aa83010ce605242cc80a90b66209c96e89e0887f0fc4b418185140d0a8e180802701520a8c21e8aa1029110f6180802701522de2151c30100d20a8c2bd80270ce62864414873f2e7204bc2d684ff02920fc4b41816f072a0b745204395870a227a151c301004e05241f8857b14ea5b3a029c301004e19cc0a483f10af65a0c0c296cf01d22fca022c3f12d0606145134027804e01a4029804513562bfc03484bd052a10f4151843f004e01141ca83c10af6145c5cc8b95136e5c4228bc57b0d7e1f743ea97410b650e5602984bb00d214e4151843f0af6009c0228b9b0d7e1f641ca8bc8897b009c0228a22887f009c21f443d804e1b5a1e6cb3904ce2d7a1c7c09b2d450cbe39f80b6854701a40299651054508962568b4883c72ccc1338b40830f084c1088061024205043b9873d12f606144cb40b7a5ba1c3c0f58213044a02da013c06900a60e3c4d596510b3a16b401381e3052a10f40c3832f117616741e687d725ba4bec4bf43cd85c619fa197c8330fbe0b8c33f85790799061e2ce87f10b6620cc3ef8517065e061a14ac38705e6095ca6693052d8e00a4079829512c110f6479859d097a16cc4138829087a4b7497085671b96324c6da8cc88acf332c0c28c94897b2fc41338bfe83c759449a9402780d20e3c04d838700a626ac2ce81590a72234c31a81e302de12f496392dd0fae159c17180270cff2d9c35f8cb08acf4b743eb80270a2f2c4c35f8bf6897b01a4b2880531356234c21e859d11e616ca21ec59d104e20a496e92e1258e08441f78c93192a2ccc40f8bf082b70f6c1c3815b011a53221c7c38f0b5a10f220bc6650056120a1c7c13500a601a44698a8310ee209c96e8db514b904d653585b680a7014c20b8045071e12f409a8517117e51142d9451787fe20a497088ac82b70e1c1ed82f3299a145c982815b005112f61c7804500d204d4b2884bd1749105e1048068871f01a40298209026a3b4c1c785ad0e6a14fc8ab438f871e15dc540438f871e159c2ce85b300d218d41df841714b9159e7698a68871f04d41c78ed3180911862bc857718310e3e2ce8c1b184e117c1c7435585e6297a09ac0692cd6014e022813500a62de20c3cb0f02cb099c5824053826a2c5409a816507ba11841e0859d0af616cc41987df2d660d84414873f25925ca401a9685013e209c96e92c7024204bc0b7806100d206d4029818709fe0d545fc4187830e1de449c874088c304d433f8c04826b1184022813505c62f1a230c135087f01140349651174d0d5617983f91b3622446c88354826b04d421f846116b510fe09a82e30af60fac1df859d2d0a08bcb4180e102de0a7e1b58567196504d609a80692ca22d1a09ac13500d259446634135826a01a4b288cd4826b15ec2ce85b3104e204c0349651026a0a7c64b837b087e333218dc4ab19810a7e2ce857b0b66209c96e83ef1b6a0a7a09ac0692ca20afc0da84ff026a0c6c1f28823192d0c6e2ce857b0b6620a439f96cf2d0601844d1831a826b15ec2ce85b310521cfcb9c81352e8a02d41f796cf2d06268c01184ab048632e231ac3f9104511862bb83cd87d60efc2ce85b32d0a08bcb41883305c603841b0816f0fbe53fcbcc8cb2853f209c96e859d0422084c030857b10521cfcb9c81352e8a02d415f81b5132e008c18d84ab196e090e414873f2e8a02d4b9c813501661d642304165808a0a7c0b28b73008a2ddc1218045152e2bba0b2c29f02c90cbe1f583cf0e1e16740f585b32d0a5a0c41480610e7e3acc39481fc853f0a7c022832f079a2eec6ee8829137227021e6c0692ca20cbc14f804509790cbe14f804517910a7e5ac8069117a23ecb2883cd0b3a0a7c1c78b3e853f16742d9882925c20f3439097470e1e209c96e81eb07d65a144e292c7053e03840b787cd0ace0cbc31a48fb8b3a16cc41987df104e4b740349651168a0efcb4292c701c205bc2b39799167122f645e8b59079616744df48bd96b222f42ce85b30796209c96e9685258e03840b784170ace32d245ec0692ca2335a230c8290e7e20b442787fd0ca6118478c8e8a915f330c0e08cba9047095c75b48058b3a16cc41481eb0e1e0f3c1c78eb3120d10fe17988a1087e297a3f8c5790af62c4a36bc04516f119feb2880688c6b1b0459b41658b3a0592303c4d70905) (q (ReplayFast.packedGroup 6 0x14005857b0295002e07580050222002c1f5859d0b6620cc44981408017131c005857b093e131c005857b004e0bbc4228b28801716740da9685139a16cc03088290e7e0b8c005843d25925ca4170813d0266027c489815e8223001405b8410800b03ac01381f7000a15ec1e48b2d022216dc5a6857b094e2d4a1e4c0050af60f2424fc11108ff08942db43c9804e2872002c3eb0b3a131c2d988330fbe0014bad8141804e2cb41e48bea800b16742d988330fbe20a439f83eb2d0605bcb4281b505c6002c21e876325925ca409e809f1ca21d9c00286811239002e0308027143a24649649729006a04840a0809f001507de05b8bc703ee12ac05b8bb683ef16dc41987df087e02dc0138b8d0ec62e5c04d81f6887f0b8c1e6c0b716f1090e1f880e9094e231a0fbc2572d4a0e044ac82d481d703ac4788027016e07da07dc4ab0b3a090c2d940eb81d603ec1e683c10af60fac2ce89bd2d0616cc1b0816f10521cfc0fd812f093d0d8e1b185f6879b0f341f5859d161a15dc2d9802711322c0a1e6cb5b0b3a27041e683eb11310f362ce8027165610fc96e83cd165110fe41389c0879b167401392c7278a05bc17789c1077e20cc3ef86812f322c8a088c82710664b743ef92c70ec605bc08840fb879a02dc07d441188222db2121c68f07de090cb6743c98b3a15ec1f5968302de26f417182dd05de1a041b58c6e81d702dc01380eb11e207de90e843e81d703ac25281f7079a16741e480eb094a07dc1e6895507d6167444b42a3816e2bfa0fbc0b701f61674151857b03ed10fe47585b2879315ec2d988290e7e0f2221ec3eb0b3a0ef4b41822f02de0d8c08843cd816e2bfc0b28bba83ef16cc414873f03ed0f26793882483ef3c9cb9440fb804e2e3a075c0eb01f504460a58681145632ca07dc5ad108103ae2db88330fbe20a439f802701d6239c2d687391c7a14fc10f83c903321a0408395c522da11fc088847b08de1dbc7b2912d2b0e03ea075c5ad0e7238f429f821f03ee5714088847b08de3d94896844f01d644f21e4c763167652b45fa82e3194d0e5e0b581f128a507de0138c7c83c7162c2b984690f75053e29c84bb0b52064c29694790c9207bc38993ab08ce07dcbbc879909064ee41cd93d0816f02dc0a781e3150614e425d8d2b14d2009c5298371072e1e649bf4397918234ac3c28a0f14d229741f389bc85ef166477a8c2684c7009c5f741e385ee0fdc2d6826303c6053c52e42f7829e24ea14ec3670dd21fa2113c22716d5078e27f814f065a13ea0c3c1d31af505b615391ee829f02dc32180e70152053c0b685e703c631741e4870f16c232ac60e965d03d2061a0f1c0b701ce02a40a7816d0bce19d42bc8227194a3bd42538c9e82db02dc0b681e30bce34420f1c16d09fe1bd414e8cb482db0bdc05b85ad079a0e5c0f1873902da33321cbc3cd01ce041c2d681e309fe1bd439c8cd519820e5c64b43cd816e039c08385ad07fe1ce41e6870302db1c4c2c581ef02d90f3627f86f51c1a001a1cbc6850dd24b0a17bc0b701ce179c5ea4189873a39920b6c5a92d1e064c29c84bb0a5a518c9d5839b0c9205b207fc2e11a3102de05b843d1501022eb5e808b03121c74167408b87fa155410d81430116158417b40b7887a0e5c1e68397016e10f42c98a830cea12e425e80a901fe2a2c28b8a6881ff12f40549667025e15dc7508a89101603fcb9f4397887a359405b843d07fe009c2d683970dba1cd421f8a8b0d9245c228bd53b0a2b04bc2b744bd901e29a221fc02714a510f632180b687db4e8c7504165a95a1cfc41488fd0eb902de0b280b715010f366958a6882cb059405b8027079a1cfc41488c113810f36a568a52872b0fa45904165941e02de0b280b7041231620b2c0b7004e24ac04d80f90cea2d6c2bd8c870236044c25280b10b6a200441240b781ce02a405b94ad0e7e20a42bb81651a560e520b2c0a9295a1cfc3ec83cd02ca5a6405487630bfd0f3605494ad0e7e20a42bb83958cea16ca05bc3950aee02da1cac39516c22d1cb4783e501ce02a41de8dff0aee23a21cac0e7004e356c414873f162a239c16e8b208547009c59842a18dd22cea131c37f1af5089e1b389348413306c16f8d088323307416f8d0e816f039c0548d2b0b5a078c0c88b5b016e2c520c8cd2b0322370205bcb6116d62cec36483670dd202da0f1c3d7265d061e1f682f110cd05f617883670f890596623816199aa0b7c602414b99362e120a4c385284d039e04d826281c71cc4ae440b790b25d1a029c0af054203dc2499633005101161568b14804f011405b80e70602009c05480e300a6289433981492e2220a497082dd02962e946e58ba282970c0401380a900a62bfc1808069070a0f4401386730152038c0298a252e2220a49968ad31791039e029843c81c70c0401380a900a601a402288770ce613fc5d540b7935601a2029c069008a26ac05b814b00a60c040138941029102de022806913560c0401386730b3216cc414873f02920fc4b41817d104e5b3c07380e301d2052c0298045098e01a40da816107e20c0403481b5161636dc05b81fb03fa24cc113416185ba264a0a5c30100d201143f98053004e19cc27f814b0af215ecacc83cc82970c040348385008a009c0a483f102b25a0c0b78dcd0602009c33985990b6620a4970814907e2) (ReplayFast.packedGroup 6 0xbbc5c48c39095a0f1c0b2868f03f631645ea816f025e14e41c481e080c300147948009816e03ec00281b500c203fc6238cd519ae268c0048ba681ff15ec4e5814705de060c40280fe828f272c1b88225137a16745e4406181f6001403082f719ae051c26685e719990bde002806101f60bdc07f83e926650bde633802118a5060e5c781830b320bda0c1cba717922e3c4e58182887f0f7c41b43e187d20896bad92ff2cb9084e1bd852481f7089407d8212844b001410980d50cf63762109c00525a2084a111c54f087d084e5a38b6904260f842aa8225044515562bc80b716d50f861f0851785c22c821f0c0051b022bfa109cb6907c2145c0028555165e254c2ce83eb0af2235c10980e1051e2ca496788330fbe1ab44b0836b164515561f0851712a600141ec859d16aa12ac5b583c329c6035499b43e1800a0f8406a867b264a254a28bc00500c22bfa088c1110f7513ee1bd85ec897b162c6c9449f87f259c220fc41f169511862be88a8887f168c3cb415b82a2056a21ec57f2301032e27f80ca879b0f543a243c985de30aa007c29b001d058e0da816280f70c0403d42f7860219ca131c947116103ae590868516a902debac800480c336040544005800a003c6124005801e303413180b70b3a0f242bd84ad0b6a20a497080050e321f84030858b0792003c01380eb0a722f9a002c00f184e00141eb8005016e0f242bd800f182608b4b2c8bdc84c7009c007826305ee13345f042f78792098c1e780b70b3a15ec030800f004e12b450c86312ede07ec414882d0cca1aec097873f0ffa22340589423084a3bd45f184370ed1098e05b800f05ee302c133826285ef009c05b83c90af6003c2568a19104e4b746da826305ee2fb2131c00507ae02dc002800f17f20dfca138bdd108a304a05bc3cd001f098c1e4800f004e02dc2ce857b14a61d3c98b40b7887a0f24131857b0b3a003c2d9882725ba00141eb8005016e59644c6443d801e2a2a1e4c005001e01843f98a0e801f00142d680e3000a0e2403080b7004e0f5ca13800f07910a7625685992c5a0a72131c26301f60012208c7312ba9098e05b8263178d0f2604d828904fe190437c8656801f026c1eb86f90492003c006804b2df5098e13180b705be2e22131c87b000901860308c1b04c6018451b426384c6590c002426380c2098c0b28061162908c61e383c880c301841188a80878b0a9c8a7423180c229bc03080b7004e0f14208843d0b3a37241188a8a887b15dc5288a7f2e8e21bc3ea8ce114990f161e28061016e009c5118a5314d61674b33812f0aee16bc414882b10161d447508a8315121b1c329884d0e0a0d841b386e52cce050c9a880d90f425a0452e4411942a28840108a1a879315dc09f81fa878b018405b80270aee51142d988290e7e22021d7c6cf03cd0ab62558cee83f7167446785b280c3001403080fb8b5a038a030c0052c8603ec0308b6902ca3422030c3af01f600141eb8027055a56ec1e2857b0b3a16cc414873f03f605944e48ca911b612b4329806119dd0ab600283d72cb20ab207dc3af000a009c6478c8707ae2cc407d953318e103ee2bb897318fa03ec64143af800a590c00283d72b76009c05b894f171e2eec5cd836705e22bfc5e38d870f861f549678bb6855b0ab459043638d8e0d9c3e5434d83324bda111c3eb0b3a088a0afc3eb02bd091e2cc88e883c732441b18cb480170e041a6400580160014534400b8016001401381e3026907de1f1963f0ce20eba0f1c8330fbe0facbad8a52838324c46ad40b594f22a240e08a8a801702dc5118005800a02dc0138a3b1b1e59a40a181f7243a5c640058b6f17be2fec6018bfd2bd6219443792dd0faa4f142da8bcf094a014a005c0052cd228ec0fb9719016e4874013800b03c602d4123874f2bd50a8e3ea85b2816b02d466941e3800a363c0a196bd01a6078a123c2a318e907de0028837073e363c0a196bd2cd2034c51d8593016e0f241f5824708c207dc0708a3d118e129408e808f2c3e0422123c837073e0eec6c781432d7a59a40698a3b07d61674208857903ee038451e82130f264b8438f82dd048e1b24177441183c60b8c16e8c62879302dc0028d8f02865af4069841103c702bc51e81e285470b7c17741f7a69e078e014808f0225051e0b28cc6801733144578bfc800b002c534800519aa002c05b921d19ae0c6cbce8c04800b002c66a800b063607dc00580b7243a078c2bd800501c2009c2d688c70b6a1d5c1f783f1105205bc64b8c470e7e03cc07b88e70496051c0148739086226242bd80e1118e32e41f88c4701ee3304666939312dd07de05b800b174d078e5a3800b83c6001400580e10af65a120c5c18b028d078e00282a301c216741f5821325ba1f5c013975b1661057e2ce88e8800b0014534815f03c600140138a5307d616741e0857b11d1078e05b80051445057e0028a0e8297311c65c82431981050665c84a71981045e1e08116816b0b7c62240b38ca601862bd859d0b6620a439f857502665d1405980b510561d44416884f07de1a3c1b388c700c224dc385874b0e921b1435e86e70bba1f4c33486aa800b00140a0814b180a15ec2ce85b310521cfcba280b12b89052e0028b468283001405b8ba6822307cc0f140eb8af6009c5f68be317ce4b3c25d85f0801702dc21f8bc6800b)))) (q (q (ReplayFast.packedGroup 6 0x590c06982b319ae0e6444d812f0ace06fc1b080832cf503fe5348a8b00f6058c02292d1113616dc415878306e60714041837d2cf5032e1ea869481530fd41be82570502083c3c5934680f702a403d800900d22afcb218009008a2bb407f8acf15c2257400e8a9e80f727fc054804500f6032cb288a52819701140028831051e0f7c09a81ed14a62a2c53480cb02a225141d8808d1bd501ee0228005106204d405484ad00f63f641ca40a9acd202a423f83e30e2607b40228005026a0a3c41880cb808a294c5118a4704ce2972054d66900f623044ff83ed026901ee03d858f13fd01ee02289ff150229a40028577077a20c40af8a22808b011403d9643022901ee06580458262011403d80a916420b9c62940cb8262011403d80a918ca311c6298a051066292c3ef966925a21d8c2ff8253019504c60988135008a2ad209ac00500122752098c07b028e04560228a4a8197011403d80a918ce18ac62c40b790da0452022c135026201ec05480b701961c64abc85ad13d6011209ac13100f602a406580b707c215e45278b472d3a1cfc0a0973e826301ec05480cb02620f342668324826304c406585790e3202dc03d80a9026a31ec3ee87d52e2202d443692d1032102d605a89d5146d04d69688160826301ec05480b7019618ac9688208819702dc03d80cb07ee04c42bd807b01520dcc68f83050b2e3b32098c183019601ec05b8135029607bc5b58dff16aa1c4c0988b6916c212ac2d488b10b6e4eac070882708c61ffca8e4183819601ec05b8135029606d4054830102ce088c09b818312ae041c82f894b065e05bc6904223826a02dc0da807b01520c040b38b5b16aa04ec5b481070445060e05b81b500f602a4180816711ee060c5ad8b55020e04ec111c68520bd052e03d80a9141e2174b4e8a890e7e20a49678a78826b032cb2192d1146e0b7c54440cb816e01ec05480cb026a0fa41de8c7b0fb21cfcb4e8b5516a2129c4d6413580f602a45a38a4f1a3d032e2d680cb2cd21cdc6fc8eb4819702dc03d80a914d231ec3ee87d5026902de06580b700f6008405440cb80f602a405b80050012150a05bc0cb016e052c56783e9159e2a542bd807b01525d6c56d87dd0b360a8a0a5c0cb016e2bac0a581c185be2aa20a5c0cb016e2bb403d80a90cf6052c08b977515c222c411f89da8297032c4ff80b780f602a41808005001227540a583ff07d202da0a5c00500f63ca40048a68819701ec05480cb0b1e27fc08b854107562b82065c07b0152032c2ba8adf03822b841e68acf05ba4b4455440cb8aea2bb4b3489fe80f7032c2a68595001201ec5c78a9f0296347c57f414b81962edc2ca800900f62e3c54f9643174e2f1c4e583bd1555032e2ca800902962ad41778c5301962c842bd969d0e7e20a49678c648197052c2ca8c5300122ad41779643188e30ec3ee87d5019616da0a5c14b0b2a15ec1f8859d001201ec11189bb1a3e320a111caeb045a2b6a0a5c14b16d221145aa414b8b2a590c004807b029616d415e83f10b3a0ef461d836f0fba5bfc3ea80e919f22aec66e414b99aa37bc660814b0956088a2dac0091bed16be576965d157d02de5078a69016e294a2caca2314962a244228a7887db1fcc2ca953b150204bc1f6458fa70e00122c5c39f269d15d696880048acf26c4ab7454f877a26b42db83911052153c53e82e3145d15564f989fc87db15dc1f689c0818b0e0443c80c5032a5a022a7c7bf107d150e26689d4895b1334510447f920a27d2208c64106b50a861508b60872b1f2452e41ab80de06aa197c3f72b610bde546829d13410a7e3748c96842f4e4c7a48079042d0a7609b813b167d04c608381830262051c05488f7001216b414f829d16d50a7e27f86f516421a141508547254d0a760a380a911ee091e5a3824387ae56ea098c1470152060c47b839502621f743ea847e844b19ecaa94183828e02a447b8b68828f002408b80a9157e150c0134117822e00245758adb0af216642558ef4822f002408b8009028e2bb454a83d70af6060a0a3c0090b5a1ce40a38807155207e656782e315d5060e0048aeb15ae0a74add8ac4830316c45c74115906e0e6c6c780d3022905962cc89c10aee1b1c9d196a6828f002407f4117acd22bb2010cadb00422b5a07fc4cd15d903eea1d8ae081bb037425384ab19d1037666d84ad19ed032e25384ab189102de1e3857b048d018619787d8801300142d680b7051e018400280b71b02002407d8cb9175e0fac04d8d7d022e0dac64f40b7801203ec2bd8005016e0f4c6258ceb265e2ebc1168cdc816f002465c8c4b05c233aa007c1070bb1002600285ad00120a3c007806187a60374208400f800a00246c080fb001e018425680b70b6e20a4419873f0fbe032c07f86bf134613f40c08cd681ff15ec64b83eb2e524b24bad80b1025e25c463840cb801235f400240b7800a360407d8ba70b6e20cc3ef86bf1afa2e6a030c57b19aa2f1cb42859d07d65a0c07089bd02de0dc414f8c8e801300242d680e301f60024002976700c202dc2bd80ff095a16dc413882925ba1cfc065859d07e2231c10880e102de026c08980b103f204bc1c481dc81972e6c0a38b8f0ce6032c38b4147895a16dc415875110521cfc329857b10760d9c14e975517761c342c78bbc81ff03ec2bd8bc7048633e205bc57b18ca) (q (ReplayFast.packedGroup 6 0x1a07fca6909fe002c37a803900420dc407f8733022a32d4374920904562f2208ac3bd0b42078a07fc02110920e54511400b8072008407f800b0e321ccc36e967e81ff0fe4af485892c7a054c29e82052cea1ccc1cf85cd0ac213d4a30861f0db64cfca2a400b80162a22062c6c7255a0764903400b80164b44040400b818a335c9a8889b004213fca66838101b2024c982826105f6002a062c03900421e3427f83f92c02522406240dd800a345a06dc005178502e60028c20804300e4b36802114a502d69f8846080fb0014531807d14f502a60028c8c80fb00141008a5880d300146574021949637b401080390a5e29a2010c0a9004201a42c4807d270e359203ec3ff00fa2a02054c005143e00140108069015229149c382dd146102ce2be89508153001418087190dba32145228a7b06e20d8c52c810514e60e04816406980d2008405495d1025e1fcc03d8a80815301a401080a914c24e1c51940a98b1201f603d812f25960f7c519407b897215ba034c00514c6287c3f98a7b06c6438c52c4045800a318201cc005150d00865258ded14d22a2c2c9953b02865af4010872f1ad22144430840e804300143f98d0521c60082013c00519e9008e0028cd08043001465783631785002603c807d2a7100160028069026a011401383d9004204540028069001202d2010c005004e01a402296510b5a47ec002806900122a2a002c07b007200840118005008a323c059801d015223e464440b3800a008c0048abf191e0084022803901f215ec63b8c8301664b3c5f788330fbe269c4e98c7080f701ec0118045007203e41fe80210af600142d68c8f192213f45f78c8307964b3c414882b0e7e1e0c0fe80b1016631dc6ba8d7b022605bc5d640b3800a0b8c647407b8072008c0048005008a051c00e8abc807300e4010857b000a323c5c7807b015220a49678c828153008400280450e7e4b844468dcb1a3a02c43438bee80f70084002802319220f5c0048abf0af65dccadd8c70807300140118009004231dc0c08abe80470014529402180722cc4002c02300420014022807b0af602a4b4e873f105216cc2cb84130a9902a600280230012011454f8117003a2b8203dc039008a2bfc00e8bb516c1008e2ce8021000a002401c802300f615ec1e381fb0b6604dc41492e10b5d01ee54a8b3b13162daa011c59d0012011415f84fd00f615ec1e381fb0b6604dc09e813310522b14464842b15521cfcb679683104a008c1bb8ad701662baa03dc00900722a5459d891f25ba209c4cd85b680430014022807b0af60f1c05480b90012008457640a980f60f1c2bd8005008a02a405cd69d026e1cfc0fd88290b66166c33a8fe3176d02a605c800500f602a402284fd078e15ec1fc800915c23f8c56d8a9f0a9a07ec2d98827105620cc96e87510fbe2b5c46a84a7159e0f5c575865301b61c34382836117a1036e09785910d760c2c06d936e8173001403d804509fa002447b8aeb15520b8c1218ace815301142bd8009015202e4b4e873f105216cc33a8fe30a9902e60048adf15c208c47f18a9e80f700e403d80b881b71cb469a847921d101ee0028039048e00e402284fd162a0b8c5b4400581ba01ec06d80ff0af604d450c88290e7e20940588005008a16b40989359287a57fa098c0ff026a286441987df099a335c3b18cb481ff04d401c8227167501ee06e807b01b703fc06d41158c32286207fca8b2af227fa06dc0dd007202e65b580391bfe176a03dc07b016a02e406e800501b601142d68735026a133466b837119da191467d8381086e47aa06ec0b501ba15ec0228005026a2864414873f104a02c4bac867b26b103764ff8a6b1e5502e653480b915065a644ff85b1144502e647b89fe816b00e450740a991ee2a8c56f407b808a3f640024039807201ec0b18c8f00f6058c01c92d117de0b8c0549643007201ec0b18c76815300e403d816314a500e602280390172034c05788372c2219b2040c2e3146d00e6040803900f602a402280b5003a2eec5e3862b179213f41718b78816b02a405a8d0925a20b8c60d40b581ba01ec040803901520ef41b783ff0aee18ac6888bc90b3202d411783e719690376b3480818102036c03d80a914d6153a040c07b022a2a0a01cc07b0172034c04080450b3a02a41de836f07d65bfc07094172d661f743ea89d102e619bc1ff81f5057e16b439c89c50b6e03740fb83991a7258fc312820d0d7613ac2788265007102e605483ff12750206054807b0b3a0dbc1de96b30fba1f544e08d09055a16da01cd2331fee0204822809f007202e412a40cba64610b205ac07b09fe06d402285ad083e1cdc20c40a9819602a4b218719151202d4b2185792e224b444148ab7146d032e0548cd50196325c534831b0af201ec02280ff199a007420e8ba681ff1664bce80fe8197032c53440ffa5a23012065c07b015218ac66382530bde2e9a054c0a901fe29aa054c0ff015201ec5348a5d06ca032c54183cd136a288a065c07b0b2605e42db882b0f062f2a054c0cb01fe29a454180a9079a288a07fd64301a64d4466b40a9819601ec0b18a691516275444d859d008a16dc41392dd0151032e03d81b5008a03fc0659643174e107c66b40cb80f601145348a23019604560b28a8081ff01ec2db882b0f06209c96e8163008a05dc6b880e101fe) (ReplayFast.packedGroup 6 0x5442a295cb2d3230ca1ebc3691b42572c6334369896a0da4ae58c5318ba312c25484370ca65d821e6c5c722790da61b495cb02a214dc62c43c9878235221b4c3c90b4e0da410d83cd28f90da6ae5839b07ca0fec1eb8c39106e0da447a8b2087af572c1df8ab4879b0efcae58ab52b960f246c5816f0e660dd42658b2107970f04bcf43c9ab96311a1dfc3bf0a7605421dfd5cb18ba314c00b9393189612a421b95cb18ba57a461c84b50dea4f8a106c20904be08321dec10b075d0d561bc83548757194c48643998bbe501a1cad09521ba06e48ff4377a71e16e21b2c17702f22e5a001c1f101ee124c00142c19b66348c0db8dd483d356fc38d4077879a01da0d0c6c1041101de0f4852f2c862a0c00581a12a720fdc10d82c105ce089c2ab935f014a040c03b8969020e02a41b9837d22290b061ea956a8343066c0d0881483d314bc16040e983d2094c07483c886c70ae48b8432f844e0dd401140cd84be1cea051c3d90772256c05180cd065d0d7e49e893f0d421aa49584055818200a415b847900a90cbe1ce8efe864b0354246958b2ee90c6e2d18210857b116415e430387f21bbc1af42fb896a12f2178c3c11c9900160028b8285df00146bb42e7800a549216cc00513ad097e002825e8583001436642bd800a12ca15cc00519090ace00296ea855b0014b4f42a3800a2a6a148c00515490a360028c5e84cf00146894265800a31b2130c005195909560028af884a700145c54247800a2e82118c005177d08be0028cce845b00145f4422b800a322a113c00515cd088e0028ae2841f0014572420d800a28c2104c005183d081e0028c0e840b001460a4201800a33ca0fec005188107ee0028b6283ef001468041e9800a31fa0c5c0051781054e0028d14817f59d40a9818b0a7a02fc269809503bd078eb8392ee83ab056436a84f681e703cc0d39488810f059c0438544839706dc83241c5a0ca42c40db8f6483234c5c67641838b124bf408b4181886e12a492441738286005c27041658b4e51f46c6801482c708f41ec931505b253220b0c39b2a81057e48d82a705523faa09ec13f004502862c083c30e1e284cba189150f661f5c3ec86670e7e3c9409e83030f9a028405d876705c20a32072c0e50421056e31d849e82a316143bb413f82a204fc1718d0e82a3052c09f815101ce00146cc4151800a097c0548b65000a5bac9998d168297056cae595e9027e1bd40af814b02e605420a5d5e902c22da4ae582dd02950586af480170a7a4e4c0b0415f82b657a437a95cb002e323c9c9816282b7056c171813e82b704fc5e38c8f0b421f240af8cb30a7a0dc41df89d102de34da0a3c6f51b2d04fe00281651a1a04fc0a3818302ca0604ae5815a830334441b88b61262e21c43ef8a1317790596002813f02ca345c0b28147027e060425a8190837f21d400341918e661744551853d1a1506060b2813f16d505960028183028e05940c082e1184236046304181800a0dc40df817d800a2d920b2c70f0306051c1b8813f0e6605940f4931710ca21ac438880d0fbe22cc1708a1302fa57a4ae58d27032105f65dd8b890a7a2edc5d7864513b9059609f873302ca57a4693818082cb2c5409f8183028e059425a817c82cb059428b41839a1e060c09f8d18830700140a3813f030634520dfd31710e21f7c5098bc283072da498b886b101a22cc43281e90e1e060caf495cb1b5206463e38371077a3164654974f0dd20b020c1c37116d24c5c43887df14262f1a0c0cb5b04022cea0b9c5a702e505f629e9456828f04fc6488005191a04fc25a8733028d05ce25a881880c30fac2c083c11426274403087d6828f174429e86dd125a321a09fc00504be051c09f8c89191e2cc40b98b8f0fa231c46be82e1185d05ce6478c89002e57a46c093930dea058e6388c2f020e31f464186e90d0a49aa0a4c4b52c3504fe002825f027e14f46c4413f82920dc40af816319fe2d845de813f0afe284c3c4975482c70b8427e816282cb2bfc5ad83631afa2cea0b1cb21154631620afcd0f1a122a8c5b44149800a097c00b95e91b021bd49c981490a7a05840ad82e11872312c0af8c5282c3343c6758cb319f2057e3748d96829305240a8815b85c231720a8c51705c2052e61c817d18b105266878cb31a1205f45b4414797de30940a3800504be12d429e8c13181a12a489f4147983a306c5518b148283381c6df411780162a0c01c853b022e16942c487330b9904ce0998994822f00e4b33811703aa58f49a8858900162a0cb3092d1028614ec24080d910d2242cb6180712d2e1a2c09ac2d5146504ce35d882f1a8e4a7a08bc00b150607b401c85a50b121c4cb30935108de15cc260963d07c6045c3c586df0902180208bc03907c6045c30093510b12002c54184812cc1045e01c963d2d2e002c541853b0b4a599c08b81cb25a2226c1c089790571045e01c800b150614ec08b41318b260364014858b040d045e3d081e480fb0a4403e927308b248a203ec45d2e5d00860028ce68017002c1ed80210292002cb3683db004208140ad807d000a002c08b966d1509045eb35800a81ff02d49e9400b8016294a059c5a70a4d002e00588390041022e17883670f7a35b2005c02101fe022c098800b022e1ba45cd8cb301660b8c654938717f104c6005829f022f13fc00581158dea))) (q (ReplayFast.packedGroup 6 0x537c89b417382e63352111c5592a95082e399862e83f751cc98d41f78b0e19e20cec19d114e22747c441f5a1f6427487f90f708ae2e420ebd0591eb606dc853406580ca33f20cec8a7033a11642258f9e833b3e3c229920e831f0b9cb204187a57a4ad4351929082e737bc623414b90224bb49e840f98ab654c2062c55b2a4102de45a9660811716148c2962880f714ec00bcb4316ba01940c38017044605cc25a9669016e01ec54e401780ca022c00b81fb09a208c200bc0651476019429e808b09fe2bec5a995e9002e32cc9c980f91699022e0c3806509fe0ffc03d80c50b0e58f429e814b03aa1584b14406581162da46848065031e2bac09c895e831f01945518c8f097223440c7819d07ba0f04659837b06460b7411e8c24833b01945518c8f11a232cc14a8c64831f34642bf83c102a601942d095dd096a219443792dd0eaa36fcb9480e11e4d05ce0c38a9280cb33ac5e3815300ca022c1ff84ff029657a427f86f5002e4e4c67c843719660dac374838723d101960a98bc71a122bac03283c902de05e466c83288117054c04581f5030e0ffc0c78d09033a4d44b338173178d067625c8233191e190c6c785151789063e54e8d8b028f59a439940f98dd2051a045c1f5030e59a403dcd1916d2031411980f907fe0f0c6478371191e1b0c25a88371476363ca2b839d07361b7409781d703b2073403d808b1f0e337c8f98cb308a60d643b091e681f308cc64786c32c1613fc1ff8aa7096a034c6c79457025e01ec56e815d09d613a4bc68ad515b20e64b6b843701f103160fd82232a7e097c1ff873b191e0dc451d81f70dba03146c74187951201940c3825f046234fc133418780ca2a245b4960b030e599c097895f178d061e5e3845f1c9903e62209193054a3fd2073cc8f02762d5a032ca8902a6572c5b48c652c160b74612401d8b4a14ec3e0400980ca0fdc12f800901f200743988d7b081a09c4a61401d80ca0fdc004801d042e03e412f80e700aa046c089847b0e62061a0c4c25f0e61002612f8731020e0b64032825f00aa5604207800924da062495a818f257a09e48d182a70171063e1cc94a48313113435486a5247e4a4423c92bc801300249c8939f07324ad435292bc80cb019416c8188817708bc170828c80cb097c39b82bf07fa03e41a0933d267e0b3c14782d10d6651ec14d805504160354bba826d04de063c82392631ff63f24032809f005a067405d43418b560b3e05c82e3004507f60fe80b88313041c0c441fd85be0b8c0fe419d99421d9a0c7c6a524d21a9422a8fce830f151c3d340e7830e039c0834187830e4dd404d818e830f026c0ce8187031e041c4958340831f06740c782d907fa03e46ba86d30226033c167418f833a062612f873722d9061e0ce818f04be061c06780c3059e0624a9c4187833a063c12f8113030e062635a8d2b07ee1cc429f81890819061e02a819d022603e408382d91a560fdc10b818f030e10c429f418787ee097c0c3821b12860d9ca528399287a56021b3c7e506ce1154227923686cf497c22d9212831f067412f818f1a5624ac39b82d9020e4aa20c7c19d031e038e12f80e2831f06740c783418c8604f20c7c19d04be1cdc02a83870136079c97981e5024605540c78f49059e1ad424987a7269e4f2c639419d833a0b840e1433f8d0a3292175d1ad245a0b2481941ff9f7a3de41648f34833b57a402581c32b9601542c284b52cc237bc08386f5033a12a4660419da51e03c614f8ccc80ab008402581c305c232e2025c1c300aa194c0258f2903fd012eae5810700aa194c02583f725ae353c0788da100ee5e5c0e185a705d6042c08780970aba1dbc0ce843b098e160c10f81ff0dc20a6c1e9840704ee0adc23886a921d2358c910419d8dba041c3b7833f03390bae02a8653038605240ffc2df181906762ea909680ab06740ff805500960fdc96b8da100ee2c545fc8bef184e1fdc1b3859f183507fe02a804b07ee4b5c6d08077033a2c545fc8bef184e38041b386c30e0e4c5a0cec2df038506063748c9e80ab012c1fb92d700ee5e5c0e195cb0b4e0a6c1e98f29020e101c1b080550dc606042c18217043e1b8425a80d5029209dc13e82b708e254a435d870d10ae1f1c0ce8cf115b632941a08c82833b1a141b4919d05d648da0c0cf2900aa15140a840f58d4e4a3a02acf2907ee4b5c6a780f101ea01dcbcb819d08761fdc0608097047e059c02a833080970df42078d4f01e217e404b85a725e2060432886530512012c0278ad703fe04720c0d5bb07a6169c97883f725ae36840c08ad719da30344868c7c8303070c6d083f725ae169c97895bb07a60eacb4c82172b96041c1eb818105be30721ebcadb19f6320c4868c12875737e434287ef111e320c1d58c12877f013408e43698d0a12a44cf41ff8b8e06c20c0c4b50301070e0e187f706d20fdc10b95cb1b4212d46298c5d18ce312c25484370ca6491496b8c2f268a1b0c92541c3877e572c55a81ff03860da403b95cb02722c820ffd5cb18b1070eae58c5306d201dcae58b21077e572c55a83d72b96576c36081c310d6203421e894b2d3230e4625836d0ca6167a0e1c3d7079e15f41b48d4f01c25e5c0b783bf2bb61b04432886b10de1ffc3c1880d0eaa10f426793a103fe154c2a884a1094612a41ed836d0b3e070c02f8d7887b7) (q (ReplayFast.packedGroup 6 0xfac0728dbe82bb0084ae58a6e822b0de420d40bf8a1e1512030c12f2ba2175202acce500c22b5c05f8b51022a32e41788baf19d601545374115817e2d44672806115ae008408a8c7d026e0f1c1b9815d175e05dcb7289df1b460e443c08ced0f7e0c346b4415d80c22b5c08a8c7d06e602fc5a8813700423684bcb824b19d9045696a811480c3018408a8ceb14de5d9c0448c0d05be312a030ca6f00c233b465c8ce5017e2d4408a83c1027e0dec1ee887719c612e41918ceb047a0a5a030ccb90042339405f8b51022a57a45d783eb2666018463e836108360a5c67540bf822a02fc24e8cb8817f33941428ced004216240ae8ad725fa02fc1c08c7d06e217d20aec0211a7e2ebc2d383fb0ebe086c7868c7d0336195467187cf01b250d40ae84db02c90a16672802107c6144c5d7828505962b5a142c0210b12339400592d125fa02fc1c0809b26a2599c44d8c7d19c6134c2fd83710d8e0974142911685974f544af4061878600841f58f130b425c1456b89d119c6061464f80bf16a24ccc03040bf817e002a151c5592ef50a86ac5974a852f0b8c606426b8a6e1f3a0c0c11b0071045608a818119c90956a79853484a7094c151825481c7038c01c424b82de368a10ec589286a4b2c77c806d043908ce1b38c8e814714ec0ef40138026028a118c1f501b902b605683b883eb097c01c41d782ea01a20a4ce070cdd047e05584e48007000c07dc14926620a3c1e98f1b04ee109a00dc5a52c51000e1fa976d2b9602240018297096a519411881ad01f6006c08f8b91214a33ac35386a921560c5c85440fb896a35cc50b401b896a519412593c101f20fd4001839f080e08cc125827d010616f425a94650112572c11881ad0dea0d8414b83b507660eb4bb683ff0036046413882d5267a19f415083291da609dc0eb80fb2c2a07d4135812f05da071c16580c5067a1e0460e8d11082a31aa165cb2728750a86a048484803709f408580e101060d841d695cb0036025c51e401ba8ca06b437a9615025e13a4194801b054203ec33281c71d361dfc68892dd1ae22f22125c233096a519404495cb046206b40018297075a046c08e82cd0c8a092c0ce84e9009a585451e424ba8ca19140d683f52eda0c5c08f824b018a096c8a2913708a63d8212dc6a10d36450a125cf47214a114c8514233846212d4a3283f500060e7c20382972eda572c044823302360b2c1668645049606b408f91511722427485287b12145092ea32864501ee09e418b83e50dea001c1e28e00846712d4a3280892b9608c41fa8003073e101c15f83ff04e209f43228dbd035a1bd408f80071722427485290a9214618dc03586a927f908c6001839f2cb103deb89823104663e72001c4b5000503161b28d0e80073b4c07b80030b0603e41fa976d0a7a014c11184f703e2087c06286f30db636e417e933f080a0ef416b40f781ee075e0578d7309260cc401440f7a8ca0224ae581ad01f2000c1fa976d07fe07c40089615097e0e741d8840707c21fe40629465035a1bd408f80071c0224bc08580f70b7a075a07bc1ad2c5e1214b3c934507bd03166a594e11d9e16f4241400387ea5db4044812f2c8612d4a3286f500060314332800705423a6c62a8d10818b02bc1fa9309008600a40a684b528ca022407c86f50b065db410f861d080a006c08582d105ae096c13a933d267e0ddc36d84e90265006e25a848d09d236e2001c4b528ca02bc26383f52b96022408d811d01ee14cc3fc80490926092c0a680c509d2000c1248617023e06745c88f472142141c8514003811212d4a32964301f21bd408e80c50b7a046c001821f09ca11d407b849307ea1874202814d00920ffcae585330ff202bc12584e907be0c44bb6811f003603d41508651077656e434687870f1e21c41f88c91103e38021f8d5cb07e24c5c5e443f1a5ba03846b88d11121a380200dcd0f06ca3d1c85290a32136006c85640f5a2ce1a6c07a43df833a0f7c08f40c5896a046c07b811d0926049c0a6804907ea160c07c976d2c5203142b296d50c3a10141f884871a9613ca1f8c983085e0fb614494a104fd0f7e5c882ed21550c46ada933d06220f5e124828081f30fd4207840d073a03e425a862f00a617442b081d303b204b207cc3f5081a0e74ae5808907ae58441ef8585096a18bcb1c80f90ac206b4245812d09250f968748f5108a6439a176d0a121360bb485443e185a209c408d43df87ea1034044961107ae0e74ae583df015e161425a862f005258e42b08a4287bf025c02684b502390f6e0bb817917250f5e31783f5081a0e7c20783d705a209c425a811a87af57dc1fa93712c9a059c2dd84e907ea4dc4b2681672b8e10341cf87f90112572cae381ad216244f48a5811f225a112c5c843ab8bc65ea21b3c6c30d8e341a079c2d11b4e0b52044c36707ea095c1be95bb29820e7c4b0964901e64cf4188808886d3161c12f436786fa0d9a151c18b2af20a8a1b3c3f9284e0e7412b835686b30fe4b0942f78c6653e214ec2f7053a2c92073cc8f026e039a1a0c3830641061e0c386970d321a74959432986520d04941844b24710d06228844d24490ca6926921708ae498216cd5050b9906ee86591e503763e72167c6770c5909be1bc8eba84db175c68e4267a1ba3f240db9094846711447dc423188ba1d4a117d15b1ec2) (ReplayFast.packedGroup 6 0xb845e9453f85a609d4297c6a70a4d14ae4c1862e8a4f149c1ee83e51f21149e908840d1f41149625a8a028983058c2e3841e88c713042318f55080a3d72231c3c508c5145e1f0840d249114567de9277078a10341f2929b245a535492a4463a2461034231450f8a1e3eea289d0cb219e0f947a6450f87ca494a285d2911fa64ad41f2975f24d91426a3d8507abca544c7a4917888af115c1ee83e51f31115e7d4840d2431114622b924b1f660f84911435d86ba114227ed27d081a3f1227bc405001e3eba278cf5f224a0f8489a44ef9eca44b4275c3e1227913967dd84e1a456003c94c40ad815a15ca26dc3e124a5134e304860f243d11868749751007e3e2a22bc457242a0f947ca4457881a11821c6c4571a1d0bee2d3962907f60e34af4821b0a8a066c17d44d187e23d62267c413198113361e08de68983118c7ac42a985522c5225ed275248e4efc86844a9a5420f1493d40c18b0a0302181d12d22960f7489e410986060422213d12d22c210148a541b1821606c220dc0c10a7606641bd841b03c909768ab85c5084e4532060c0c1007109562ab85590979058e254816322460f748994163880a0f8c88e40c185ae0de42608d9501820cbc75f40c182a60de42608d952a9e0a5404d82550dde258c12e81fd0182058a12ac19906f2155c2ac8254899736540be80bb022a07f2260c2d70e6112f6a19852a8967045405444ad85da1c2a0ebce451425045e1658116801300240eb80da89573a0c47644a9a25e447c1ef914087733edc1f0924e85eb12d417a811a84db11ac27741f993fe07060fc8a9f04d62ad40e08acf1c1607e454f82271b1607040fd873283f307040fc8aa913fe07ec39989ff15d60704567822703f22aa4b058a9501aa201c57683eb05c22ad4147931526662afa0fcc1f903832bac1dc8ab504da07021dcc26d15b6089c2548aeb13fe12d407c800307722b7c9f68aed07321b0420982ed294a4a02254c2271a7a2bb41368aa915b627fc25a800315d62b7c33584130d820bb494481e324f909b6255826d044e161425489ff096a0354a818a0284db089c37d8aed0cca2bac2558ab9044e2b6c1b58a9508260bb413644ab844e03ec4ff44a995d6012c4ff44a78736530a251c55513f1128681c903507c64102190d32d07a20e94b9a832102b2078a24fd32122a51276003910f0e024532245d33d0865122605486c301b9002e0058a8285130e2414480fc89033e5c1ee8fa688ff489492683e11f69118e8a0800f223d11867d283dd1f65117e37b9346875f0a1c144c28929f60eba22ec4b90f55116e1ee900e88b34a7c1ef923088af1ba465944558b4a4eaa151c2a3116d114e082810300ea5e5a228d4fb06b5113e0c484b6889b00342194439a782279408d4215a29644b420283dd0872458205ac139016906162d184b9030a0b2c3958214889709c413980f6869329fc1a486dd20c110f62c4800b2bea2a0a05ac0b52bb910ee33580b888735d7c89e443785da2a22217ca8327821bd40df442b916a57d220fc41f2299109e8908405227d107e89883df22411076afa841b8ab222d4ae088b6883316941118489016d022e25a85d12c5215842c2808b1b721c8c27b8810882b0bb48a6400f88b6003a209c4a9001d103622c800e880b115c00743f188aa003a1f2c453001d0f8e228800e87c3113c00743df889a003a1eec44b001d0f1e21c800e878b117400741118a72044205bc53b016d022e25a808a82c70e1c0b1429d853a2a32030cd9d00c10d061e88340857b00cc15e413f87fe04fa0eac58d03a90ef60858dd085ef018c17b43bb8c2a4fba025c04b0011070e0e180088773355412f43b585ae5cda1d9d3c12ebe01f21d8c2df05c630fa1d7d58b02c90c8e19191ec875b04dc0ba8d210a965e52122d369048a1c9a088c4bb120251dc0c68110837f06fc8534377854e182416182e90f6e1ed442186931c650da61b48a8885b3169416c436b9eea034c4ff407f8c9a01fc56441b18a6606c21b4ca790d0a292a0fdc25f096a07ea1b3c097012200a21b2ca3d05a90bc66de800e85db194c007422585e20bb20fdd61b04be36240fd822486635a5c9c843298d4e1a849004323930a3eaa18bca6d02350c4e3c8800e8623007c00c8108861b097c397840e85fb0ebc08e407d80fa003a032c06519850bc6354897c85db35348a042d786d2161c01c42cd801e23bc89642cb886e003a14ec1b505390aa609b813917c90a5e4d28a82850b0a147f682a71fe50a1615282a9231d03de07b800e84d7572c0cec00902a50646470800e82cb0674007415dae46003a08bc50b0aa21422030d35f022d003e0ae800f197101568dc962e8043135c487400f852e2b5c007828500a9003e0108d55001d01560b28b5100aa33b45848ce280ab015463e802100c21cbc3f38061001f0084397800e80c30084135806102ca2d441898cec80c30a5c56b405580aa1e3c438802102ca2d44030872f0321018618082cb052e05940b3802100c24192165d5c700410a5e01085850d22598402a416582ca590c5374285804209ae02a85a504d5092e39796650b9d05960ae8cb881cb0b8c3eb87d925ba03920aecceb02ba0b84625415d99d60b8c0ae8a6f181a2ebc0b284fd19d90596010960b16a2087c1f5933318fa0f646ae836106d6149464f40e58b46))))) (q (q (q (ReplayFast.packedGroup 6 0x138c042879b0f4606d434987eb00ae017401e805b04e608ec88385c7041508ee2ef85e31ac2093431b832d0f4a001a0dbc03d04e6185c2f081b721d643f41538d5f284245420dbc27d1eb503b601f854680af00f4aba9015007a06dc02b957504e6185c804900b054e357c07641b7aaea184480c40ed807a55fc02b805d2aea185c3b085412886409c803904b054e231202bc05d007a55d4139827d0c2e184430985df1e663cc479b8f3909c61e6c3d186930fd64e4402b860b28fe3cbc2a080ec80bb017401e82730c2e185430885e1224a439487b82a71abe50848934085806256246d7405d84fa18547aa4049836e0b9201ec0490c2a016c01e876503ea1cc4024c03d04fa18547cc92190c22185401e923d007a185c30a91890c22185402d803d009200c46d7879b0d2620249dd82bf288648fa024c273235e46cc13991ad0b8e054c34d94b1236100f602d82730c2200f41f0804900ba46ec04294b12379021634d81530b8e46fa02ec049007a0f8402d94b1079a00f402e804900660f8430b861102a60c2c3ad87a92776499411d87a30fd6082c0da80848617054c024803d00660f8430b86110c264d9c9d2823b24ce463c105860d03b2420211dc4e30d364642024c03d07c209cc13e86170c2211a48db918b09c61e6c34993bb2962495201ec27d00923e7413e861700923da43088fa109c61e8c3f5803f007a016c0ec820b0b8e3ea2105c5fd0475012601e827304fa185c30885fd0092082c7bc8f671ef6076401f84e30f461fac11d827d04e6016c2e38f7e8477192c2a440498fc61e6c01e805b04fa185c30885fd047600fc0b884e30472559421689af1f760c0479684c703b2217c0b39437009211bc2a285490b1200a42dd88dc847709f47b68f6b047652c47b7423b8d36054c2e38f728417185c13e806b007a1a4c404947f057e510c7b780ed807e016c13e86110bfa510c7de8fcb03b2138c3d187eb085a131c2a485c71fa500f6139827d0c2e1844309823b007a03b41058fa51efa3f346d7941d0f361a4c404947f057e510c7e8423b9e7e3cf479d8f4300d600fc6d7879b0d262024a3f82bf28863d12076c0ed099209f430b86111ed23e8418582a7047503b6264803d04e609f430b85fd085a1f8c3f686930e9a18347b3806b101251fc15f94431edd032e03583a880b709cc13e80550c2e185430890e908c2016c0b48daf0f361a4c1b5861500aa09f4139861721d21234065805b0c261144230861102d236bc3cd869301da1e8c3f583e10c1641f2076cf8b2356482c9dd8809036e488202dc48d0196185c02a90e904fa185430994b900b63e2c911907911b2431202dc48d086a032c30b805521d2184430985df094a016c94484bd01da421a02dc05504e61234a5c84a500b6032c30b827d0c2a118487486130bfa36bc15387a3088e1fac04281b5085a131c2a285190a3a1324295451da0e2413432c908a80b7017402d90be894b1234065861700aa09f487486110c263ebc7d98f41054e0c2c264823a891b185c02a827d0c2a118487482730c22178c7d582ff238249d46d7879b0d264eec93b95ab207209346b0832d0c6e4cd493c42ffa4363eac1f0924282d3129490f40cb82d2076430b805504fa185423090e904e618442fe848d0092032c2a4854505fe2b4428e853302465104053847f023600a471783010706015c11c8a330f360afc349836b29ee145a065c5fd098e032c28b85430f524eec2519443057e2024923920b0a8f4d746d74543a6ce4e942168daf243d032e2fe8f8b01960daa17fc27302d209f430886150c2e015423090e90a863ebc17f836a8a87119428b911f094a0f8415380bd2962492228bd1ab07c246d2251c51724410dae7c58f9b1eee136c40481b7857e510a0b4d4b903b2185c02a861521d218442ef848d06565d7c9c88761003206dc0d4816928b238bc069836b094506de2ef8d43007105a600c804903b204bc0d494591c5e05a406994e506f20e0c8a182a7145a28445148a270b46230a076c4c9036e03b2227c5c7089d1506aba853f84e652c416a451f8a3e5792295c1b721a5136e26d8f9b1eee55247d844db87c2145c9dd91b4899f177c6a144a5a48e0f847d744979eb20f84897446989b63eea1dec6c313dd0af61c3813e8417464c1f08f70840f026c06f4201854e304206fcf5507ca447202ac0551512185402a8611094a123430b85df2f1a5dd406f8d430402439488e82a707ca30447aa8497077a403a100c2bd07ba3d5c8738275077a43e41bb901081bf184430a85df094a350c89283dd2269015625286170c2a184402a80df091a5e34bba80b1040205f473d84130cd6081a100c0df0c22185402a8201094a260c38c820a8403104c02a80df0c22129430a978d0c2e5dd424686130ca2177c6a1852f013609f410086a71d062a4458a890d16510806b9a92d681bf104c53c40558826184c02a80df007235a453b40df80aa104c25286170c2a184430985df091a5e34bba80df1ad2350c99e852f04ea0ef416a888518a1015620980550072037e12f820080ab104c10f84a50c2a184430985df099e260c4878ad1091a15c42348a7726360ed43c580df2e7601545268041272229c43638450899f129430a86110a56133c39984a50c2a184430985df03f618041cd839f267a350c209853f05c6) (q (ReplayFast.packedGroup 6 0x3cc07b41818332052e20c80b7813600e2012c199004a0e044b34025833251ec012835b06fe02dc39c40258dde4e44012832b030100960cc80252cc251940ef841b2de103ce0189346808308840209657040a03ca020c20900821cca079c2210a76087c0cc82290db9010612f8221030614ec10481990e461c9407981a90296091c0209697088a22da0a5c0470295010626182210a76091c740804102d60e04a2341a98442069629d834c81e70884104853b0b4a161c3918199097606a4afe86cb0da21bbc6f095c128f606940f2846710e60d14079810684bf088400dc53b0035091e110853b043e0664114cddf04523a8a110c2090072097c11086dd2b321cd2110c25f033214e439a837f01360792104c3810412088401c825f2dd21b741798153052a026c4b282e7020e07f401983d90541021622b808484430824110947b0072066429c85310dda091c12f944b2902026c0ae42218a7208240cc835b0dda1bbc0fa82471a060882123c38f00710826ae3824706f6082436e4247848e14eca5742478a76066420e40c1818257d40cc853b06f6259c29886ed0eea091cacc8732848f0b3c1da4229833214ec2d2837b12ce14b42b685690a6210740aa87752a9e0c74a0284fb06f6041c1148351069e01c404d8647129108a67888969074e1ccc331822884770dcc1de42359f52493c22b83c524c60efca4b4221ad9200c414042098b0e57d2102c5370b4a06641bf977d2b8651da0fbc53b083906ee1f78dba80b701bc02d41b787d20dbc68d41a1855a0acc123419d833a00e20bfc1bb0a260c8c1f2817f1f0905a60fc836f015103b6293816880b7160c04e89030a6e25aa02ac5852a0501260188656807f00fc024925d07ba49f2024c40507be491a01fd23524220f8c90f4033a47e49b41f08fd2806300cc02a86170c2a1844309803121d2012401f827528f611440b4805b060e52c402f869b191e0ed4b9a92d70e6501ae24b911e80bf128c7d8403f8c2e015401890e90066185430886130bbe017c8f7921f2512470c01f957d0f361a4c0358445065640ec99e81a080d700cc02a80310c22017c8f786132512185c8748615243e00fcabe879b0d26470c923806b101251fc07641a185ee3ec48f89429251e1d8493b4171a356488417b903082db145c7bb405f8bfa184c308861500aa00cc018861721d20a9c02f879f0f721e6c34985df04fe111499e89e305d21a6c92488092389017e02f82352f06476a076c2bf28864a1a024c05500621854024827528f602161dc9226809300c401980550091017e01f817102da55f4153928880b7476c8f183e11f05012630b90e90c2a184c2fe9227238e5ddc01f82390f361a4c30992950c224a2c30b90e90442177c2fe94b1252218cc32d82f70ff640fc357832b252e493cbc789808063016c018804929622a2401ec69b22d900c602d803104ea00cc30b86110c260214076805f0c22185c019805b0072021401e80ed8ba628da042c05b0072171c5448049006209d401986150c22184c33580851ad2015c13994b12e922922042c29b04ea017e01c80591465016e02d803300be0c3425a873080bf016c25a80cc80b700c404d810f0092177c22282750066185c30a840f096a0cbc8f091eb235245fc23e902e809300c401986110c26012402d92a50b8e4afa02dc611006600c413a804900b612d420785c700ae52c41b492a280b7184c3088033006209d4024805b217207dc02c84b51465016e30880330062012402d91f90b8e480a02dc611006209d4399805b23ae0afc16294432579016e30886150c2e00c413a85df088a475c91e9269234208ec40440498072097c04d80490e760cbc901404984be5952018c6150c220b94a3d84f1036e00e430886172eea097c172947b00661854309805b006203b492092151f2a461c39d805f054e590c042820d02fa06f46fd40318072097c0a991e11f0245dc39d80311b5e1a6c15383ff0f3e477c3dc804881db097c30b861501da08241538731231103b60a980330c2e184c33586c30d8208141168eb1065e1cc4205405b836e00e430886172eea097c172947b0c2a184c2fe830b00b603b418a8f6a81db0a9c0d080ec86170b94227947b065906de18585c705ca51ec30a81b6865b13ac7b2430b85ca51ec30a830a862b0f848c5427380ae09ca185cf5b0efa0f8489842e58066177c4b142738b0a114c126c0ab014a124211dc03f1dad082e0e888ab27b106de7b284eb0ef9017601f842c80b748bc92b83e11f7d0166a5887330c020e6c98e405787ea101ca58931c807b07dc399403380ae00f41618032807b184402c8273220100ce309861100b2459402e85fd0c26184430b827d007a0164abf8057036e00cc02d842d0fc61a4c6b086370475016e308805b007a017402c975f2afe177c9c88e2d098e13241058df321ae413c0ec885f28b2152418a97a308de3d2a105c05d0992131c2fe86130c22185c13e803d00b255fc2ef9391036e0934105919720d61d842a081d910be51648b38379062a0cf441b8a38849b1e6c34980670477459c3b0914e841700cc2fe834a836f3db47a78fcd1f7600fc3b0916700ce1ea49b393a5069610b202cc05700ba00f4139827d0c2e06dc02c8f511ea6138c975823a80b306dc02d861700b2113c87a405980ae016402e8033036e) (ReplayFast.packedGroup 6 0xe1cb4b42a381c6044c25d937b039221fa14dc2df14950a5614980e3083d0a4e01880e30cae18fc90680310cae18fc079863b01c609940e4827504fa09ec8db91e5231641fc92a92590c524bac12742478226091c054429185c629a2146c41315110a1e01c81f3263d0a0e089804901e62662139c3e70e21099602480f30cbd0986890913107ba44fa12fd2ed026507de12580b88117022c0a2400583ee001202ac0550009097617d800484b34dac0024255a172001202dc05b0009094e292800480b30164002424b89820012123c25d000908fe3b8800484635df4002422d85460012115c455000908a617a8004844f1bec00242238496001203fc07f0009022e045800484430b6400240fb81f6001210ec21d0009000e001800481f303e400242119b420012107d6390009007600e8004841b088c002407b80f60012104d5f5000905460a88004816702cc00242058b9e00120fec849000907d640e800483d71df400241df8dd600120eec7c1000906ee4458004836f374c00241a5911200120d0c8830009005600a8004833b18bc002418f9b8e00120c5d797000906266b48004830f5db4002417d9a9e00120b4ce090009056e69e800482a751f40024149ab8e00120a2d4570009050eaf4800482835394002413da8ca0012098c6b90009044e2d28004821f16f4002410d8b760012084c537000903a629e800481c714ec00240dd8b06001206dc5a7000903363978004817712d400240b98ba20012057c5cd000902a62e580048143172400240958b8a0012047c5c3000901a62e0800480c316fc00240458b12001201cc5850009009eb148004804b168c67840238c0e2042009c3df2491002652988b914d100160118005001207d4ade4005808a07d406e80a1002602a401180392c8605f400287430f0e4b740124013802607d478f4013802600240a9803903ea01a439b83090995004e01c80af004e002401c828f00d20fe41ac8eb9002500260308039004602240508153012a00e4002800902fa023c0fa8e07055a08443c992e11a3a037204ac1f5004620d4030408f83ea037421d8152804f0fd40fa8dd68047009c0114061808a054c16f80b8804f0ffc00281b500c100161138027000a067401c81f5147654fcb5e859301a64b446c781430176023c0898a3d0cba510c2198249049a0a0a047c0391b1e050c96880d30b2607d404a808f015e1974a8140bb804e00e4a9f8a3b01b602ea047cd8f02865af4047810f026102ee0028153007207d406682b90dba4adc34f92c0804f089c071806902a6008c171802701710016002808d8c820122002c0050072026c13e803103ea195c31d8731017602340228149081e0cba05dc1f50e62103c034408d800a00c413e865701e6056a01ec3f325b254ca013c23102fa00e408a801b027900969e28026800b00e40029643000a00f4012808d01c60df41c1827902fa02ec0ce81f501b6094c4c895790f26099407481ba81b7038c0fc408d82fa023402240bb833a07d40c5837d07060e24130822b075a083a046c153011a0b7c1c18389045a55e4148408d82a607d410682df05190016012815303fa00940a981f5017600f40128361011a199406d817d0046067400287b281b7184413c8140811b00e413c9774804b00f401c808d04f25dd40a981f501b6083401282e319ad00960ce81f501b6062c01e80391da602241c4822b04c2083c1d6817d004a379206dc0b9007a09e4018808d02a619ac01291a1054a3ff401c86570c7618fc16a810d0211023630881f5011a5b7433e86612cbe05a2046c1f5011a56f4034408da8ea580201ec039007a09fc04680db028a061c15882af047e044c0348a3d05f209620c3c1f5279e503c3308169907a01a20a2c0db007a211c0fa8737007209fc0a282b1023a044c23c957505ce00ca0a4d205058a46a20a2c03d03ea0e644b1414183ea00e44918293080500f613f80db0072033430b81530cae18ec01e916881b707d4b2a40d18d8656fc97440c78cca12aa060c63f1a8501860348227004e030402283f9033a036c70382310786095c03083791e2205bc19789d080c30f0c0ce80db1c0e01840fa8169080227443eb87db02de4b743a8814101c2188c24486e50e1103060ce80db04620f0c034803905ba02e40db80a909660c240be40a1833a036a034c02302a603040a9802300d2031c118819d00720b8c06d80b903d603440a2817d01520bbc05040c185c20112034c231033a008c06d80690182089a084cfcf25160f9493440c7833a0682060c3c3029102dea4b80a3808e0efa030c19d056501061ea87f30081013e13f8287009e59ba020d36121c220840638123288200a40cb800a8037028c00d8025831200e200dc0a3043e009402081990b4a14ec2e2801b034a0e044b394472bfa22dc02180c10ad20e5c030847b0352107a051c0a3003606640d4815305da028c2f9818e8147028cae38038814700940cc80b7096e14ec21e95f50856028c0f2825508361bbcb789390816f00940cc81f7096d00960129619004a01040cc80b703ea00e40a981090a720d32084c11d023602940ce8187010a350c03c810906c5061e243804d292e10cc99e8186804b009429d81dd019a00e20eec0250a76038a0d4c3810062060e07984110cad0606a6b81dc804b066401285310302))) (q (ReplayFast.packedGroup 6 0x28c24540ed807e02eca5880490c7e02dc076403f8176056c0e0829d007e09f4079804923de459cb4b8894807f02ec01f429d8382056c05d829d007f00fca86835e853b056c13e80f3296201248b396970d420ca437f92ba838302ec1dd835f008e122a0adc6a70176056c36e81c10d4a45020e0c0bb04fa03cca5880f50d4e1a6c8f886ff2519056e0ad81fb0552038c0e082b704fa09d407994b100925a5c9e8890b073a0e6c0b383570c061a6c14e9076856f1a9435380bb22810aa604d8544837b415c0de910c853b0a7407382e30551006600c80371ebe0f948a14019803244d2142c2b7050a28da010c04d292e00842424269821e02dc2af811c824f00dc00c81271f423ebc1f18fc4824f049c1e283e524b9049e93e83f1248d00b610f8069021a0144274847b08d624243ce85e3005a049c07184c4806f453c2279168805b014409392c52e65006600c842505ce1394016844f1f9e003c22792b2805b0b9c00c84f709f9006600c8269006e449415f947b23a638b494c816908861d8486d9167067a019c3d487ad274a1dec17984ff0226143408494bb090a562c8488ff92336526c01685fd0bbe08e49c8830110bd0bce94c876122ce51ec8e9844321b6019c3d78447048213a46b79090857f449400c82691c5a5d7c9cf800d292e08ac235813c84d33c1c7578615085105ee975860c806f00647c88fc50c7e18546a28e2d2ebe4e7ca3d832b001a3dec79b8433045611ac2398faf1e5a5b4c04f817b1f95006600c8f91006e3eea11ac03908d6147a01bc2350212562c7b686050a363d3c28c91670a1a044c6a28e2d090a3cb4a3d80371ef6019c3d493a504720c0437e8fcd291e0cc211ac24109ce09a47e64019846a0afc1e28e2d0032450a15fc001086d09a63b08de884834e4c120844082d3038c0748169272609062ef844c803301a4086846b05f61e74286939308820064b874235878a1944270921f089e48f2100c0bb087107de22c925883bb07b424294c48363043c10a4033a96200ca0cfc47f02a3120420683e5242d009e2ef8049017608540a8933d0176085406a8235004e3edc1f8928482a3562c30b81648183498c1e28fa8804f0bcc1f18027256608048cf402787c6125495a400180020bfc9e09131004e02ec8a683e3227d02a662686f10715022e1e089d0804f52c4060800102a20bfc01383370136011c13a83bb01e609f41ad91510116252c0018365029a232a045c00101e6054417f8027066e000417f93b5037d009e0d88001004e158c01c827501760774247810b110a030400083bb004e1584a70827d03ba02ec2b18039091e035413d92ef0bd6067c08581b101160bfc9da80a8833f056c34484071ce65202054c2ff01763194054819e83bb000406083bb004e1584a70827d0176121c0ee80b8815302a41d841dda5de1c8c1cc897504d1022e0608001008e09d41dd80bb00060b54085808a836318ec06080010776009c2b092ef29c1067e0548bd682ff07eca288d34800302ec000811a817b49ec7e183e524b502a60ee8c52814b07c425f8484800302ec08e8039015203dc09880a502fe09e40d884af057e02ec060811d007202a407b80490c8252c4243851500023eac93a91c121d2067c15396a8800302ec08e80c1007202a406a84870a1e1a840fb82a70482000405e41b18176030408e8039015203dc02486412962035424384650a2a06c428780bd054e07de7b583e5231502f63508c11017a12548db41b1817644fa0bfc0bb023a00e405482fd03f206c40bf40c1818207da17fc113004d07de05d81f685ef1ea49d2833a818302ec0608260815302ec054811308710bd625d828280671a6c01942f385ea0bcc17b42fb81ba043426b879c85ef1a7c95e42f5a5660bce352869b25690bbe22782cc85d33d6c8a6800f22410b9e31f804885cb3f0c950800f24650b768b082dd1ec904ae2b6856b02550b6689e82d907be0fc47cc412b89b204aa03dc07b1992361464742dd801e44b216ccfc907c248ea10ac1bb087202e48a58215227a139c1f283e322e23d948b080f304fa389c00342678106189c1e28266859f45648a183e322690b0e35390cd07ba431a076c52f00be1a6c07642b9897e15120b6c16d00be136c9dd8f8a85630ac489442b3a21a444420291088563451c202915c855f10e40b2411faa0e047c3364013855e1a7c009407983de050410d807913ca0ff442a9586855f1a7c91042478466039c84441f783ee091c21c424d9f824a7c1f8925883bb12640ee4221822603744b541dd8596490a0c6c2ff031a3e341ee8f9c834b4ed418b418d85fe0f94206920c81af0a4c21a80e30072006c25d896d0462069410f82ac8037044c071802700360774695838901ae0724157827504f652c40f1832700ae041453f836914964764161904881af044c071802704ca035a09ac2ed2535035e20a8a888037006c14984350226038c01382af04fa09d413280f305060124037818d0442156431d809901ae001c09a824d0e661c8c24f42af81c6006c1498435083d04d64518134855b044c06b8523050d006e071804708664bb41dd801b052610d44c08ed102650a4e071809901260a4c12882a30866177c2229130854704f40a484bb03eb11ac0fa4295a3924a6c164904085270a4c14a95c101c60a8c222849d1aa2) (q (ReplayFast.packedGroup 6 0x6400dc1d1003500fe8b083f1227900f601e843505264f0201ec005043e006c04d803d00c2025406b8a8300a206fc1258e23007e07841c086f480a3026c06b8a83003603cc0df403f88d615cc13686b6807b006c0a5803d01e600a201ec09b0036052c00ec1bf1505006e04d801b000a038c074844f021e023c10f93c1003a058c0248099012617aca5a803d272a4fec771403d8136038c9e08005089e00740b1827501e652c416a80e315060c64442828d147d007607193c10136001422781db01d20eec9f7947303b24f041dd8a83003a0eac003401d8a02188200dc09b01b63aa40088a3301b60504036821b1d52004400281030192058433d8732800b026c002801d07020d7400e81a900360e040f0841f2796218a00ec42f003708fc00d80e9040e0eac9f782cc803706a428840118712103c008801d01d2006c066844f00a2090401f81d101be525c0f18e99007a29fc8a3403f80360074074844f00a209040088a8300a64fbc1d5803e80a7006c00e80e90712113c02882410302037a028c01d089e006c02793c1003a113c02781d100360044541816301e600fe01f8318809f01ac1738462807b004401f401985e6037a008c389003a02ec10f8019002203a400d840f10a6026c144811b04d229b402480f3020e017c0cf8641007a04c2008c3f5030e0042009c10d08da1e72008c01d0022113cae440118026004401fc28d14f1004e01f801d00260dfcb52965904ae07446e2403f87ea0124a588641263a5962009c01d01d2004cb2886dc8027006c37a80112ca2004c14b9292802700740748a7f00230074074801b0176006404480f92ca2014c07d821f021e07c40088645009e00fc011839900924e3c0099140809f1b7437a838d04664a4a014d3c105e1007600e809b151200a4027953307a60a6c51b404f803a006c04d8510805300741c4809b00360fd4203839f009e050c0be818f01660a5c3fc8047005207da027c01d07120fd4203839f01364cc4a0c804f094e0b4c42d933d00ae0f5a027c01d0036026c544827504ae1bd414b804185da4a7a014c04929621904b2f401d803a03f4027801d00360dfc0f2840f0052018407b844929f600f2014c04106fe079c87192d500a20794091816b09be0654014953307460a1a027c01d00360004a7d81a51505010600d801d02ba53ec07e401d803a01041bf808d0079010600d83890002007402494b10c82015c0a28297254d007600d86f506fe54cc0f381e507a60d4c96a804e8037038c03e801d0712038c13282830092190426182f50002006c020827f2dc6079a03eced302b1007600e807d00360a4c21a80e30226037408084bb1ace08c40e4963080fb0e2410f80e30226079c0f28197015a04041e8868300720a1c104852100fa05741d282a0815b038c0f2819703ce048c10f8113102a02b40ab8110815b05ac02882e880fb038c0f381e5032e1a0c0aa83d10332087c03e82ad04bd01f60f9811302ba01f42908529012a04cc09280ac82b300041b4800126ea0414083899d2085051637a80070263252c374838d067e30e2080c1d503ea087c080843101d200040ac80dd062e0e1c0f0806f04a204c4030846b08f615cc27684bf185a00a49a787331da64dd4082413181d2075418b800101ae4f040d980dd028a04c47698105133a12820eac10101d251440ea847904190c5e0ac80e903ce0e1439981f482230ab408841f581d2455a0d9c0e9070e455c080815901d24bcc0f0827b00de0c9c12886d509ba0c840fa81448203056407480dd26f6158405784f90daa1ccc18b815901d20e1c0f0806f02025ad49ba92d503650c7639980ae862f03a40ac838703cd0c561ed8bb0861b00e4107430ba4b60f8c950430987d62eda183c047013a01c4140958b04422a0a101c3a7081100b602281ed005a11ec10142ff81762a2203cc44300f1087610e804312225e2c0a042b989860ae2110c1090441053625d828302990bf62a28000856f02ec10a424dae0a2a020d2c6f5134a093206fc1a5056d01ae06f806a85f7038c00580e911c5081e5418207000d0bce07181692ebe118a15fd271252e0f947eb42bd871a001a0d2c1a507ca0f1489942b7a25e13448a042af9f320f1491d42a9a29645841f1913c853b51bc016428b81b6405a103cd2f2161080600381d90a02442c8979133066a0a341e28f57008e0274038835b07b62b0a0ecd0a321520f8c85241c181762a0c6ea8c091c2d06f6235879c829b0424174410181ba053414540eb81d62da202ac85b286204044088054809b06f47ac4027809a10cc2f194110382046c10f8075125212140878487004d070628d973d0bbe01ea0d8c177143506967ae83e31ead059671e847681830694060816507ca3f220d2d285249e0fc47db416587c603020add0f721f60f7487c40ed821210e206fc0df07ba03b20a8c0bb036104fe88483dd2215006605d80e30032069407480b702b6081a00cc09b01c603a400c80bb075d01ee05d80a30865019605d816280330e2405d81db023a07646c781d301c6006424382af0176047424381a50352117c15e8150803302ec0ed811d03b2363c0588019070e038c09f80e900f601920a8c0f102a1056e0718201081a0f7404d8f5681db10347ab40198d4e006201fc03f017603b41af811b2b56059405d80ed06be) (ReplayFast.packedGroup 6 0xc00b403d8176008400d80de804f000400c811302a20bf2010c001017603b405d84cf00f5006e05d80b7000200640fc94d70212054426b801b0006087c20b82870042121405281ef06ce08a4160402181e602ec501804b04ba0af200dc0010092054426b821f082e139c0848641296203cc00c80bb050e006c0fd825527a20ed40bf8059074200841348a0304fa0974301815f184a03d40e182e101e1006e3998036800b001401e400d801a009c0fc80058036011c002800d216200fc13b8271036a0b34a868073124a458488390f522da108c7f4403f836a006c01f8005001a0114021876b0599011602290b080370034858801b007a09f4022403d801a00f40fc401b801a006c0fc800d007e09f4018840f2236060c4664047800a003401c820f27820c0a022d11b0372419201fc03f017600141738426807f02ec1818005800a00de01b8113033900de00c8052800b00340028045001a00dc023876d013a5e2c038803f04fa019c0348051061a53d2028c037001a01143b680472f160274038803f04fa019c034822d00a1019e006803f04fa011c04e876d006e523c033406980d2465484291bf206e49bc042926280d301a41f1903f211a471c94a90e9010b05eca784069a56e411c8ea919f212a183431c9568807f0034023809d00e2011401b803f03760eec140403f80d20034023809d00e25e2c3b68045006e42c4258808528e62a0c0fc817902ee00fc801908520e60b2c1e380ee807f06e48f59207007e46a2042c037017101a601b8039041e0146028800d0eda00dc30d8067861649ea028c00d0eda00e401b90b129ae08b405080511505011601b800d2b1603740dd8277008a01a42748067150501a6022800d04f60c1c3b6958b01ba00dc033947300d257848fa4069a16207e41ca83e3210a06e48f54067a1620284028d27b01b60a340d881f8808b00140064037a2ae0034009876d28e6087c01b84211c7a11ac034810d002611dc05f879c806f043407983bb0212070423b400d801a00dc009804500a2458417384ee80a300347b2800f03d5011614e81c503f1003601b800d0ca2030402280851f6e10147cc86510182004c03385450a323f5c9c8948f00a1021600783c5244e1d8494b86fd0d624a52033c1bb088101160068651018200dc10f864900ce003c1e292271dde4a5c022830e80cf19440608649043e3edc6a98fd7080a3e6402280518dfa3f52022c5df0bd6004c27396970db2151416b825908e2561a006d0b1001a3f24022800d00923f22022cfb70c8218ec31f863d1efe3f4c7d482bf067a12542808050801b00dc8588045250a0214a6b908d001a493c079929728ba190442591c6808b0114033808585ce0212033c037002607e4858803729ae072a022c40d055e00dc00990b1008a186c13381f8808b3c54060821f022606ec28c850d090a562c95c84831ff6467ca3d8095024d00de01b80bd008a12a47e14045aebe044c01c80a0806f087c858804505ca02347818fc325420fc492d8099255e11ac23c847b28f600dc7fb91d100ce1ea43d793a5088e08dc4e79199208a562c11589e481333f0c1f8925b1e06087c11a4095a3aa18241558658811b011417288df27960b9410f8f031f864ab495083f124b608d437e92ae808b01140008265150600cc07992ae80f300440fc404585ce496a006d39f2ebe00340dd94968067140486c402d802600cc01681f8806701dc009821d0212113c39984d5009d00b610f81b5043a044c02281df011a0bfc016803300f20b62019c1df25a206d410e804905ce0e640198036811b59940ef407d9a1233549898b6880db404c22d9010806b455c00bc08d00fa00d403680130a8a08540fc8151043e13a426b808909060b3c0498017012a0264647813720b641541f19056813313a427383790c9e1cca04ac1ad018a0762049c6a50d4e4502046c03500da004c2a284e91b1d00d603e821f0026151403684e909ae0224154810f03ba00d2044ce171c520f8c70e40358026151403e806d043e2a0c06f820b008e076427484e709ae58bc01180350402001c13b8501050900d6bc5809d00e22a0c3729489006a0a340fc8177173a2bd45d9837507820c241768338806b44bc87d905720263f848a28121006a027c16483b680fb004c2a2821f00da0434227816480db058c177841e80bf1a9c1bb405781ba124c23a94b680ab004c0fc4053856e0bf2028d499290e032a01fc17b293100be07381f8804f073c01e401b839200f200cc001002703a400d8019002602ec08e8027009d004e00c801b002600bc227803e805f004c00c801b005e00fe22180de805f004c01780190036038c01f810d05ae11e4698846b0256095201fc4430321004e01f802f009217ac16b803101d201441228665003250440158012807f00c400c81d3003603a401f958b07d9014617394b101d2113c01f9497001a014c0a1805514f20a3424d403f8036013a017c0110e6600bc028803e805f015c07180510032006c074804901e600c42f5864109de04340349497005e0034b68405780a200640e981cd003603a40608085009202dcac59707064e0bea028c443003100be01781bc803303a400d8019006201440d4805381c61442028c0bb00f6013a00cc01b0032113c028816905b9014600c844f007f006c01f8f648033)))) (q (q (ReplayFast.packedGroup 6 0x1e0008a69000200a453c800d0226001c54185970aca1f4452e821314a60dc400e808a805300041488a36803b05bc000800700260a340028061227d00360008113000e002c5074007800200740fc8113150605dc00380db001a00a40d686f5006a0dd484f4035992e0a7c38a400d800207e400380db020a041c4ce800d02e6406a006c375001900ce0008df114d100a60898029291258040008a6900630204544402980020fe4003811301b6095cb3988a12a220d5c455891705b60be44e9933d0356092413f401d8002005e06d8a22801b000406d8105133a4032003c00702261514006975f27820904174400d800200340308113000e151406d8a83006a09f40798313037e22aca4b400d8002044c003854501b62a0c006826105e2525c30a88ab268e06fa006c11304820eca003c0070226036c13e93c1002e001c006811304fa00a2006c001000e044c06d810f04160032003c031000e043c00640078062001c030800c800f00cc00e800101ee01fc0898a8301b627940039015133a141c4d24033803a044c01995e501ed00ce08995e50226018400e80db0069007601881130aae158400e82e7006654dc31e945d09e500ce0008061022600cc541401d800200c40898a83003a29b40df8113003a29b40c68615268d0076089801d07564d1a00ec031007600f4a6a801c807b155c2b084f311ca13d200ec0010226007201dc03105ce000422594b10a2a45e41b4403181b6044c0d6834300760d1c01e80310cae00040898031021a043c32880db122e17ac31d82bb06d2142a01ec0010076036c08981ad068e245c00080db29620b546fa403b8226036c01d8f49002e03da01dc10f021a110c0604033a4b600cc957403787a2282a015c0130a89009e0008a37004625340008a80804700045074021800229a200fc00107962a0200dc167069100660008a22802f018401a400f852a0bac00781fe800700041718a888003006c01b821f0002023c0488097002e009c05d84391a861434a5a857300060d9c05580228007000401b80170886007c00181fb0e6603540c580fb04a5000e000801b0176005c21c8d43003e177c286809128f6110c9cf8097000600641408249131e04b418f82b30036024400b8001273e542400180bb000e1bfc15840198002006c05d80170872024404b850d06c200ac1c18443003e263c096812f004200640fc80010176006c00b843902120244a85939f010608940e387810e7e01f2015c001003602ec00b8439004e350c2f480210bbe0424048950b273e000c00c80872d2e0e2c102867d06be08cc1584021802e51ec0008443003602449cf8037011e54240018019017610fc6ab96432f1a02a441b401b800602ec2318017017655d408d40178042005c00d80490c8252c40798003017604740ad800704fa09ec09f833300760f74a4c90e51fba449c15286a1005500ee01080030036005c05d811d04fa04fc13d808301e6001c024864102b652c432890e7045e3f7c15286a1049e00ae16294d88043005c00d80490c8252c400180bb023a056c4f1911f225e3f8413d880905ee43a200bc001003652c401c80490c82000c01380190176030c067821f009e02440858367296a0b5444282b90ae611d400b849b228a096c62740178002006c02480cf000602ec0278091296a087c01380390032030c1b382b90ae611d4320815b021601b403194b1110a09f400b802b0c4a03cc0fc813f004200ec09182c30386104c1ad85350629008601083dd20ce41b483d805f1ffd0086837908120d2017c80040178002087c06780c30072006c02486410c4a52c400c81f90006009c05d8021002e09f4048810b06ce52d415c857308ea01b40ad8885027e018c01d86a70d42458a01dc37527f900ae00d8003017609ec0354021825e006c00c81f90176008413d82790099008600d80490c8252c400c81f9000602ec874803b005604e409b802109a608e43cd87a30d261fac0b6805d021605c2010c00301761994010911e805702ec87480cf01aa034c000801b296200e402486410006009c00c8b15054e00ac01092211d4a487c23a857305720d940754021805602ec874803b025e006c02486412962000c013860f0042017472f87e30fda1a4c3a6816d047200dc13e8091060241d46c191ef00ae5a5a010c03b003600040248641296200640fc80030176131c09d854504721e6c349816d006e02440858021058e491c40491c28047029c08c4021843e0004047802708ea36aa00dc00300c9005e05d806b000700f400080190006009c10f80bb014615b401187470572030c1b34003804e087c01080bb01460a1c00080190006151403d8043082e562c01e9473033a006c00b8147007d010e0139699034625da01fc01b043e009c0108417007e02ec04982ce807f006c10f8027004202ec051803d000251cc20b80032b1601ec00b801903f20c9404482cf090a248460b8c0116ea2c54017c3eb1a51005e2f085df000200642a28027050e00e405d8263040a590c345835f002e14d44c092d5010e0d9a00bc01903f200042a280bb00de4f240d39389068200bc119824721260f8c8414003804e087c20b8287000200f4010801b017604241b380a5023200fc1af80170006010c18840178002005c021c25d0dea0af201fc0010212008400d810704d6) (q (ReplayFast.packedGroup 5 0x2600180090002041c1b48a8314f2292c16592552ebe53ec4f293c10482003a004c00107fa085c53c80011506001616591310007000400280090022000c016800100262a040fc8a0f06ea34a41e48391138e0f9c0b7935714ba0d545294003800200140018009002214441fd828b034205bc000801303f2007c5074005800e00040018713001200440848a8300aa001436a8375006a0fec00e8a0f043605bc53c82cb0066294a002c00115120044001931b0101000e00981f90002000c51b92d1141e00040088003146e006c00b810915060dd41ff8a892af21ccc53c8a53000a04540b782970085006e0008a8b000200440018a3725a2006c009802113e227ec7738273025e09bc4fb401b8002004c00d40218002000c51b92d1004600049c28a808007000c008401780022a2a004c001002200245418109002607e40148015a5a200c2004c00114460004008801309fe00ac1ff81f9002e002472685e51ab21332008c001002a29a4003800107e6004401c81f90042009c057804706e64b5c52940278042042496a800700022a0454482ed002207e4529813b06e6011454582230312059cb4b804920b50086000802104862a2a010c001150600440fc8021150200bc50790e125a204bc07f8a3680430004544801103f20bb40108a0f0b0208ec96a8a528043000454482ed25a2356451b890d14a500560008021002229740fc836d004e05f40c5821107ee01dc03a8a8b141e00f414b8903053206bcb25801502521aec361803714a500f6000802704222a2c0c581ef002207e452e836d007a01145404027800e000400881f914ba0db401a8047144605d40a48a81008a2a2c1138223004d011e000801115120bb40668a8b008e113c0228a8104420bd40a68ef3054501160008a8905da0112023c001019a2a2c54482ed027a2a04022c6c10afa167c0f48a0f0cd64b4451b4043822e206c256403f85da09948a6403d800e000402d81090546053201dc2a30442053200bc001002e2a2a01ac0010a2100ce18283930a9636c200fc375003d00be1e780b4804b16840124019802606da006c001001a006200ec00703da0fec786828b02a6066c00e40298002288c507802f1501005e00081f914d2288c1ba83eb1a7e005c0848a82803b036408f401780020934545400780022a240008113000e01e400b80cd00c2043c545851125aa294c89f83730d521a9c06840178002001c00b83f3003a55ec51b401d8002001c00b83f301b6004408982df14961fd41be8257122e080c16840178002036c5118113000e01e45418177002206b485840078002005c0198001000e2a22006c3eb14d1) (ReplayFast.packedGroup 3 0x7e4000871303de00445448375002607f45078d2907220f9c171935714ba28dc9838a52802700046f88010801b00040018a891256064c1b4810704ca04d2005c00100222a240408001144600441ff800d150200240018a8925a2283c53c82e11496002c18d816f007d003e00083d9114a2a2417080e514961ab4147823d06c2031c15a400b80022a243c9873f1d1252b417180b114a630a451b4009800200440048a8114f2288c01280031506003c00580e10596117452e85092261002e0008a83059612e451183ff001a061452e8dc30f261e5439f88170a061414372816f02ee07e400588911101003e00081051be9))) (q (ReplayFast.packedGroup 2 0x168c0018a8905c2292c1b881d701c2443c176853f2299003e0008a2300222a240098a8b05c6003c51b40138002004454480090bca0202005c007000600441ff80390639002600883ff0072002c004801303f21ccc00c401380022a040048a8b001a4e14507400d8002005400840098002002c5408009001a) (q (ReplayFast.packedGroup 1 0xb9c92c4005800206d400681ef0012000c01d8001000e0034541800513ca3d2410c40058002001453c400d8002003453c80010022283c0078a531446) (ReplayFast.packedGroup 0 0x40058a79001a00240018a89000a07e40a1814f052e1bd454180410596)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36832 : (runProg 6 (evenMask 217) (s36832,get4 s36832 0) p36832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h44 h60 h63 h64 h80 h84 h88 h100 h102 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7044,(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R Z4753 u8 8),Z7723,(R Z718 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5460 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z139,(R Z3991 u8 8),Z7260,Z139⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4888 u8 8) u63 63) u127 127),Z7805,(R (R u84 Z1037 84) u88 88)⟩,⟨(R u102 Z1966 102),(R (R Z5628 u103 103) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2790,Z6494,Z2790,Z2790⟩⟩,⟨⟨(R Z348 u103 103),(R Z4224 u103 103),(R (R Z7418 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨Z2209,(R Z5843 u120 120),Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R Z6648 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z529,Z4487,Z7522,Z529⟩,⟨(R u84 Z1447 84),Z5229,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2339 45),Z6106,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,Z6829,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,Z7084,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4782 u8 8),Z7744,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5502 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4042 u8 8),(R (R Z7297 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1105,Z4952,(R (R Z7822 u44 44) u64 64),Z1105⟩,⟨Z2001,(R Z5681 u103 103),Z2001,Z2001⟩,⟨(R u24 Z2850 24),Z6536,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u1 Z408 1)⟩,⟨Z1354,(R (R Z5114 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z6696,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z555,Z4547,(R Z7560 u64 64),Z555⟩,⟨(R u93 Z1487 93),Z5263,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6148,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,Z6851,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R Z7152 u44 44),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),(R Z4819 u8 8),(R Z7767 u64 64),(R u84 Z922 84)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5537,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),Z6350,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z4102,Z7345,Z276⟩,⟨(R u24 Z1149 24),Z4991,(R Z7850 u64 64),(R u24 Z1149 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),Z6572,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,Z4370,(R (R Z7462 u16 16) u80 80),Z483⟩,⟨Z1383,Z5142,Z1383,Z1383⟩,⟨(R Z2290 u100 100),Z6006,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3319,Z6756,Z3319,Z3319⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7605 u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),Z5305,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2472,Z6200,Z2472,Z2472⟩,⟨Z3566,(R Z6867 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R (R Z7199 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z979,(R Z4852 u8 8),Z7785,Z979⟩,⟨(R Z1843 u44 44),(R (R Z5580 u63 63) u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2714 113),Z6414,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z4163,(R (R Z7398 u16 16) u80 80),Z300⟩,⟨(R u24 Z1210 24),(R (R Z5046 u63 63) u127 127),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2173,(R Z5772 u100 100),Z2173,Z2173⟩,⟨Z2997,Z6612,Z2997,Z2997⟩⟩,⟨⟨Z505,(R Z4432 u100 100),(R (R (R Z7478 u16 16) u64 64) u80 80),Z505⟩,⟨Z1413,(R (R Z5182 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2318 109),Z6050,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R (R Z6789 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z614 u80 80),Z4703,(R Z7696 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5433 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6252,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R Z6938 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R (R Z7068 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z722,(R Z4761 u8 8),(R Z7732 u64 64),Z722⟩,⟨(R Z1654 u88 88),(R (R Z5469 u100 100) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4002 u8 8),Z7269,(R Z165 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),Z7809,(R (R u84 Z1041 84) u88 88)⟩,⟨(R u102 Z1971 102),(R (R Z5642 u63 63) u127 127),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2810,Z6502,Z2810,Z2810⟩⟩,⟨⟨(R Z352 u103 103),(R Z4238 u120 120),(R (R Z7434 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1323,(R Z5092 u100 100),Z1323,Z1323⟩,⟨(R Z2213 u44 44),(R (R (R Z5849 u63 63) u120 120) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6658,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z539,Z4507,(R Z7530 u64 64),Z539⟩,⟨(R u84 Z1456 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2359 109),Z6114,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,Z6839,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7099,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4802 u8 8),(R Z7748 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),Z5514,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2577 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R Z7301 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1111 24),(R (R Z4965 u63 63) u127 127),(R (R Z7829 u44 44) u64 64),(R u24 Z1111 24)⟩,⟨Z2036,(R (R Z5692 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u24 Z2859 24),(R Z6544 u44 44),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u103 103),(R (R Z7450 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1358,(R Z5119 u103 103),Z1358,Z1358⟩,⟨Z2235,Z5976,Z2235,Z2235⟩,⟨Z3207,(R Z6708 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z559,(R (R Z4558 u100 100) u103 103),(R Z7587 u64 64),Z559⟩,⟨(R u93 Z1491 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6158,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R Z6855 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,Z7167,(R u65 Z66 65)⟩,⟨Z934,(R Z4824 u8 8),Z7772,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5547 u100 100) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4117 u63 63) u127 127),Z7359,(R u102 Z283 102)⟩,⟨Z1167,Z5005,Z1167,Z1167⟩,⟨Z2156,(R Z5739 u120 120),Z2156,Z2156⟩,⟨Z2965,Z6580,Z2965,Z2965⟩⟩,⟨⟨Z491,(R Z4390 u103 103),(R (R Z7466 u16 16) u80 80),Z491⟩,⟨Z1395,(R (R Z5149 u100 100) u103 103),Z1395,Z1395⟩,⟨(R (R Z2294 u100 100) u124 124),Z6016,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3325,Z6766,Z3325,Z3325⟩⟩,⟨⟨Z593,(R (R Z4669 u63 63) u127 127),(R Z7612 u44 44),Z593⟩,⟨(R u29 Z1507 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2482,Z6210,Z2482,Z2482⟩,⟨Z3575,(R Z6873 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z7206,(R u1 Z103 1)⟩,⟨Z988,(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7790 u64 64),Z988⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5587,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2738,(R Z6422 u44 44),Z2738,Z2738⟩⟩,⟨⟨Z320,Z4182,(R (R Z7403 u16 16) u80 80),Z320⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5052 u120 120),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2177,(R (R Z5784 u100 100) u120 120),Z2177,Z2177⟩,⟨(R u60 Z3009 60),Z6620,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z509,Z4452,(R (R (R Z7482 u16 16) u64 64) u80 80),Z509⟩,⟨Z1419,(R (R (R Z5189 u63 63) u120 120) u127 127),Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6068,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4718 u63 63) u120 120) u127 127),Z7703,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3637,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R (R Z7073 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z4769 u8 8),Z7736,(R Z747 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5484 u103 103) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4012 u8 8) u100 100),Z7278,(R u84 Z173 84)⟩,⟨(R u93 Z1076 93),(R Z4913 u103 103),(R Z7814 u64 64),(R u93 Z1076 93)⟩,⟨(R u102 Z1975 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6516,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z392,(R (R Z4252 u63 63) u127 127),(R (R Z7438 u16 16) u80 80),Z392⟩,⟨Z1337,(R Z5098 u120 120),Z1337,Z1337⟩,⟨Z2219,(R (R Z5862 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6666,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z544,(R Z4516 u100 100),Z7535,Z544⟩,⟨(R u29 Z1473 29),(R Z5248 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6126,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3460,Z6843,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7129,(R u1 Z38 1)⟩,⟨Z883,(R Z4808 u8 8),(R Z7752 u44 44),Z883⟩,⟨(R u102 Z1756 102),Z5521,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2587 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z4064,(R (R (R Z7306 u16 16) u64 64) u80 80),Z247⟩,⟨Z1140,(R Z4975 u120 120),Z7833,Z1140⟩,⟨(R Z2055 u8 8),(R Z5703 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2921 113),Z6554,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z460,(R Z4356 u120 120),(R (R (R Z7454 u16 16) u44 44) u80 80),Z460⟩,⟨Z1368,(R (R Z5126 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2239,Z5990,Z2239,Z2239⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6734,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z563,(R Z4584 u100 100),Z7593,Z563⟩,⟨(R u93 Z1495 93),(R Z5286 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6173 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3506,Z6859,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R (R Z7188 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z959 u20 20),(R Z4836 u8 8),(R Z7776 u44 44),(R Z959 u20 20)⟩,⟨Z1824,(R Z5564 u103 103),Z1824,Z1824⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨Z287,Z4130,Z7372,Z287⟩,⟨(R Z1195 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2160 u44 44),(R (R Z5746 u63 63) u127 127),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2989,Z6592,Z2989,Z2989⟩⟩,⟨⟨Z497,(R Z4406 u120 120),(R (R (R Z7470 u16 16) u44 44) u80 80),Z497⟩,⟨Z1404,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R (R Z6779 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z600,(R Z4678 u120 120),(R (R Z7617 u44 44) u64 64),Z600⟩,⟨(R u93 Z1527 93),(R Z5421 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2486 u80 80),Z6224,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3593,Z6878,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z7219,(R u65 Z117 65)⟩,⟨(R u84 Z1023 84),(R (R Z4876 u8 8) u103 103),(R Z7796 u64 64),(R u84 Z1023 84)⟩,⟨(R u102 Z1956 102),(R (R Z5597 u63 63) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2768 102),Z6432,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z328,(R (R Z4187 u63 63) u127 127),(R (R Z7408 u16 16) u80 80),Z328⟩,⟨(R u29 Z1255 29),Z5059,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R (R (R Z5827 u63 63) u103 103) u127 127),Z2182,Z2182⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6628 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z513,Z4462,(R (R (R Z7487 u16 16) u64 64) u80 80),Z513⟩,⟨(R u60 Z1426 60),(R Z5214 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,Z6803,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4733 u8 8),Z7708,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,Z6987,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R (R Z7077 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R Z4774 u8 8) u100 100),(R Z7740 u64 64),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4023 u8 8),(R Z7291 u64 64),(R u84 Z181 84)⟩,⟨Z1091,Z4926,(R Z7818 u44 44),Z1091⟩,⟨Z1987,(R (R Z5664 u100 100) u103 103),Z1987,Z1987⟩,⟨Z2843,Z6526,Z2843,Z2843⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4317,(R (R Z7442 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1348,Z5104,Z1348,Z1348⟩,⟨Z2223,(R (R (R Z5871 u63 63) u120 120) u127 127),Z2223,Z2223⟩,⟨Z3158,Z6680,Z3158,Z3158⟩⟩,⟨⟨Z548,Z4531,(R (R Z7551 u44 44) u64 64),Z548⟩,⟨(R u29 Z1483 29),Z5256,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6138,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R Z6847 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R Z7145 u44 44),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),(R Z4814 u8 8),Z7757,(R Z907 u20 20)⟩,⟨Z1773,(R (R Z5531 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u49 Z2591 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4074,Z7314,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1145 u88 88),Z4980,(R Z7842 u64 64),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6562,Z2942,Z2942⟩⟩,⟨⟨Z472,(R (R Z4365 u63 63) u127 127),(R (R Z7458 u16 16) u80 80),Z472⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨Z2272,Z5998,Z2272,Z2272⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6745,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z568,(R Z4631 u103 103),Z7599,Z568⟩,⟨(R u93 Z1499 93),Z5296,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6184,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3547,(R Z6863 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z968 84),(R Z4844 u8 8),(R Z7780 u44 44),(R u84 Z968 84)⟩,⟨Z1831,(R (R Z5571 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2681,Z6394,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z291 102),(R Z4151 u100 100),(R (R Z7382 u44 44) u64 64),(R u102 Z291 102)⟩,⟨(R Z1199 u88 88),(R (R Z5032 u103 103) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2165,(R (R Z5762 u100 100) u103 103),Z2165,Z2165⟩,⟨(R Z2993 u124 124),(R Z6602 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z501,(R (R Z4419 u63 63) u127 127),(R (R Z7474 u16 16) u80 80),Z501⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6034,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z6785 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z607,(R (R Z4692 u63 63) u127 127),Z7627,Z607⟩,⟨(R u93 Z1531 93),(R Z5427 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3615,(R Z6894 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u8 8),Z7249,(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z7801 u44 44),(R u84 Z1030 84)⟩,⟨(R u102 Z1962 102),(R Z5610 u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2778,Z6440,Z2778,Z2778⟩⟩,⟨⟨Z334,Z4202,(R (R Z7414 u16 16) u80 80),Z334⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2186,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z2186,Z2186⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6638 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z522,(R (R Z4468 u63 63) u127 127),Z7513,Z522⟩,⟨(R u84 Z1441 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),Z6090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3424,(R Z6811 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R Z693 u16 16),(R Z4740 u8 8),(R Z7713 u44 44),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3652,Z7022,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7052 u64 64),(R u1 Z8 1)⟩,⟨(R Z719 u80 80),(R Z4754 u8 8),(R Z7726 u64 64),(R Z719 u80 80)⟩,⟨Z1639,Z5462,Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z141,(R Z3994 u8 8),Z7262,Z141⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4893 u8 8) u63 63) u127 127),Z7806,(R (R u84 Z1038 84) u88 88)⟩,⟨(R u102 Z1967 102),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2793,Z6496,Z2793,Z2793⟩⟩,⟨⟨(R Z349 u103 103),Z4226,(R (R Z7419 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1317,Z5089,Z1317,Z1317⟩,⟨(R Z2210 u44 44),Z5845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3067 60),(R (R Z6650 u44 44) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z530,Z4491,(R Z7524 u44 44),Z530⟩,⟨(R u84 Z1450 84),Z5230,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2356 109),Z6108,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,Z6831,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7086,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7745,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5504 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z218,(R Z4043 u8 8),(R (R Z7298 u16 16) u80 80),Z218⟩,⟨(R u24 Z1106 24),Z4955,(R Z7823 u44 44),(R u24 Z1106 24)⟩,⟨Z2003,(R (R Z5683 u103 103) u120 120),Z2003,Z2003⟩,⟨Z2852,Z6538,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z434 65),(R Z4330 u100 100),(R (R Z7447 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1355,Z5115,Z1355,Z1355⟩,⟨Z2231,(R (R Z5970 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3195,(R Z6700 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z556,(R (R Z4549 u63 63) u127 127),(R Z7563 u64 64),Z556⟩,⟨(R u93 Z1488 93),(R Z5264 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z6152,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,Z6852,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R Z7154 u44 44),(R u65 Z63 65)⟩,⟨(R u84 Z923 84),(R Z4820 u8 8),(R Z7769 u44 44),(R u84 Z923 84)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5538 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4104,Z7351,(R u102 Z277 102)⟩,⟨(R u24 Z1154 24),(R Z4994 u103 103),(R Z7851 u64 64),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),(R Z5734 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R Z6574 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z486,Z4374,(R (R Z7463 u16 16) u80 80),Z486⟩,⟨Z1392,(R Z5144 u120 120),Z1392,Z1392⟩,⟨(R Z2291 u124 124),Z6008,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3320,Z6759,Z3320,Z3320⟩⟩,⟨⟨(R Z589 u44 44),Z4655,Z7607,(R Z589 u44 44)⟩,⟨(R u29 Z1504 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z6202,Z2473,Z2473⟩,⟨Z3569,(R (R Z6868 u44 44) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R (R Z7200 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z980,(R Z4854 u8 8),(R Z7786 u64 64),Z980⟩,⟨Z1871,(R Z5582 u120 120),Z1871,Z1871⟩,⟨Z2731,Z6416,Z2731,Z2731⟩⟩,⟨⟨Z314,Z4164,(R (R Z7400 u16 16) u80 80),Z314⟩,⟨(R u24 Z1216 24),(R Z5047 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2174,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2174,Z2174⟩,⟨(R Z2998 u124 124),Z6614,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z506,Z4442,(R (R Z7479 u16 16) u80 80),Z506⟩,⟨Z1414,(R Z5183 u120 120),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R Z6791 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z615,(R (R Z4707 u63 63) u127 127),Z7697,Z615⟩,⟨(R u93 Z1536 93),(R Z5435 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6254,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R (R Z6940 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z7069 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z724,(R (R Z4764 u8 8) u120 120),Z7733,Z724⟩,⟨(R Z1655 u80 80),(R Z5471 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z6307 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4006 u8 8),Z7270,(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z7811 u64 64),(R u29 Z1044 29)⟩,⟨(R u102 Z1972 102),Z5645,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6504,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z380,Z4246,(R (R Z7435 u16 16) u80 80),Z380⟩,⟨Z1327,(R Z5094 u103 103),Z1327,Z1327⟩,⟨(R Z2214 u44 44),(R (R Z5852 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6660,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4510 u63 63) u127 127),(R Z7532 u44 44),Z541⟩,⟨(R Z1462 u124 124),Z5242,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6116,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3454,Z6840,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7100 u44 44),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4803 u8 8) u100 100),(R Z7749 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5516,Z1736,Z1736⟩,⟨(R u49 Z2578 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7302 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1114,Z4967,(R Z7830 u44 44),Z1114⟩,⟨Z2038,(R (R Z5697 u63 63) u127 127),Z2038,Z2038⟩,⟨(R Z2861 u64 64),Z6546,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R (R Z7451 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1359,Z5120,Z1359,Z1359⟩,⟨Z2236,Z5978,Z2236,Z2236⟩,⟨Z3208,(R Z6712 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z560,(R (R Z4560 u100 100) u103 103),Z7589,Z560⟩,⟨(R u93 Z1492 93),(R Z5271 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6162,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3501,(R Z6856 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7168,(R u65 Z67 65)⟩,⟨Z936,(R (R (R Z4825 u8 8) u63 63) u127 127),Z7773,Z936⟩,⟨Z1819,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6376 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z284,(R (R Z4118 u63 63) u127 127),(R Z7363 u44 44),Z284⟩,⟨Z1186,(R Z5008 u120 120),Z1186,Z1186⟩,⟨(R Z2157 u44 44),Z5741,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2978,Z6584,Z2978,Z2978⟩⟩,⟨⟨Z492,(R Z4392 u103 103),(R (R (R Z7467 u16 16) u64 64) u80 80),Z492⟩,⟨Z1396,(R Z5150 u100 100),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,Z6770,Z3327,Z3327⟩⟩,⟨⟨Z594,(R (R Z4670 u63 63) u127 127),(R Z7614 u44 44),Z594⟩,⟨(R u29 Z1508 29),Z5418,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2483 u80 80),Z6212,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3579,Z6874,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7210,(R u1 Z104 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z4860 u8 8) u100 100) u103 103),Z7792,(R u84 Z1017 84)⟩,⟨(R u102 Z1951 102),Z5592,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2749,(R Z6424 u44 44),Z2749,Z2749⟩⟩,⟨⟨(R Z321 u8 8),Z4183,(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z321 u8 8)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2178,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),Z2178,Z2178⟩,⟨(R Z3025 u63 63),Z6622,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z510,(R Z4454 u120 120),(R (R Z7484 u16 16) u80 80),Z510⟩,⟨(R u60 Z1420 60),(R (R Z5192 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z6799 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z7704 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5439 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6262,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3639,Z6948,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R Z7074 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4770 u8 8),Z7737,(R Z748 u16 16)⟩,⟨Z1659,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4019 u8 8) u103 103),Z7280,(R u84 Z175 84)⟩,⟨(R u93 Z1077 93),(R Z4917 u120 120),Z7815,(R u93 Z1077 93)⟩,⟨(R u102 Z1976 102),(R Z5659 u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6518,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4313,(R (R Z7439 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1343,Z5100,Z1343,Z1343⟩,⟨Z2220,(R Z5864 u120 120),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6668,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z545,(R Z4521 u103 103),Z7536,Z545⟩,⟨(R u29 Z1475 29),(R Z5250 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6130,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3462,Z6844,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R Z7130 u44 44),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),(R (R Z4809 u8 8) u120 120),(R (R Z7753 u44 44) u64 64),(R Z904 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5522 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2588 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z4066,Z7309,Z255⟩,⟨(R Z1142 u88 88),Z4977,(R Z7836 u64 64),(R Z1142 u88 88)⟩,⟨(R (R Z2056 u8 8) u38 38),(R (R (R Z5704 u63 63) u120 120) u127 127),(R (R Z2056 u8 8) u38 38),(R (R Z2056 u8 8) u38 38)⟩,⟨(R u113 Z2927 113),Z6556,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z465,Z4361,(R (R Z7455 u16 16) u80 80),Z465⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨Z2240,Z5992,Z2240,Z2240⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6735,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z564,(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7596 u64 64),Z564⟩,⟨(R u93 Z1496 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6174 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R (R Z7192 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z7777 u44 44),(R Z960 u20 20)⟩,⟨Z1825,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1825,Z1825⟩,⟨(R u60 Z2645 60),Z6384,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u102 Z288 102),Z4134,Z7374,(R u102 Z288 102)⟩,⟨(R Z1196 u88 88),(R Z5014 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2161,(R Z5748 u120 120),Z2161,Z2161⟩,⟨Z2990,Z6594,Z2990,Z2990⟩⟩,⟨⟨Z498,(R Z4407 u120 120),(R (R (R Z7471 u16 16) u44 44) u80 80),Z498⟩,⟨Z1406,(R (R Z5168 u103 103) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R Z6026 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R (R Z6780 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z601,(R Z4680 u120 120),Z7618,Z601⟩,⟨(R u93 Z1528 93),(R Z5423 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2487 u80 80),Z6228,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3594,(R Z6880 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R Z7226 u64 64),(R u65 Z118 65)⟩,⟨(R u84 Z1024 84),(R (R Z4878 u8 8) u103 103),(R Z7797 u44 44),(R u84 Z1024 84)⟩,⟨(R u102 Z1957 102),Z5601,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2769,Z6434,Z2769,Z2769⟩⟩,⟨⟨Z329,(R (R Z4188 u63 63) u127 127),(R (R Z7409 u16 16) u80 80),Z329⟩,⟨(R u93 Z1281 93),Z5062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2183,(R Z5830 u103 103),Z2183,Z2183⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6630 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z517,(R (R Z4465 u63 63) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),Z517⟩,⟨(R u60 Z1429 60),Z5215,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2328 109),Z6082,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3412,(R Z6805 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4736 u8 8),Z7709,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5446 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6276,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,Z7004,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z7078 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R (R Z4776 u8 8) u103 103),(R Z7741 u44 44),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5493 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4032 u8 8),(R (R Z7293 u16 16) u80 80),(R u84 Z184 84)⟩,⟨Z1095,Z4932,(R Z7819 u44 44),Z1095⟩,⟨Z1996,(R Z5666 u100 100),Z1996,Z1996⟩,⟨(R u24 Z2844 24),Z6528,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4318,(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1349,Z5108,Z1349,Z1349⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R Z3179 u64 64),Z6690,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z550,(R Z4538 u120 120),Z7552,Z550⟩,⟨(R u93 Z1484 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),Z6140,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,Z6848,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7147,(R u1 Z43 1)⟩,⟨Z908,(R Z4815 u8 8),(R Z7758 u64 64),Z908⟩,⟨Z1788,(R Z5532 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2602 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4078,Z7321,(R (R Z270 u8 8) u38 38)⟩,⟨Z1146,(R Z4981 u100 100),Z7843,Z1146⟩,⟨(R u109 Z2110 109),(R Z5725 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6564,Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R Z4366 u63 63) u127 127),(R (R Z7459 u16 16) u80 80),Z475⟩,⟨Z1377,(R (R Z5137 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2275,Z6000,Z2275,Z2275⟩,⟨(R (R Z3316 u120 120) u124 124),Z6750,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z573,(R Z4632 u103 103),Z7600,Z573⟩,⟨Z1500,(R (R Z5297 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2466,Z6194,Z2466,Z2466⟩,⟨Z3550,(R Z6864 u44 44),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R (R Z7196 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u84 Z969 84),(R Z4847 u8 8),(R (R Z7781 u44 44) u64 64),(R u84 Z969 84)⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6408,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4152 u100 100),Z7383,(R u102 Z292 102)⟩,⟨Z1200,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1200,Z1200⟩,⟨Z2166,(R (R Z5766 u100 100) u103 103),Z2166,Z2166⟩,⟨(R Z2994 u124 124),(R Z6604 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z502,(R (R Z4420 u63 63) u127 127),(R (R Z7475 u16 16) u80 80),Z502⟩,⟨Z1410,(R (R Z5177 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6038,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R (R Z6786 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z611,(R Z4694 u120 120),Z7689,Z611⟩,⟨(R u93 Z1532 93),Z5429,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6238,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3616,(R (R Z6932 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3983 u8 8),Z7252,(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R Z4884 u8 8),(R (R Z7802 u44 44) u64 64),(R u84 Z1031 84)⟩,⟨(R u102 Z1963 102),(R Z5615 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2780 102),Z6442,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z340,Z4203,(R (R Z7415 u16 16) u80 80),Z340⟩,⟨(R u93 Z1293 93),(R Z5069 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2187,Z2187⟩,⟨(R Z3051 u127 127),(R Z6640 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z524,Z4469,Z7516,Z524⟩,⟨Z1442,Z5223,Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z6092,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3427,Z6813,Z3427,Z3427⟩⟩,⟨⟨(R Z694 u16 16),(R Z4744 u8 8),(R Z7715 u44 44),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5456 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6286,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3653,(R Z7026 u64 64),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R (R Z7053 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),(R Z4755 u8 8),(R Z7729 u64 64),(R Z720 u80 80)⟩,⟨Z1645,(R (R Z5463 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2526 49),(R (R Z6299 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z3998 u8 8),(R Z7264 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1039 84),(R Z4896 u8 8),(R Z7807 u64 64),(R u84 Z1039 84)⟩,⟨(R u102 Z1968 102),Z5633,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2797,Z6498,Z2797,Z2797⟩⟩,⟨⟨(R Z350 u103 103),Z4227,(R (R Z7421 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1321,Z5090,Z1321,Z1321⟩,⟨(R Z2211 u44 44),(R (R Z5846 u63 63) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6652 u44 44) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4498 u120 120),Z7525,Z531⟩,⟨Z1451,(R Z5231 u120 120),Z1451,Z1451⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6110 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3439,(R Z6832 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7088 u44 44),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4799 u8 8),Z7746,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1712,Z1712⟩,⟨Z2575,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4045 u8 8) u63 63) u127 127),(R (R Z7299 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u24 Z1107 24),Z4961,(R Z7824 u44 44),(R u24 Z1107 24)⟩,⟨Z2030,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2030,Z2030⟩,⟨(R u24 Z2853 24),Z6540,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u100 100),(R (R Z7448 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨Z2232,(R (R Z5971 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3197,Z6702,Z3197,Z3197⟩⟩,⟨⟨Z557,(R (R Z4550 u63 63) u127 127),(R Z7565 u64 64),Z557⟩,⟨(R u93 Z1489 93),Z5266,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6154,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,Z6853,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R (R Z7157 u44 44) u64 64),(R u65 Z64 65)⟩,⟨(R u84 Z924 84),(R Z4821 u8 8),Z7770,(R u84 Z924 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5540,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,(R Z4106 u120 120),Z7354,Z281⟩,⟨(R u24 Z1155 24),(R (R Z5001 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2133,Z5736,Z2133,Z2133⟩,⟨(R u60 Z2961 60),(R Z6576 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z488,Z4378,(R (R Z7464 u16 16) u80 80),Z488⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R (R Z2292 u100 100) u124 124),Z6012,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3321,Z6760,Z3321,Z3321⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4666,Z7608,(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1505 29),(R Z5308 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,(R Z6206 u44 44),Z2475,Z2475⟩,⟨Z3570,Z6869,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z981,(R (R Z4855 u8 8) u120 120),Z7787,Z981⟩,⟨(R u45 Z1886 45),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2734,Z6418,Z2734,Z2734⟩⟩,⟨⟨Z315,(R Z4174 u120 120),(R (R Z7401 u16 16) u80 80),Z315⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5049,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2175,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2175,Z2175⟩,⟨Z2999,Z6616,Z2999,Z2999⟩⟩,⟨⟨Z507,Z4447,(R (R Z7480 u16 16) u80 80),Z507⟩,⟨Z1416,(R (R Z5186 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6062,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3366,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4708 u63 63) u127 127),(R Z7698 u44 44),(R Z616 u80 80)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R (R Z6941 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R (R Z7071 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R Z4766 u8 8),(R Z7734 u44 44),(R Z745 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z6308 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4010 u8 8) u100 100),(R Z7271 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1065,Z4910,Z7812,Z1065⟩,⟨(R u102 Z1973 102),(R (R Z5646 u63 63) u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6508 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z383,(R (R Z4250 u63 63) u127 127),(R (R Z7436 u16 16) u80 80),Z383⟩,⟨Z1330,Z5095,Z1330,Z1330⟩,⟨Z2217,(R (R Z5856 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6662,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4511 u63 63) u127 127),Z7533,Z542⟩,⟨(R u29 Z1471 29),(R Z5243 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,(R Z6841 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7125,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4805 u8 8) u103 103),(R Z7750 u44 44),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),(R Z5517 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2579 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4050,(R (R Z7303 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1131,Z4968,(R (R Z7831 u44 44) u64 64),Z1131⟩,⟨Z2047,Z5700,Z2047,Z2047⟩,⟨Z2893,Z6548,Z2893,Z2893⟩⟩,⟨⟨Z455,Z4352,(R (R (R Z7452 u16 16) u64 64) u80 80),Z455⟩,⟨Z1360,(R Z5123 u120 120),Z1360,Z1360⟩,⟨Z2237,Z5980,Z2237,Z2237⟩,⟨Z3209,Z6726,Z3209,Z3209⟩⟩,⟨⟨Z561,(R Z4564 u100 100),(R Z7590 u44 44),Z561⟩,⟨(R u93 Z1493 93),(R (R Z5273 u100 100) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6170,Z2435,Z2435⟩,⟨Z3503,Z6857,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7180,(R u65 Z68 65)⟩,⟨(R Z957 u20 20),(R (R Z4830 u8 8) u103 103),Z7774,(R Z957 u20 20)⟩,⟨Z1821,(R Z5559 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,(R (R Z4119 u63 63) u127 127),Z7365,Z285⟩,⟨Z1190,Z5010,Z1190,Z1190⟩,⟨(R Z2158 u44 44),(R (R Z5742 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2979,Z6586,Z2979,Z2979⟩⟩,⟨⟨Z495,Z4402,(R (R (R Z7468 u16 16) u44 44) u80 80),Z495⟩,⟨Z1400,(R (R Z5153 u100 100) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z6020,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R Z6772 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z595,(R (R Z4671 u63 63) u127 127),(R Z7615 u44 44),Z595⟩,⟨(R u29 Z1509 29),Z5419,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),Z6218,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,Z6875,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7217,(R u65 Z115 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z7793 u64 64),(R u84 Z1018 84)⟩,⟨(R u102 Z1953 102),Z5593,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2756,Z6426,Z2756,Z2756⟩⟩,⟨⟨(R Z323 u8 8),Z4184,(R (R Z7405 u16 16) u80 80),(R Z323 u8 8)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z5056 u63 63) u127 127),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2179,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2179,Z2179⟩,⟨Z3041,Z6624,Z3041,Z3041⟩⟩,⟨⟨Z511,(R Z4455 u120 120),(R (R (R Z7485 u16 16) u64 64) u80 80),Z511⟩,⟨(R u60 Z1423 60),Z5208,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,Z6801,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4730 u63 63) u127 127),(R Z7705 u44 44),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6268 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,Z6950,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u65 Z23 65)⟩,⟨Z750,(R Z4771 u8 8),Z7738,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,(R (R Z4020 u8 8) u103 103),(R Z7282 u64 64),Z178⟩,⟨(R u93 Z1082 93),(R (R Z4920 u63 63) u127 127),(R Z7816 u64 64),(R u93 Z1082 93)⟩,⟨Z1983,Z5661,Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),Z6520,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z401 u80 80),Z4314,(R (R Z7440 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1345,(R (R Z5101 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2221,(R (R (R Z5865 u63 63) u120 120) u127 127),Z2221,Z2221⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6670 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z546,Z4527,(R Z7538 u64 64),Z546⟩,⟨(R u29 Z1476 29),Z5252,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),Z6134,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,Z6845,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R Z7138 u44 44),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),(R Z4811 u8 8),Z7754,(R Z905 u20 20)⟩,⟨Z1765,(R Z5528 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z264,Z4070,Z7311,Z264⟩,⟨(R Z1143 u88 88),(R (R Z4978 u63 63) u127 127),(R Z7839 u64 64),(R Z1143 u88 88)⟩,⟨(R u102 Z2071 102),(R (R Z5707 u63 63) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2928 113),Z6558,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z466,Z4362,(R (R Z7456 u16 16) u80 80),Z466⟩,⟨Z1370,(R Z5130 u103 103),Z1370,Z1370⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6741 u44 44),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z565,(R (R (R Z4588 u63 63) u100 100) u127 127),Z7597,Z565⟩,⟨(R u93 Z1497 93),(R Z5290 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6178,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3545,Z6861,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3857,(R (R Z7193 u16 16) u80 80),Z87⟩,⟨Z962,(R Z4838 u8 8),(R Z7778 u44 44),Z962⟩,⟨Z1828,(R Z5568 u120 120),Z1828,Z1828⟩,⟨(R Z2651 u20 20),Z6386,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u102 Z289 102),Z4138,(R Z7376 u64 64),(R u102 Z289 102)⟩,⟨(R Z1197 u88 88),(R (R Z5017 u100 100) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u44 44),(R (R (R Z5749 u63 63) u120 120) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2991,Z6596,Z2991,Z2991⟩⟩,⟨⟨Z499,Z4414,(R (R (R Z7472 u16 16) u44 44) u80 80),Z499⟩,⟨Z1407,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R Z6028 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,(R (R Z6783 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z605,(R (R Z4690 u63 63) u127 127),(R Z7622 u64 64),Z605⟩,⟨(R u93 Z1529 93),Z5424,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R Z6882 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,Z7240,(R u65 Z125 65)⟩,⟨(R u84 Z1025 84),(R (R (R Z4879 u8 8) u103 103) u120 120),(R Z7798 u44 44),(R u84 Z1025 84)⟩,⟨(R u102 Z1960 102),(R Z5604 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2770 102),Z6436,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z331,Z4194,(R (R (R Z7410 u16 16) u64 64) u80 80),Z331⟩,⟨(R u93 Z1286 93),(R Z5065 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2184,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2184,Z2184⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6632 u44 44),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z518,(R (R Z4466 u63 63) u127 127),Z7492,Z518⟩,⟨(R u60 Z1432 60),(R Z5218 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3417,Z6809,Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4738 u8 8),(R Z7711 u64 64),Z671⟩,⟨(R u93 Z1581 93),Z5447,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,Z7006,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R (R Z7080 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R Z4777 u8 8),Z7742,(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5498 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4034 u8 8) u120 120),(R (R Z7294 u16 16) u80 80),(R Z189 u100 100)⟩,⟨(R u24 Z1096 24),(R Z4933 u120 120),(R Z7820 u44 44),(R u24 Z1096 24)⟩,⟨Z1998,(R (R Z5668 u100 100) u120 120),Z1998,Z1998⟩,⟨Z2846,(R Z6532 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4321,(R (R Z7444 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1352,(R Z5111 u120 120),Z1352,Z1352⟩,⟨Z2225,Z5958,Z2225,Z2225⟩,⟨(R Z3180 u64 64),Z6692,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z551,(R Z4540 u120 120),Z7553,Z551⟩,⟨(R u93 Z1485 93),(R Z5260 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6142 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,(R Z6849 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7148,(R u1 Z44 1)⟩,⟨(R u84 Z920 84),(R (R Z4816 u8 8) u100 100),(R Z7762 u64 64),(R u84 Z920 84)⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R Z4084 u100 100),Z7323,(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1147 u88 88),Z4985,(R Z7845 u64 64),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),(R Z6568 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z476,(R (R Z4367 u63 63) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),Z476⟩,⟨Z1380,(R Z5140 u103 103),Z1380,Z1380⟩,⟨Z2281,(R Z6002 u44 44),Z2281,Z2281⟩,⟨Z3317,Z6751,Z3317,Z3317⟩⟩,⟨⟨Z579,(R (R Z4636 u103 103) u120 120),Z7601,Z579⟩,⟨(R u29 Z1501 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2467,Z6196,Z2467,Z2467⟩,⟨Z3563,(R Z6865 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R (R Z7197 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u84 Z970 84),(R (R (R Z4848 u8 8) u63 63) u127 127),Z7782,(R u84 Z970 84)⟩,⟨Z1837,(R (R Z5576 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6410,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4159 u103 103),(R Z7387 u64 64),(R u102 Z293 102)⟩,⟨(R u24 Z1203 24),(R Z5038 u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z2170,Z2170⟩,⟨(R Z2995 u124 124),Z6606,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z503,Z4422,(R (R Z7476 u16 16) u80 80),Z503⟩,⟨Z1411,(R Z5179 u120 120),Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R (R Z6787 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z612 u80 80),(R Z4696 u120 120),(R Z7690 u44 44),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6242,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3618,(R (R Z6936 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3989 u8 8),Z7257,(R u65 Z129 65)⟩,⟨(R u84 Z1035 84),(R (R Z4885 u8 8) u120 120),Z7803,(R u84 Z1035 84)⟩,⟨(R u102 Z1964 102),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2782 u120 120),Z6444,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z343,Z4206,(R (R (R Z7416 u16 16) u44 44) u80 80),Z343⟩,⟨(R u93 Z1299 93),Z5071,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R Z5839 u120 120),Z2188,Z2188⟩,⟨(R u60 Z3054 60),(R Z6644 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,Z4470,Z7517,Z525⟩,⟨(R u84 Z1444 84),Z5224,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2335 45),Z6094,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3430,Z6815,Z3430,Z3430⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4747 u8 8) u120 120),(R Z7716 u44 44),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),Z5457,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6288,Z2522,Z2522⟩,⟨Z3656,(R Z7030 u64 64),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7064,(R u1 Z12 1)⟩,⟨(R Z721 u80 80),(R Z4756 u8 8),(R Z7731 u64 64),(R Z721 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5466 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4001 u8 8),Z7267,(R (R Z164 u8 8) u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R Z4897 u8 8) u63 63) u127 127),Z7808,(R (R u84 Z1040 84) u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5637 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2809 u63 63),Z6500,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z351 u103 103),Z4235,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z351 u103 103)⟩,⟨Z1322,Z5091,Z1322,Z1322⟩,⟨(R Z2212 u44 44),(R Z5848 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6656,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4500 u120 120),Z7528,Z536⟩,⟨(R u84 Z1453 84),Z5233,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2358 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z6836,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7091,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4801 u8 8),(R Z7747 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u38 38),(R (R Z5508 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2576 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨(R u24 Z1108 24),(R Z4962 u120 120),(R Z7828 u44 44),(R u24 Z1108 24)⟩,⟨Z2035,(R Z5689 u120 120),Z2035,Z2035⟩,⟨(R u24 Z2856 24),(R Z6542 u44 44),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4338 u103 103),(R (R Z7449 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1357,(R Z5117 u100 100),Z1357,Z1357⟩,⟨Z2234,Z5974,Z2234,Z2234⟩,⟨Z3205,Z6704,Z3205,Z3205⟩⟩,⟨⟨Z558,(R (R Z4551 u63 63) u127 127),(R Z7581 u44 44),Z558⟩,⟨(R u93 Z1490 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6156,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,Z6854,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R Z7162 u64 64),(R u65 Z65 65)⟩,⟨Z926,(R (R Z4822 u8 8) u120 120),Z7771,Z926⟩,⟨(R Z1815 u100 100),(R (R Z5541 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4114,Z7357,(R u102 Z282 102)⟩,⟨(R u24 Z1158 24),(R Z5004 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2136,(R (R Z5737 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u60 Z2962 60),Z6578,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z489,(R Z4382 u100 100),(R (R Z7465 u16 16) u80 80),Z489⟩,⟨Z1394,(R (R Z5147 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2293 u100 100) u124 124),Z6014,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3323,(R (R Z6764 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4667,(R Z7611 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1506 29),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2478,(R Z6208 u44 44),Z2478,Z2478⟩,⟨Z3572,Z6870,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,Z7205,(R u1 Z102 1)⟩,⟨Z982,(R Z4857 u8 8),Z7788,Z982⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5586 u63 63) u127 127),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2736,Z6420,Z2736,Z2736⟩⟩,⟨⟨Z317,(R Z4175 u120 120),(R (R Z7402 u16 16) u80 80),Z317⟩,⟨(R u24 (R Z1223 u20 20) 24),(R (R Z5050 u63 63) u127 127),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2176,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2176,Z2176⟩,⟨(R u60 Z3008 60),Z6618,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z508,Z4451,(R (R Z7481 u16 16) u80 80),Z508⟩,⟨(R u60 Z1417 60),(R Z5188 u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),Z6066,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,Z6793,Z3372,Z3372⟩⟩,⟨⟨(R Z617 u80 80),(R Z4714 u120 120),Z7702,(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),Z5437,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,(R (R Z6944 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R (R Z7072 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4767 u8 8) u63 63) u127 127),Z7735,(R Z746 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5483 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z172,(R (R Z4011 u8 8) u100 100),(R (R Z7277 u44 44) u64 64),Z172⟩,⟨(R u93 Z1070 93),(R Z4911 u100 100),Z7813,(R u93 Z1070 93)⟩,⟨(R u102 Z1974 102),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6512,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z386,(R (R Z4251 u63 63) u127 127),(R (R (R Z7437 u16 16) u44 44) u80 80),Z386⟩,⟨Z1335,Z5096,Z1335,Z1335⟩,⟨Z2218,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2218,Z2218⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z543,(R (R Z4512 u63 63) u127 127),Z7534,Z543⟩,⟨(R u29 Z1472 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2362 109),Z6120,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z6842,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7127 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u8 8),(R Z7751 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1755 102),(R (R Z5520 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2586 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z4062,(R (R Z7305 u16 16) u80 80),Z244⟩,⟨Z1139,Z4972,(R (R Z7832 u44 44) u64 64),Z1139⟩,⟨(R (R Z2053 u8 8) u38 38),(R (R Z5701 u63 63) u127 127),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,(R Z4354 u120 120),(R (R Z7453 u16 16) u80 80),Z459⟩,⟨Z1363,Z5125,Z1363,Z1363⟩,⟨Z2238,Z5986,Z2238,Z2238⟩,⟨Z3306,Z6731,Z3306,Z3306⟩⟩,⟨⟨Z562,(R (R Z4574 u100 100) u120 120),Z7592,Z562⟩,⟨(R u93 Z1494 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6172,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3505,Z6858,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,Z7183,(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R Z4831 u8 8),(R Z7775 u64 64),(R Z958 u20 20)⟩,⟨Z1822,(R (R Z5562 u103 103) u120 120),Z1822,Z1822⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4120 u63 63) u127 127),(R Z7370 u44 44),(R u102 Z286 102)⟩,⟨Z1193,(R (R Z5011 u63 63) u127 127),Z1193,Z1193⟩,⟨(R Z2159 u44 44),Z5745,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2982,Z6588,Z2982,Z2982⟩⟩,⟨⟨Z496,(R Z4405 u120 120),(R (R (R Z7469 u16 16) u44 44) u80 80),Z496⟩,⟨Z1401,(R Z5155 u100 100),Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6022,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,Z6774,Z3331,Z3331⟩⟩,⟨⟨Z599,(R (R Z4672 u63 63) u127 127),(R Z7616 u44 44),Z599⟩,⟨(R u29 Z1510 29),Z5420,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2485 u80 80),Z6220,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,(R Z6877 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,Z7218,(R u65 Z116 65)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),(R Z7795 u64 64),(R u84 Z1019 84)⟩,⟨(R u102 Z1954 102),(R Z5594 u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2757 u38 38),Z6428,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4186 u63 63) u127 127),(R (R Z7406 u16 16) u80 80),(R Z325 u8 8)⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨Z2180,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2180,Z2180⟩,⟨Z3045,(R Z6626 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z512,(R Z4456 u120 120),(R (R Z7486 u16 16) u80 80),Z512⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R u109 Z2325 109),(R Z6074 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,Z6802,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4731 u63 63) u127 127),Z7707,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3642,Z6951,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7076 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R Z4773 u8 8),Z7739,(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5490 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4022 u8 8),Z7287,(R u84 Z179 84)⟩,⟨(R u93 Z1083 93),Z4923,(R Z7817 u64 64),(R u93 Z1083 93)⟩,⟨Z1984,(R (R Z5662 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2841,Z6524,Z2841,Z2841⟩⟩,⟨⟨(R Z402 u88 88),Z4316,(R (R Z7441 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1347,Z5103,Z1347,Z1347⟩,⟨Z2222,(R (R Z5868 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6676,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z547,Z4529,(R Z7547 u44 44),Z547⟩,⟨(R u29 Z1479 29),(R Z5254 u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2382,Z6136,Z2382,Z2382⟩,⟨Z3464,Z6846,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R Z7144 u64 64),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R (R (R Z4812 u8 8) u63 63) u127 127),Z7755,(R Z906 u20 20)⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4072,(R Z7313 u44 44),(R Z268 u8 8)⟩,⟨(R Z1144 u88 88),Z4979,(R Z7841 u64 64),(R Z1144 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5711 u100 100),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6560,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4364,(R (R Z7457 u16 16) u80 80),Z471⟩,⟨Z1374,Z5131,Z1374,Z1374⟩,⟨Z2269,Z5996,Z2269,Z2269⟩,⟨(R (R Z3314 u120 120) u127 127),Z6743,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z567,(R Z4627 u103 103),(R Z7598 u44 44),Z567⟩,⟨(R u93 Z1498 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6182,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3546,(R Z6862 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R Z7194 u16 16) u80 80),Z88⟩,⟨(R u84 Z967 84),(R Z4842 u8 8),(R Z7779 u44 44),(R u84 Z967 84)⟩,⟨Z1830,Z5570,Z1830,Z1830⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6388,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z290,Z4146,(R Z7378 u44 44),Z290⟩,⟨(R Z1198 u88 88),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2164,(R (R Z5752 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2992,(R Z6600 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z500,(R (R Z4418 u63 63) u127 127),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z500⟩,⟨Z1408,(R Z5174 u120 120),Z1408,Z1408⟩,⟨(R u109 Z2313 109),Z6030,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z6784 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z606,(R (R Z4691 u63 63) u127 127),(R Z7626 u64 64),Z606⟩,⟨(R u93 Z1530 93),Z5425,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R Z6883 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u8 8),Z7244,(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R (R Z4881 u8 8) u103 103),(R Z7799 u44 44),(R u84 Z1029 84)⟩,⟨(R u102 Z1961 102),(R (R Z5607 u63 63) u127 127),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2777 102),Z6438,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z332,Z4198,(R (R Z7413 u16 16) u80 80),Z332⟩,⟨(R u93 Z1287 93),Z5066,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2185,(R (R Z5833 u103 103) u120 120),Z2185,Z2185⟩,⟨(R Z3049 u124 124),(R Z6636 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z519,(R (R Z4467 u63 63) u127 127),Z7512,Z519⟩,⟨Z1440,Z5220,Z1440,Z1440⟩,⟨(R u45 Z2330 45),Z6088,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,Z6810,Z3422,Z3422⟩⟩,⟨⟨(R Z692 u16 16),(R Z4739 u8 8),(R Z7712 u44 44),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),Z5452,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R (R Z7021 u44 44) u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z776,(R Z4779 u8 8),Z7743,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4035 u8 8) u120 120),(R (R Z7296 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u24 Z1099 24),(R (R Z4936 u63 63) u127 127),(R Z7821 u44 44),(R u24 Z1099 24)⟩,⟨Z1999,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1999,Z1999⟩,⟨(R u24 Z2847 24),Z6534,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z406,Z4322,(R (R Z7445 u16 16) u80 80),Z406⟩,⟨Z1353,Z5113,Z1353,Z1353⟩,⟨Z2229,Z5962,Z2229,Z2229⟩,⟨(R Z3181 u64 64),Z6694,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,Z4546,(R Z7556 u64 64),Z554⟩,⟨(R u93 Z1486 93),Z5261,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),Z6146,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,Z6850,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z7151 u64 64),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),(R (R Z4818 u8 8) u103 103),(R Z7765 u64 64),(R u84 Z921 84)⟩,⟨Z1791,Z5536,Z1791,Z1791⟩,⟨(R u113 Z2604 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z275,Z4094,Z7324,Z275⟩,⟨Z1148,(R (R Z4990 u63 63) u127 127),(R Z7847 u64 64),Z1148⟩,⟨(R u109 Z2116 109),(R Z5730 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z6570,Z2952,Z2952⟩⟩,⟨⟨Z478,(R (R Z4368 u63 63) u127 127),(R (R (R Z7461 u16 16) u44 44) u80 80),Z478⟩,⟨Z1382,Z5141,Z1382,Z1382⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6004 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3318,Z6755,Z3318,Z3318⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7604 u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R Z5303 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2469,Z6198,Z2469,Z2469⟩,⟨Z3564,(R Z6866 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R (R Z7198 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u84 Z972 84),(R (R Z4849 u8 8) u100 100),Z7783,(R u84 Z972 84)⟩,⟨(R Z1839 u44 44),Z5579,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2713 113),Z6412,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z294,Z4162,(R Z7397 u64 64),Z294⟩,⟨(R u24 Z1205 24),(R (R Z5041 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2171,(R (R Z5770 u100 100) u120 120),Z2171,Z2171⟩,⟨(R Z2996 u124 124),Z6608,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z504,Z4426,(R (R Z7477 u16 16) u80 80),Z504⟩,⟨Z1412,Z5181,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z6046,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,(R (R Z6788 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z613 u80 80),Z4702,Z7693,(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6251,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,(R (R Z6937 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3990 u8 8),(R Z7258 u44 44),(R u65 Z130 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4887 u8 8),Z7804,(R (R u84 Z1036 84) u88 88)⟩,⟨(R u102 Z1965 102),(R Z5627 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2787,(R Z6446 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z347,Z4211,(R (R Z7417 u16 16) u80 80),Z347⟩,⟨Z1304,(R (R Z5072 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2189,(R (R Z5842 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u60 Z3056 60),(R Z6646 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z528,(R Z4481 u103 103),(R Z7521 u64 64),Z528⟩,⟨Z1445,(R Z5227 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6096,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3432,(R Z6817 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z696,(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z7722 u64 64),Z696⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2523 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3680,Z7043,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36832 ok36832)
