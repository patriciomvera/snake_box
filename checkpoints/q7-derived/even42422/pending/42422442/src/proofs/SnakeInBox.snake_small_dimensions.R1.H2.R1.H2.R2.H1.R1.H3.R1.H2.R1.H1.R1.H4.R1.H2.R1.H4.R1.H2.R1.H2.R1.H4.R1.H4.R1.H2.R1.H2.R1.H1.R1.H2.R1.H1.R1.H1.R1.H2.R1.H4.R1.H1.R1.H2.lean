import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s23952 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087719478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 17181032462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 8781623070961850581072) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95117487743115) (lf 7526983229984559317008) (lf 95117487743115) (lf 95117487743115)) (node (lf 1515577) (lf 1008906378532208694) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 9002749780780306956310) (lf 679963) (lf 679963)) (lf 3309861)) (node (node (lf 10537312389) (lf 7895981168451274506268) (lf 10537312389) (lf 10537312389)) (node (lf 106115624304824) (lf 738675560569667598) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163)) (lf 3244369)) (node (node (lf 6509813777) (lf 963857187447832606) (lf 6509813777) (lf 6509813777)) (node (lf 130306155323533) (lf 1107999865797787728) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 17181818990) (lf 15906726093) (lf 15906726093)) (lf 89620666974236))) (node (node (node (lf 2483134469) (lf 10939383880) (lf 2483134469) (lf 2483134469)) (node (lf 3691421747) (lf 7896071250339426730030) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 8781695092272004923406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825528) (lf 1153051262549065832) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7527046286980976582794) (lf 810727102596153360) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 516139) (lf 12885540928) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 7969885235038023893014) (lf 6510321749) (lf 6510321749)) (lf 3522863)) (node (node (lf 12282224791) (lf 10469572636) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 891797948437413910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 9076870032243798425638) (lf 15906709733) (lf 15906709733)) (lf 3440987)) (node (node (lf 88255274414891845003001860) (lf 810742494416699432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100949364644899552838074382) (lf 8560027917512914272268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 9076770962947600744504) (lf 131957436268774) (lf 131957436268774)) (lf 13087506460))) (node (node (node (lf 4764852231) (lf 13691805772) (lf 4764852231) (lf 4764852231)) (node (lf 101716973740197) (lf 819754093462863924) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 101165002326036) (lf 135804116066455) (lf 135804116066455)) (lf 141303419248833)) (node (node (lf 96217938911367) (lf 1080943082922901520) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575917) (lf 639048) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 14564139159) (lf 810734797835272222) (lf 14564139159) (lf 14564139159)) (node (lf 1035945575395639430) (lf 1044926383417786406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 129755526299716) (lf 15638257863) (lf 15638257863)) (lf 3285391)) (node (node (lf 1035927981531652258) (lf 105558351282216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750395921) (lf 8560172032700990390284) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 8560226106682844512324) (lf 132507192107217) (lf 132507192107217)) (lf 1008913529518686238))) (node (node (node (lf 9664774276) (lf 15033172035) (lf 9664774276) (lf 9664774276)) (node (lf 65424767508503) (lf 8265105214304626065460) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385289) (lf 7969885233938512265236) (lf 5973385289) (lf 5973385289)) (lf 3260685)) (node (node (lf 1543675923) (lf 711654508266242076) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 14227767374) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 7305793448880598712356) (lf 141302345490641) (lf 141302345490641)) (lf 3293511)) (node (node (lf 846763051944411276) (lf 8264925058224903012382) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1053954476615417994) (lf 2097307) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807456308923179341512744) (lf 134154378182736) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3219847)) (node (node (lf 15772016811) (lf 639016) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430928) (lf 90169483231246) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577880243) (lf 9002947965552190685254) (lf 16577880243) (lf 16577880243)) (lf 1008900885470511148)))) (node (node (node (node (lf 1335429) (lf 105564055650368) (lf 1335429) (lf 1335429)) (node (lf 11142328842320922066958) (lf 112161729380396) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974726248130400518164) (lf 7305793436785970806798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 9003056057440805912656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321394720901) (lf 86871082516496) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737953558569) (lf 123157516910646) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 108861718052886) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 14295408773) (lf 810733699665920028) (lf 14295408773) (lf 14295408773)) (node (lf 140750441906360) (lf 891797947900542990) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892547) (lf 7305739406784581795878) (lf 1892547) (lf 1892547)) (lf 3473749)) (node (node (lf 6510092317) (lf 8855355976573503766558) (lf 6510092317) (lf 6510092317)) (node (lf 8707800064226900869260) (lf 140753998143606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 8560172056890246201400) (lf 16175177901) (lf 16175177901)) (lf 864780749122306076))) (node (node (node (lf 1155205) (lf 117660831105096) (lf 1155205) (lf 1155205)) (node (lf 12282388627) (lf 1008901980485648430) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 6051207677487115059220) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007731) (lf 1153055660595642472) (lf 1007731) (lf 1007731))) (node (node (lf 25840603766799) (lf 7527091316375616405520) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564861) (lf 116561118134336) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 8560226081394077073430) (lf 6241820701) (lf 6241820701)) (lf 3473717)) (node (node (lf 14429905047) (lf 8265060165114212745244) (lf 14429905047) (lf 14429905047)) (node (lf 954875284410613892) (lf 1107970730551590934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443613413) (lf 108863999754296) (lf 16443613413) (lf 16443613413)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62127843434573) (lf 108861046964236) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407344877742) (lf 1153049060304551992) (lf 131407344877742) (lf 131407344877742)) (lf 810737553727979550))) (node (node (node (lf 1171591) (lf 131954482479182) (lf 1171591) (lf 1171591)) (node (lf 134702591025317) (lf 7527136372163099492404) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 135249863294996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3219847)) (node (node (lf 783713206245908614) (lf 8855355968876922372112) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4094009373) (lf 14362001480) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 118758262374436) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 1777849) (lf 86866653413406) (lf 1777849) (lf 1777849)) (node (lf 48933703852103) (lf 13154607172) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 114362497499206) (lf 16040911015) (lf 16040911015)) (lf 3457393)) (node (node (lf 31338833174565) (lf 1080969471201902632) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843385361) (lf 8707754992490189996044) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 8560262135479863541828) (lf 141303419347177) (lf 141303419347177)) (lf 13087522846))) (node (node (node (lf 11476770955) (lf 16107724912) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 864791188845625398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 8560226080294565445652) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 14161436819) (lf 8855148809891132719132) (lf 14161436819) (lf 14161436819)) (node (lf 4228309023) (lf 15033172046) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 7969885242734605287460) (lf 141302345441489) (lf 141302345441489)) (lf 3457353)) (node (node (lf 8117414155484147122316) (lf 98966650126366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928820162573) (lf 936856485035114564) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249700) (lf 129756868477016) (lf 15638249700) (lf 15638249700)) (lf 878288798419763216)) (node (node (lf 11068316684945203691532) (lf 1080981565829988392) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7718215763) (lf 7969732108252646506510) (lf 7718215763) (lf 7718215763)) (node (lf 7852564533) (lf 8781623065464292442182) (lf 7852564533) (lf 7852564533)) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 1008913531800387648) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 117659287601196) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771141) (lf 7674737325460087685134) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913337) (lf 9076897076931306881104) (lf 7986913337) (lf 7986913337))) (node (node (lf 112710479126669) (lf 79169669365776) (lf 112710479126669) (lf 112710479126669)) (node (lf 4362543157) (lf 954868679756546112) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 130851950936086) (lf 1827027) (lf 1827027)) (lf 3440941)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 680003) (lf 1071941932995690510) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 7969876236634862157862) (lf 1925283) (lf 1925283)) (lf 3408215)) (node (node (lf 319523) (lf 10603839518) (lf 319523) (lf 319523)) (node (lf 61028331806791) (lf 7969633027961332547596) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906480301) (lf 8560181064089500958776) (lf 15906480301) (lf 15906480301)) (lf 107212853329948))) (node (node (node (lf 10000375941) (lf 112155421147203) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 963865983540903982) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 7305649324896429572116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140753864851676)) (node (node (lf 81605370651179753903570950) (lf 864770298527350800) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 8781695096670051434518) (lf 1843421) (lf 1843421)) (lf 3408183)) (node (node (lf 118208171532423) (lf 1080949679992717340) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630279) (lf 891802896575283236) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 129754720993336) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 30239724216359) (lf 864790088797028392) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523123217) (lf 134149814779916) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856913489) (lf 7674737355146901635140) (lf 62129856913489) (lf 62129856913489)) (lf 918821190502998046))) (node (node (node (lf 10134610055) (lf 963886881576763476) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 918833285130944564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 7969822183543728963604) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 44531361898509) (lf 9664315408) (lf 44531361898509) (lf 44531361898509)) (node (lf 1581245) (lf 963882476215320652) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 135250937036836) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 221195) (lf 10603528222) (lf 221195) (lf 221195)) (node (lf 57729796874309) (lf 15570526312) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 130855172161606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619)) (node (node (lf 1333122668064743460) (lf 116553870278696) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 132506252353741) (lf 9076770938758344933388) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014928) (lf 9003056050843736145988) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1335336))) (node (node (node (lf 7453250302387237781643) (lf 7526974222785304559632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505339063) (lf 8855301946572114755638) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 9076843000750429503508) (lf 761939) (lf 761939)) (lf 3391773)) (node (node (lf 29139004465157) (lf 864776894657396764) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575583) (lf 123159530176596) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 9002902910864219226148) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457357)) (node (node (lf 855771350710796430) (lf 100066161770526) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827885064449117683724) (lf 972886381565771846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 79170072240144)) (node (node (lf 95119232770189) (lf 16107044904) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 9076536752677232869390) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 8781695123058330501190) (lf 16443547861) (lf 16443547861)) (lf 12080144436)))) (node (node (node (node (lf 1597579) (lf 12885450816) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 819750794927980590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834406084) (lf 7969930266636251168782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852597337) (lf 9003056061838852423768) (lf 7852597337) (lf 7852597337))) (node (node (lf 112711552966797) (lf 9664004112) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 7305793441184017317910) (lf 1728667) (lf 1728667)) (lf 3359023)) (node (node (lf 10671546515) (lf 8265006121918684200988) (lf 10671546515) (lf 10671546515)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 9076689888258703278118) (lf 7315726437) (lf 7315726437)) (lf 3211609)) (node (node (lf 1466531) (lf 8855401012569777553438) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 90169349013516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856897071) (lf 8560226100085774745656) (lf 62129856897071) (lf 62129856897071)) (lf 1008913529384468508))) (node (node (node (lf 13221666949) (lf 1008918473160097859) (lf 13221666949) (lf 13221666949)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 7231871355800711905300) (lf 122610110881991) (lf 122610110881991)) (lf 134156258083004)) (node (node (lf 87420906365063) (lf 79170072281104) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466523) (lf 13690830920) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 7305658340891777351716) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 12416376981) (lf 8855401011470265925660) (lf 12416376981) (lf 12416376981)) (node (lf 126458200121538) (lf 882796796832153638) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 108864805060676) (lf 7449927751) (lf 7449927751)) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 1008906378532012072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395977) (lf 7969822179145682452492) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 9002902928456405270596) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 107212987547678))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 7969876226739257507860) (lf 6510288983) (lf 6510288983)) (lf 3358987)) (node (node (lf 114908697059469) (lf 131951059927056) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992669) (lf 116561923440716) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 7969822192339821985828) (lf 6510288977) (lf 6510288977)) (lf 3162439)) (node (node (lf 1269899) (lf 8264916051025648255006) (lf 1269899) (lf 1269899)) (node (lf 12101532535098593321030) (lf 16375832692) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7584161865) (lf 118761215164496) (lf 7584161865) (lf 7584161865)) (lf 3473785)) (node (node (lf 11745468587) (lf 112155421147176) (lf 11745468587) (lf 11745468587)) (node (lf 131956429430988) (lf 6051198666989325418510) (lf 131956429430988) (lf 131956429430988)) (node (lf 1153054011731804368) (lf 7969930297422576746566) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 878307491996762156))) (node (node (node (lf 42334217707533) (lf 85771570872336) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925142) (lf 12214403126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 7231862349700968775702) (lf 778323) (lf 778323)) (lf 3440927)) (node (node (lf 12147925139) (lf 1008892084880736284) (lf 12147925139) (lf 12147925139)) (node (lf 864796144030826654) (lf 131955757547606) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 9076843009546522525732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408207)) (node (node (lf 2080612369) (lf 8265006123018195828766) (lf 2080612369) (lf 2080612369)) (node (lf 114912724082829) (lf 1107994370387132486) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 130857722298476) (lf 62129722466349) (lf 62129722466349)) (lf 9664225296)) (node (node (lf 1062952877763674276) (lf 100067101294636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 118756785979406) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 9076870049835984470086) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 963870386754863158))))) (node (node (node (node (node (lf 1106053) (lf 105564055601216) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 11543314476) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 7305739393590442262542) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259798) (lf 9076770976141740277840) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 112709673787531) (lf 711647911196475408) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737953558581) (lf 12214452278) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007691) (lf 9076536757075279380502) (lf 1007691) (lf 1007691)) (lf 3227943)) (node (node (lf 12147990677) (lf 8264916049926136627228) (lf 12147990677) (lf 12147990677)) (node (lf 1153027620231151800) (lf 747682759824424974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 130853024677926) (lf 1876131) (lf 1876131)) (lf 3375445)) (node (node (lf 6510092319) (lf 1080950779504295966) (lf 6510092319) (lf 6510092319)) (node (lf 130305886822541) (lf 1044953871208480856) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 7305793459875714990136) (lf 15906726061) (lf 15906726061)) (lf 107212853018652))) (node (node (node (lf 4630618117) (lf 5235081283) (lf 4630618117) (lf 4630618117)) (node (lf 7717953587) (lf 8855301942174068244526) (lf 7717953587) (lf 7717953587)) (node (lf 9003002018649834291348) (lf 9076842997451894620174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1693418338862694456) (lf 9076870068527682142312) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7527046286980775231620) (lf 810727102998806544) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 417835) (lf 7896161332227578953792) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 8560181045397803286550) (lf 6510321741) (lf 6510321741)) (lf 3375413)) (node (node (lf 14429708439) (lf 918820091125661724) (lf 14429708439) (lf 14429708439)) (node (lf 97926681115941660810297348) (lf 936833944711200790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1153052357631524902) (lf 16443580645) (lf 16443580645)) (lf 3473755)) (node (node (lf 99517413499013) (lf 864785690750451752) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 8560036924712169029644) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 8781695115361749106744) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 89620801191966))) (node (node (node (lf 2617434119) (lf 117653516173379) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 118757188632596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303352131776)) (node (node (lf 711647915559436422) (lf 9664266256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362575901) (lf 14227767368) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 3375425)) (node (node (lf 1515669) (lf 819741997224230942) (lf 1515669) (lf 1515669)) (node (lf 44535120453701) (lf 1071947981182058534) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 130855037943876) (lf 15638257831) (lf 15638257831)) (lf 3375473)) (node (node (lf 1035923583015338118) (lf 954868679756480552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 1153029266142167052) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 8707800059272789360708) (lf 141303419363561) (lf 141303419363561)) (lf 1080971123556745246))) (node (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 8560181044298291658772) (lf 6510288969) (lf 6510288969)) (lf 3162383)) (node (node (lf 10134659219) (lf 7822131141761518780444) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 1008923970718318670) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 7969876235535350530084) (lf 123709890961617) (lf 123709890961617)) (lf 3375433)) (node (node (lf 990878240020267148) (lf 95668115193886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 2097275) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 135253889826896) (lf 131957033582820) (lf 131957033582820)) (lf 3416479)) (node (node (lf 8633859947400709554314) (lf 1008922871206674472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898653840) (lf 6789140487533087719438) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16309182643) (lf 9076734941847163109446) (lf 16309182643) (lf 16309182643)) (lf 11544059948)))) (node (node (node (node (lf 1597573) (lf 107215269249088) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 11543363628) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307530437) (lf 7674728318260832927758) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805122822326) (lf 9076843033735778336848) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 95117487743109) (lf 810727101253877776) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543159) (lf 131953610063926) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 118757322850326) (lf 1810643) (lf 1810643)) (lf 3457321)) (node (node (lf 14295670933) (lf 8264952078723155656732) (lf 14295670933) (lf 14295670933)) (node (lf 565315) (lf 936833944174329870) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 7969822193439333613606) (lf 1892515) (lf 1892515)) (lf 3490133)) (node (node (lf 6510092305) (lf 112160789856286) (lf 6510092305) (lf 6510092305)) (node (lf 8707854109071898132620) (lf 6051171644292049518604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 9076680890955053170744) (lf 132507057627309) (lf 132507057627309)) (lf 878307490923020316))) (node (node (node (lf 1220741) (lf 131954482479176) (lf 1220741) (lf 1220741)) (node (lf 16308953267) (lf 11677532206) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 90169885884436) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985325) (lf 1153056760107286632) (lf 17248985325) (lf 17248985325))) (node (node (lf 43432789811215) (lf 819734302253563920) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548467) (lf 8265105220901695832128) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 9076734915458884042774) (lf 6241755165) (lf 6241755165)) (lf 3506485)) (node (node (lf 100615985488019) (lf 8855355975473992138780) (lf 100615985488019) (lf 100615985488019)) (node (lf 1026932878448541828) (lf 11007123492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 114361557975096) (lf 15906676933) (lf 15906676933)) (lf 3440993)) (node (node (lf 1026919682161262724) (lf 95662343831592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523155985) (lf 118756651761676) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 9076897063737167347768) (lf 1974385) (lf 1974385)) (lf 864780749256523806))) (node (node (node (lf 1237127) (lf 1335374) (lf 1237127) (lf 1237127)) (node (lf 134702591025301) (lf 7896071253637961613364) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 7231952420594004721684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 783713206178758790) (lf 112159850332176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953559221) (lf 1080987063388209224) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 127554355527716) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 118759605059732) (lf 954849988058611742) (lf 118759605059732) (lf 118759605059732)) (node (lf 57729796874311) (lf 13288824902) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 118760544075846) (lf 16577781959) (lf 16577781959)) (lf 3482023)) (node (node (lf 57727112241189) (lf 12885426216) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192721) (lf 1153030365653811212) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 8707836088069808390212) (lf 132507057856721) (lf 132507057856721)) (lf 94568939094056))) (node (node (node (lf 13624254603) (lf 702640709391581200) (lf 13624254603) (lf 13624254603)) (node (lf 93696104703966975552176150) (lf 7527136373262611120182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 9076734914359372414996) (lf 15101272279) (lf 15101272279)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243487) (lf 16107044942) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 8560181053094384680996) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490121)) (node (node (lf 1302559) (lf 7084369466302363254814) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 972885282054144068) (lf 59928551661581) (lf 59928551661581)) (node (lf 16108036326) (lf 130856380121176) (lf 16108036326) (lf 16108036326)) (lf 107212047712272)) (node (node (lf 11068532865973856059428) (lf 14362001448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 8560027918612425900046) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 9002983994349209714758) (lf 7852433461) (lf 7852433461)) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 1080969474624847936) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 123156845821996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 7969885230639977381902) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986815065) (lf 1153056758496673872) (lf 7986815065) (lf 7986815065))) (node (node (lf 112711552868493) (lf 954842291477217296) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 963875879145504832) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 135249997512726) (lf 1827019) (lf 1827019)) (lf 3457325)) (node (node (lf 1237015) (lf 7527136358968959959068) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1071934784895041550) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 8560172046994641551398) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 1351843) (lf 7896161313535881281566) (lf 1351843) (lf 1351843)) (node (lf 44535523106831) (lf 8559928838321111941132) (lf 44535523106831) (lf 44535523106831)) (node (lf 8855504637150434525356) (lf 9002902921859335503928) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 963859940924637212))) (node (node (node (lf 11074117765) (lf 112163272900684) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 1008901980485697582) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 7969732111551181389844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140753864851644)) (node (node (lf 81605370723237347941498886) (lf 7822284257551779889168) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1564843) (lf 131954281152576) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 9076843001849941131286) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 118209782210711) (lf 10469621788) (lf 118209782210711) (lf 118209782210711)) (node (lf 47834058006599) (lf 1107975676541976612) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 130854232637496) (lf 15369543845) (lf 15369543845)) (lf 3539297)) (node (node (lf 25841275035655) (lf 1008905279020367912) (lf 25841275035655) (lf 25841275035655)) (node (lf 62128917192783) (lf 135249326424076) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 7969885260326791331908) (lf 62129722695761) (lf 62129722695761)) (lf 918841536971112478))) (node (node (node (lf 11208351879) (lf 1008922871206674499) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 98961281581108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 8560117993903508357140) (lf 48934106603593) (lf 48934106603593)) (lf 3514795)) (node (node (lf 5435957263) (lf 116557896908816) (lf 5435957263) (lf 5435957263)) (node (lf 12685058221) (lf 1008918473160114252) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 17181212708) (lf 14967038111) (lf 14967038111)) (lf 3195205)) (node (node (lf 1286299) (lf 774706002158518302) (lf 1286299) (lf 1286299)) (node (lf 57730333745221) (lf 15838961772) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 134153707094086) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 1400875) (lf 123151745351720) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 9076842996352382992396) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153054011731837160) (lf 9076843027138708570180) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 783720904101576748))) (node (node (node (lf 1155085) (lf 702640711941718032) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 6125057705276382412822) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 46732801187861) (lf 918820090991149084) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 131955623329876) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214430691536) (lf 9076689887159191650340) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490125)) (node (node (lf 999886538786652302) (lf 7527136360068471586846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114947084) (lf 1044943975603830854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 1080943082922860560)) (node (node (lf 130303739125901) (lf 810742495758942252) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 1153011674090078222) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 9003056051943247773766) (lf 16443547829) (lf 16443547829)) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (node (lf 1071961176664227982) (lf 7896026214343152943150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117540287063797563540) (lf 8560226076996030562318) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852597305) (lf 9076843038133824847960) (lf 7852597305) (lf 7852597305))) (node (node (lf 6346382602072256233604) (lf 8264916043329066860560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526453) (lf 8265060184905422045248) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 7674728322658879438870) (lf 1663131) (lf 1663131)) (lf 3408175)) (node (node (lf 12282159251) (lf 8855301932278463594524) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8560262118987189125158) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 100948774286038799349235726) (lf 7231862344203410636812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 9076734934150581715000) (lf 62129856700463) (lf 62129856700463)) (lf 1080971123422527516))) (node (node (node (lf 13221798021) (lf 1080976068271767619) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 7305658332095684329492) (lf 135804250415303) (lf 135804250415303)) (lf 17248952545)) (node (node (lf 96216999387271) (lf 954842291477479440) (lf 96216999387271) (lf 96216999387271)) (node (lf 1400987) (lf 117653516173384) (lf 1400987) (lf 1400987)) (node (lf 1810637) (lf 7969741127546529169444) (lf 1810637) (lf 1810637)) (lf 3391803)) (node (node (lf 14563860629) (lf 117658213859356) (lf 14563860629) (lf 14563860629)) (node (lf 117661100425350) (lf 891803996086911014) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927719) (lf 114362363281476) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 100617059360903) (lf 1080963973643681832) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418185) (lf 8560117989505461846028) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921232) (lf 9076689904751377694788) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 954849988058832926))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 1008905279020580916) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 8560172037099036901396) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 14026940559) (lf 711654505716105244) (lf 14026940559) (lf 14026940559)) (node (lf 1548461) (lf 117661435084876) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600517712) (lf 8560118002699601379364) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211591)) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 5302231115) (lf 16510050422) (lf 5302231115) (lf 5302231115)) (node (lf 7584161833) (lf 127557308317776) (lf 7584161833) (lf 7584161833)) (lf 3506553)) (node (node (lf 11611234443) (lf 1008918473160097832) (lf 11611234443) (lf 11611234443)) (node (lf 123159329734800) (lf 6051207674188580175886) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577896691) (lf 8560226107782356140102) (lf 16577896691) (lf 16577896691)) (lf 107213927022636))) (node (node (node (lf 42334217805837) (lf 711647908646338576) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 7305649325995941199894) (lf 778315) (lf 778315)) (lf 3473695)) (node (node (lf 14295408787) (lf 1080949679992406044) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 101166210285606) (lf 1892581) (lf 1892581)) (lf 3457359)) (node (node (lf 4362330141) (lf 8855301933377975222302) (lf 4362330141) (lf 4362330141)) (node (lf 130305886871693) (lf 1107994368239648838) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 17181802604) (lf 59930162339885) (lf 59930162339885)) (lf 13087408144)) (node (node (lf 1062944631225090188) (lf 864785691287486508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 127552879132686) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 1153052359779008582) (lf 2023543) (lf 2023543)) (lf 1008906383028650038))))) (node (node (node (node (node (lf 1138821) (lf 107215269199936) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 7896125292435443646508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 7969822180245194080270) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259766) (lf 8707908152260916215888) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 95118293049483) (lf 7822131135164449013776) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (node (lf 614427) (lf 91269531746326) (lf 614427) (lf 614427)) (lf 3309863)) (node (node (lf 14295474325) (lf 94568469331996) (lf 14295474325) (lf 14295474325)) (node (lf 140750441922748) (lf 10403037198) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 135251071254566) (lf 1925351) (lf 1925351)) (lf 3391829)) (node (node (lf 4362313745) (lf 10603790366) (lf 4362313745) (lf 4362313745)) (node (lf 8707854109071898132676) (lf 1108016360619688046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 7674728341350577111096) (lf 16175177957) (lf 16175177957)) (lf 774708756574732316))) (node (node (node (lf 4630683653) (lf 13086867528) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1153049057485979662) (lf 1761367) (lf 1761367)) (node (lf 1693418338057388088) (lf 1153052362060709992) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7527046286980976582788) (lf 8264952072126085890064) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1007667) (lf 8265096213702441074752) (lf 1007667) (lf 1007667)) (node (lf 6510321693) (lf 8707754997987748134934) (lf 6510321693) (lf 6510321693)) (lf 3391797)) (node (node (lf 12282159239) (lf 7822338307344378200092) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 972862741730230294) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1153056755678101542) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 810742502000967812) (lf 1008900880973791272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535523156041) (lf 101164465455116) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268718) (lf 9003056044246666379320) (lf 131957436268718) (lf 131957436268718)) (lf 107212987236382))) (node (node (node (lf 4764917767) (lf 123156241842254) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 127553281785876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162371)) (node (node (lf 783705509597364358) (lf 7822338300747308433424) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4094074925) (lf 1008923970718318664) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 108862657576996) (lf 6510338127) (lf 6510338127)) (lf 3408193)) (node (node (lf 1777813) (lf 864777994169024542) (lf 1777813) (lf 1777813)) (node (lf 48933166964805) (lf 1107976778201088038) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 135253084520516) (lf 16577847527) (lf 16577847527)) (lf 3408241)) (node (node (lf 1035927981061849222) (lf 963875879145439272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192777) (lf 7969885229540465754124) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 9002947964452679057476) (lf 132507192074449) (lf 132507192074449)) (lf 10940039198))) (node (node (node (lf 80396297311661228071944203) (lf 16107462768) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93694038668630720082395158) (lf 123157382692916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 9002902902068126203924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211535)) (node (node (lf 12013707411) (lf 7895918118056491204636) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 1080981565829988430) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 8560172045895129923620) (lf 141302345474265) (lf 141302345474265)) (lf 3408201)) (node (node (lf 990895282651873428) (lf 810734799580200990) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 59928820162629) (lf 891820488761327684) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 17181573200) (lf 131957033582820) (lf 131957033582820)) (lf 3383707)) (node (node (lf 1417261) (lf 1080980466318344232) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7231862345302922264590) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 8560262136579375169606) (lf 2007157) (lf 2007157)) (lf 11543273516)))) (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 7896161321232462676012) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771155) (lf 7969876223440722624526) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913385) (lf 1153049061915164752) (lf 7986913385) (lf 7986913385))) (node (node (lf 112709673787525) (lf 819734300642836496) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825655849) (lf 918839882200711232) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 127553416003606) (lf 1810635) (lf 1810635)) (lf 3375405)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 581699) (lf 972862741193359374) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9076626837863919976486) (lf 1990891) (lf 1990891)) (lf 3539285)) (node (node (lf 1297089471254331408) (lf 963857187447881758) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 8707854107422429315212) (lf 78074720927756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 7674737348549831868472) (lf 15906676941) (lf 15906676941)) (lf 918841536836894748))) (node (node (node (lf 1351813) (lf 589891) (lf 1351813) (lf 1351813)) (node (lf 8929043885775664726162) (lf 8265060175009817395246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 6789140490831622602772) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985277) (lf 1153056760509939822) (lf 17248985277) (lf 17248985277))) (node (node (lf 43433863553039) (lf 100065222246416) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548459) (lf 8855401031261475225664) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 8560262110191096102934) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 118208171532435) (lf 112160655638556) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276495052932) (lf 11006861348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 118759604551736) (lf 15906676901) (lf 15906676901)) (lf 3473761)) (node (node (lf 8412526040113556504708) (lf 1080959575597105192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412361) (lf 127552744914956) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1153055657374416952) (lf 62129856946281) (lf 62129856946281)) (lf 878307491057238046))) (node (node (node (lf 1368199) (lf 639043) (lf 1368199) (lf 1368199)) (node (lf 134702322458773) (lf 8265006135112823734324) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 7305739396888977145876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 1187857) (lf 1008885487811280912) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 15033172040) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 130852890460196) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 237595) (lf 1008893184392364062) (lf 237595) (lf 237595)) (node (lf 57730333745223) (lf 13959913552) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 127556637229126) (lf 16577781927) (lf 16577781927)) (lf 3506545)) (node (node (lf 57728185999399) (lf 112155286896680) (lf 57728185999399) (lf 57728185999399)) (node (lf 101553310987325458780586000) (lf 1153035863212032012) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419347153) (lf 9076770969544670511172) (lf 141303419347153) (lf 141303419347153)) (lf 13086867496))) (node (node (node (lf 11476787339) (lf 6641530507245635469328) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 7822284278442500816950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 8560262109091584475156) (lf 15101272277) (lf 15101272277)) (lf 3211543)) (node (node (lf 1220629) (lf 783712100156768284) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 8855401042256591503444) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 8707755005684329529380) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391821)) (node (node (lf 2080563215) (lf 819741998834958366) (lf 2080563215) (lf 2080563215)) (node (lf 100344827939109294114947140) (lf 1044942876092203076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16108036324) (lf 135254426697816) (lf 16108036324) (lf 16108036324)) (lf 878307490117713936)) (node (node (lf 11068532865973856059404) (lf 1080987063388209192) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309199059) (lf 8781388847497343172622) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 9076770970644182138950) (lf 16443662549) (lf 16443662549)) (lf 864790095440904244)))) (node (node (node (node (lf 1204363) (lf 12885426211) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 131952938975276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 8560181040999756775438) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986815033) (lf 8707908156658962727000) (lf 7986815033) (lf 7986815033))) (node (node (lf 95118293049477) (lf 1008885487810969616) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543145) (lf 12885491776) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 7305739397988488773654) (lf 1826971) (lf 1826971)) (lf 3506477)) (node (node (lf 47832447049751) (lf 864776895597117468) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630403) (lf 1107970730014720014) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 7969885243834116915238) (lf 1990819) (lf 1990819)) (lf 3473751)) (node (node (lf 1368227) (lf 8855392005370522796062) (lf 1368227) (lf 1368227)) (node (lf 61028331806735) (lf 81373255860236) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 9076689898154307928120) (lf 1957999) (lf 1957999)) (lf 963877533110681628))) (node (node (node (lf 13221601413) (lf 954875276826345539) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 11677581358) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511405016791359471638) (lf 8560027921910960783380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140753864720572)) (node (node (lf 87420906365067) (lf 105562780467216) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564827) (lf 112155421147208) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1153049058022850582) (lf 14832804045) (lf 14832804045)) (lf 3506487)) (node (node (lf 7896026205551422750854) (lf 7896161312436369653788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217785703672605851654) (lf 11141341222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 134152767569976) (lf 7047274567) (lf 7047274567)) (lf 3162467)) (node (node (lf 56628540203047) (lf 12080021544) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 17181016076) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 8560181070686570725444) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 89620801503262))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 12080185396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 7305793440084505690132) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 5435957261) (lf 117657408552976) (lf 5435957261) (lf 5435957261)) (node (lf 12685058205) (lf 1080976068271784012) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340830) (lf 7231952429390097743908) (lf 123160269340830) (lf 123160269340830)) (lf 3227973)) (node (node (lf 1302683) (lf 7822194193255813709854) (lf 1302683) (lf 1302683)) (node (lf 57730333810761) (lf 15973179502) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161895) (lf 135253218738246) (lf 7584161895) (lf 7584161895)) (lf 3424633)) (node (node (lf 3154485291) (lf 131948912115752) (lf 3154485291) (lf 3154485291)) (node (lf 132505178579089) (lf 1153049057351761932) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 1153049061109858372) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 878297596391964716))) (node (node (node (lf 24740957921293) (lf 7822122127965194256400) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 100060793208886) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 90170020102166) (lf 1007709) (lf 1007709)) (lf 3490077)) (node (node (lf 10182981059645083369476) (lf 954848888546983964) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292319) (lf 8855446079352376918102) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 8560262117887677497380) (lf 843877) (lf 843877)) (lf 3539277)) (node (node (lf 999903581552459926) (lf 864777995108745246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 100344827939107644646129676) (lf 1071965573368102982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 135255500439656) (lf 1941613) (lf 1941613)) (lf 9663963152)) (node (node (lf 130303739076749) (lf 8264952087519248678956) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 101164599672846) (lf 16309182611) (lf 16309182611)) (node (lf 16443416757) (lf 9076843028238220197958) (lf 16443416757) (lf 16443416757)) (lf 100066497462326)))) (node (node (node (node (lf 7158066364012550996100) (lf 112163272884296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406036) (lf 8781587005880947834894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852466233) (lf 1153049062452035672) (lf 7852466233) (lf 7852466233))) (node (node (lf 7526974222789667537028) (lf 94567664025616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105565532897460) (lf 112163071557696) (lf 105565532897460) (lf 105565532897460)) (node (lf 999920077649821850) (lf 8560172038198548529174) (lf 999920077649821850) (lf 999920077649821850)) (lf 3457327)) (node (node (lf 14429642899) (lf 105563585773596) (lf 14429642899) (lf 14429642899)) (node (lf 46734412161093) (lf 10403102742) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9076770953051996094502) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 29140078370853) (lf 123155906297886) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929465358) (lf 7305649320498383061004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 8560262128882793775160) (lf 61030076637231) (lf 61030076637231)) (lf 10940022812))) (node (node (node (lf 1105927) (lf 1080976073842098252) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 7969741118750436147220) (lf 119311441649815) (lf 119311441649815)) (lf 17248952513)) (node (node (lf 96217938927759) (lf 963849490866438160) (lf 96217938927759) (lf 96217938927759)) (node (lf 855787295240175770) (lf 123151745400904) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832738461) (lf 8560036937906308562980) (lf 14832738461) (lf 14832738461)) (lf 3440955)) (node (node (lf 1515671) (lf 123155772080156) (lf 1515671) (lf 1515671)) (node (lf 126457193447558) (lf 936839992360697894) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 118760409858116) (lf 16040927463) (lf 16040927463)) (lf 3211625)) (node (node (lf 127005875364007) (lf 12214255656) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388905489) (lf 7305793435686459179020) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 1153030369411907652) (lf 132507192107241) (lf 132507192107241)) (lf 963877533244899358))) (node (node (node (lf 1187975) (lf 15033172003) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 12080234548) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 9076680871163843870740) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 14026940557) (lf 711654507863588892) (lf 14026940557) (lf 14026940557)) (node (lf 1548445) (lf 123158993305676) (lf 1548445) (lf 1548445)) (node (lf 123710025179345) (lf 8707691955289546227748) (lf 123710025179345) (lf 123710025179345)) (lf 3227975)) (node (node (lf 1946329101) (lf 783713201815928862) (lf 1946329101) (lf 1946329101)) (node (lf 15772262603) (lf 16509788278) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 129756331606096) (lf 62129453998121) (lf 62129453998121)) (lf 3539321)) (node (node (lf 15772000427) (lf 123151745400872) (lf 15772000427) (lf 15772000427)) (node (lf 131955422757008) (lf 1153003977508569102) (lf 131955422757008) (lf 131955422757008)) (node (lf 16443662547) (lf 8707800060372300988486) (lf 16443662547) (lf 16443662547)) (lf 918828892922937388))) (node (node (node (lf 81000833945388945089052676) (lf 6715326490739862650896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 7969732112650693017622) (lf 680011) (lf 680011)) (lf 3277089)) (node (node (lf 99516339626131) (lf 10469310492) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441187619047702584) (lf 10403020812) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 108862791794726) (lf 1925349) (lf 1925349)) (lf 3490127)) (node (node (lf 6509813789) (lf 105563719991326) (lf 6509813789) (lf 6509813789)) (node (lf 130306155323589) (lf 1044949473161969744) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 134156391448686) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 734173611149213724)) (node (node (lf 1062952877763674252) (lf 7896071249239915102252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 129751902421006) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 1153056757825585222) (lf 7986667575) (lf 7986667575)) (lf 12215148598))))) (node (node (node (node (node (lf 1204357) (lf 918841539252813888) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 8265060173910305767468) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974708232082422267924) (lf 8560117990604973473806) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928128694) (lf 8781695128555888640080) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 112710479093899) (lf 8264852992934283558928) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655861) (lf 117659958689846) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 101165136543766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247)) (node (node (lf 12147925125) (lf 95667980976156) (lf 12147925125) (lf 12147925125)) (node (lf 140750441922744) (lf 882783600545136654) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990887) (lf 17181229094) (lf 1990887) (lf 1990887)) (lf 3424597)) (node (node (lf 6509797393) (lf 918821190637289502) (lf 6509797393) (lf 6509797393)) (node (lf 8117504253868195217548) (lf 1108016358472204398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 7969876246530466807864) (lf 16175177933) (lf 16175177933)) (lf 810737553593761820))) (node (node (node (lf 4630814725) (lf 116561319460936) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 954858784151896110) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 1153056754067488782) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 9076897090125446414440) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1171471) (lf 98965710602256) (lf 1171471) (lf 1171471)) (node (lf 94905178124558540946620442) (lf 8855392024062220468288) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 7969930271034297679894) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 14429642887) (lf 7896125283639350624284) (lf 14429642887) (lf 14429642887)) (node (lf 1026937276964839618) (lf 1071941933532561430) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638241445) (lf 107764488110136) (lf 15638241445) (lf 15638241445)) (lf 3375457)) (node (node (lf 1026919682631049378) (lf 1080958476085461032) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53331750412365) (lf 107761535320076) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235950) (lf 9076843020541638803512) (lf 131957436235950) (lf 131957436235950)) (lf 774708756708950046))) (node (node (node (lf 4765048839) (lf 131948912164931) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 864790089333997620) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 134150351650836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195139)) (node (node (lf 783713206245908618) (lf 8265060158517142978576) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4094074909) (lf 1080981565829988424) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 114360215797796) (lf 6510338079) (lf 6510338079)) (lf 3440961)) (node (node (lf 14564139157) (lf 86866250760222) (lf 14564139157) (lf 14564139157)) (node (lf 57729259987013) (lf 12349300792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 17181474884) (lf 16040911047) (lf 16040911047)) (lf 3441009)) (node (node (lf 8486322024707295297670) (lf 1008911876090232872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750363153) (lf 8560181039900245147660) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 9076734940747651481668) (lf 141303419363537) (lf 141303419363537)) (lf 10603749406))) (node (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 9076689878363098628116) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 14161191059) (lf 8264852999531353325596) (lf 14161191059) (lf 14161191059)) (node (lf 4228309039) (lf 14362001486) (lf 4228309039) (lf 4228309039)) (node (lf 141302345474257) (lf 9076680879959936892964) (lf 141302345474257) (lf 141302345474257)) (lf 3424585)) (node (node (lf 990895282651873420) (lf 8264952079822667284510) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535388872717) (lf 891820486613844036) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 127557845188696) (lf 131957033582820) (lf 131957033582820)) (lf 878287698908119056)) (node (node (lf 59926403915789) (lf 14227767336) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 7305649321597894688782) (lf 5839167571) (lf 5839167571)) (node (lf 7852679221) (lf 8707836089169320017990) (lf 7852679221) (lf 7852679221)) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 1008911880586788928) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 116559775957036) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 8560172033800502018062) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913369) (lf 9076870055333542608976) (lf 7986913369) (lf 7986913369))) (node (node (lf 95118293082253) (lf 864770297587630096) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953542185) (lf 105558351347776) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 129752439291926) (lf 1810587) (lf 1810587)) (lf 3391789)) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 614467) (lf 1044920335231418382) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 7305793449980110340134) (lf 1925315) (lf 1925315)) (lf 3359063)) (node (node (lf 303139) (lf 1008893184392675358) (lf 303139) (lf 303139)) (node (lf 8707854109071898083468) (lf 7231763265011608305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 7969885253729721565240) (lf 15906676909) (lf 15906676909)) (lf 89620667285532))) (node (node (node (lf 1613957) (lf 1597512) (lf 1613957) (lf 1613957)) (node (lf 1482805) (lf 112161863598126) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 7231862348601457147924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248919773) (lf 1153056760912593012) (lf 17248919773) (lf 17248919773))) (node (node (lf 43433863667727) (lf 7527136352371890192400) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548443) (lf 117660629778496) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 9076770944255903072278) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 100615985488007) (lf 954848888547295260) (lf 100615985488007) (lf 100615985488007)) (node (lf 8412670172895966150788) (lf 828752499644497956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 127555697705016) (lf 16443547845) (lf 16443547845)) (lf 3490145)) (node (node (lf 1368103) (lf 11677319208) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 130851279847436) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946257) (lf 1153056756886061112) (lf 62129856946257) (lf 62129856946257)) (lf 86866250981406))) (node (node (node (lf 1630343) (lf 1597518) (lf 1630343) (lf 1630343)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 7674674278363839266836) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 1140973581) (lf 1080943082922950672) (lf 1140973581) (lf 1140973581)) (node (lf 12953559197) (lf 16107044936) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 134151425392676) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 253979) (lf 1080950779504033822) (lf 253979) (lf 253979)) (node (lf 48933703852101) (lf 14496784472) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 129755660517446) (lf 15503777959) (lf 15503777959)) (lf 3539313)) (node (node (lf 57728185999397) (lf 5235081256) (lf 57728185999397) (lf 57728185999397)) (node (lf 101553901350691461298454544) (lf 8560262104693537964044) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419314385) (lf 8707908145663846449220) (lf 141303419314385) (lf 141303419314385)) (lf 131954482479144))) (node (node (node (lf 13624270987) (lf 702640711539064848) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 8265006136212335362102) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 9076770943156391444500) (lf 123159866687700) (lf 123159866687700)) (lf 3277079)) (node (node (lf 29139004465171) (lf 819740897712603164) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575599) (lf 117661971955796) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 8781541981979301953572) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440973)) (node (node (lf 86441664369572064459407374) (lf 7896026205547059920926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344237589254090412032012) (lf 936857584546742342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 17181638744) (lf 16040960235) (lf 16040960235)) (lf 918813493921603600)) (node (node (lf 11068532865973856010252) (lf 15033172008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14295916691) (lf 9002749776382260445198) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 8707908146763358076998) (lf 16443662517) (lf 16443662517)) (lf 12080930868)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 98967723868206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 8707754993589701623822) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986683961) (lf 8781695132953935151192) (lf 7986683961) (lf 7986683961))) (node (node (lf 112710479093893) (lf 1080943082922639376) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639157) (lf 918839882334961728) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 8560117995003019984918) (lf 1728715) (lf 1728715)) (lf 3522861)) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1663171) (lf 140747018821646) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8560181054193896308774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539287)) (node (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 6051207673089068548108) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856929839) (lf 7969930289725995352120) (lf 62129856929839) (lf 62129856929839)) (lf 1008895937198424092))) (node (node (node (lf 11074183301) (lf 954875284275494988) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 91269397528596) (lf 119311441748167) (lf 119311441748167)) (lf 140753327849660)) (node (node (lf 96216999387275) (lf 918813493921644560) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466539) (lf 1080976068271767624) (lf 1466539) (lf 1466539)) (node (lf 1810645) (lf 91270471270436) (lf 1810645) (lf 1810645)) (lf 3522871)) (node (node (lf 1237141) (lf 116558702215196) (lf 1237141) (lf 1237141)) (node (lf 98531217821732469624815622) (lf 11141079078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 135252279214136) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 88859811084653856798556166) (lf 100060390408232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 7305739392490930634764) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662171728) (lf 8707755023276515573828) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 86866653634590))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 8265060178308352278580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 7674728321559367811092) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 9731956877) (lf 123154966773776) (lf 9731956877) (lf 9731956877)) (node (lf 1548469) (lf 13690847308) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 7305739405685070168100) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1269907) (lf 7895981169550786134046) (lf 1269907) (lf 1269907)) (node (lf 99135754527527676485877828) (lf 15972917358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258153) (lf 17181491270) (lf 7047258153) (lf 7047258153)) (lf 3449251)) (node (node (lf 7181033515) (lf 589864) (lf 7181033515) (lf 7181033515)) (node (lf 132506252353681) (lf 1153056753933271052) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837136) (lf 1153055658179723332) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 864785697394393132))) (node (node (node (lf 42333143965709) (lf 8264843985735028801552) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010591510958326464662) (lf 1008906378532159542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 6789140491931134230550) (lf 761883) (lf 761883)) (lf 3522845)) (node (node (lf 10537312403) (lf 963856087935942684) (lf 10537312403) (lf 10537312403)) (node (lf 12819226783) (lf 123159664394326) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 9076770951952484466724) (lf 827427) (lf 827427)) (lf 3359055)) (node (node (lf 999903581552459918) (lf 7822284265248361283614) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100344827939109294114897932) (lf 1071965571220619334) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 17181769832) (lf 59930564993069) (lf 59930564993069)) (lf 10939924496)) (node (node (lf 846771849111306380) (lf 98967589650476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 107761669537806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 1153049061244076102) (lf 134705544077493) (lf 134705544077493)) (lf 954863187500105782)))) (node (node (node (node (lf 1409392645) (lf 5235081251) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8560262105793049591822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7047159865) (lf 9076897081329353392216) (lf 7047159865) (lf 7047159865))) (node (node (lf 7527046280383705464964) (lf 95667175669776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 516147) (lf 1080969471202017344) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 7674737329858134196246) (lf 1810525) (lf 1810525)) (lf 3506479)) (node (node (lf 10671546503) (lf 1008892084880998428) (lf 10671546503) (lf 10671546503)) (node (lf 55531042086981) (lf 882787998591647766) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 9076843010646034153510) (lf 6778560549) (lf 6778560549)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 131951999451166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 7969732107153134878732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61029808201775) (lf 9002983986652628320312) (lf 61029808201775) (lf 61029808201775)) (lf 10469531676))) (node (node (node (lf 1543626759) (lf 13690830915) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 7527091336166825705524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 8560036929110215540756) (lf 135804116164759) (lf 135804116164759)) (lf 17248821441)) (node (node (lf 96217938911371) (lf 1008885487811231760) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575925) (lf 131948912164936) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 8781397866791225835556) (lf 1810589) (lf 1810589)) (lf 3473723)) (node (node (lf 1777815) (lf 131951865233436) (lf 1777815) (lf 1777815)) (node (lf 1035945575395639430) (lf 972868789379727398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 127556503011396) (lf 16577798375) (lf 16577798375)) (lf 3342701)) (node (node (lf 819750800901554310) (lf 918839882200645672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 7969876222341210996748) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 7969930296323065118788) (lf 141303419363565) (lf 141303419363565)) (lf 1008895937332641822))) (node (node (node (lf 1187973) (lf 15033720928) (lf 1187973) (lf 1187973)) (node (lf 65424767508519) (lf 116560312827956) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 7674737328758622568468) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 114358941237388) (lf 7526983236581629083676) (lf 114358941237388) (lf 114358941237388)) (node (lf 1564735) (lf 131955086458956) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 8781478931584518651940) (lf 141302345490649) (lf 141302345490649)) (lf 3260743)) (node (node (lf 85837127663780156267462668) (lf 7895990176750040891422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13758980235) (lf 2097179) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 130855843250256) (lf 7047028777) (lf 7047028777)) (lf 3187075)) (node (node (lf 11745452171) (lf 131948912164904) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898653840) (lf 6125057700878335901710) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16443662515) (lf 8781587036667273412678) (lf 16443662515) (lf 16443662515)) (lf 918841537910636588))) (node (node (node (lf 86321394720907) (lf 7084261372214724771856) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 8560027923010472411158) (lf 1007699) (lf 1007699)) (lf 3195173)) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197744825) (lf 698140415144149006) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885)) (lf 3539279)) (node (node (lf 4362330129) (lf 86866653675550) (lf 4362330129) (lf 4362330129)) (node (lf 114912724033677) (lf 1071971070926241872) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177963) (lf 135255903092846) (lf 16175177963) (lf 16175177963)) (lf 878288799225069596)) (node (node (lf 1062952877763625100) (lf 8265006130714777223212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 130851414065166) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 8560262142076933308496) (lf 135805995245751) (lf 135805995245751)) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p23952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110a742c5450c0501be03780c484eb065413a8e84838f06540e381709dc70654771443b8a9610ea768c7290e0b1d8c3824e918616146c76842738a9a09cc7484eff80b639ea073c0e709390c8e1858322837306440dc468583221c3c10186849dfb01541a04ee38a9a3b8a77dc4b508393be62a0833d862a013c19e46638ebe198a76dc52508263b6a35cc7650d720a9a387c539072e0cd2211c1950e1d107e20f848b08450cb6189832c9def12e40b14ef58a463982779c56909fe180a778c2ed04ee0aac1804eef8a863b9a774c3131dd13bb6284850b00393ba601a8ee89dd7177c15e4ee987060caa39bc7610e6e13e20e2c19503893b9e29285689dcb15bc2c94ee384e60712744c5bd1d113b6e1898eda9dc3150c2b14edf83c20af276ec5db0c053b6e01c832c8dc30c4c292832c8d0b1b8434281b68e4b1b4c36d46858e4a1a12755c4930709112e18a8eaa88931124248844a9db3016c7434ed788d23b561f584469da7176c29785169da30ff419145a58a5e1044756433f8626169213ec54b009e0cfa13dc27b056209f2767c02901ae182a766c5230ad1199e3a8866686730c5419c466f8e8219ba12cc0550679095612c82ab04a93b2e25684cf09d51c3e02d870e9d93048c2698446887710ec19c4ec7832600cc0d24ec58c7613ba349c74b0d251a5e36786969d8707541054ec18a6606b275fc0670135071e17a82f7038d3af61798276983b0edc056859b18392b4e1db83cb07862b4a75dc0670189182e033809e8c0f181c283860a9d7335746af85ad1ab513ce1778e7c89e313cc24484f08d671d5c359416782a6059a75bc4d109d53ad60ac815301393a7603380c29ac335846ad4e9b9d363a7270fc19703b600726d5c2ef06010cd618683349b4336ac30d86191b4136ae6d5861f1c3d3ace308860f1b393ac60ca85490a2d102e2058eac9d5f07641094d63872622e2383c7570e0d35866b0860d1ac53ab61898eab805e0cb2754c2e305f91d562af89c88c9f193c3aa4ea78bfa378a190c30b06411b663af86d8833f063c0cf48978abe225a752c30b0a360d4419045dd8bba1272751c5f50c691b360ba82f7019102961ad84a306dd02860508005014911ce17a86cc86ef1cbc39886ca82eb05540ba437186e211cc1bb47138e2619e2750c4bb0c6d3a7e31a86370bb614a428b4309832600b4298824903550c1e18482a9060d192601c83288c8f0004324864686f301ac1bc809e9d3b359c69786171ae93a6e74d8d2d0c2a35b274dc61f0c2634da74cc525064d10f618a843c882b103c20a849c9b3708ac15e4d1f896a0e2a68ec3150a820cfa68dcd1d1a36185c68f4d1d8c3e185468e4d979d32365c6cc86131b353a6674c8dff0c2e382a74cc61f0c2a380a74bc313032600ec00e4e9587d61272335c7610cd52c46588849c9d2714cc01d832a8cff1d8433f4e918bb61822747c5411d1510f621e833e9d1b0074038c15900e11c6e3a0871a86770c5419d4e8b862a0cf2743c3151d0d19ee1cd86510cf53a262b785a09d0f153c19e4e858a9a0712741c195038d19d625986749d030b640b246f78dee1d9439340ff821e03fc00e4e7f81f6042400e4e7d83b208620b2c4b902c90d0618a83409cf70c542a783409ce7054c7394e79832a153c0e3465f8ea2197a73bc2d106091b5e0a986d68d5b1d9437b46558caa1ab2369c7610da51c3e2a781c48df71d9438746518ca21bea73ac7290d1f1d8c34747138c9e1c4a733c1531ccd39ce25e86d7859e059a340c6d70e4a1a02738c4bb071939be1668e528e331b4c3b08718813312f404c4e6d8d4e1d5c3394e67897e399a735c6d30ec21cf2734c15502b2030a0bbc3d102ee03245678a2b1582166c2b589d70ab635ca733c2dd02cd39962ad819d1995398e0ec82149cc314fc2b1456d89f618122b5c56b09f615b20bbc63f02ed397e283850d0b41397627d84fd0b41396e2a286048e9319443a44e578ab6275a523c8c302f2261239dc2cd0601195e14d873a82ef195c1e984e1095e05dc54a8185118505de54a817702a6055452341779242390c16e81671c66395c72a8379010e1274073801d02ee3966461817f1309395e04b81669cab065c0cc82bc9ca707640fe4e5185222952727c35f0939393616d85910c71392e2ad85b89c93012403080050185391e17089f28ce31d8c3384177818205da722c6c50d4b1d8c3524e43862e0c6424e4e4188aa0f9c2024a4790de05fc46e49fb85aa040c7194983918205fc4c149f3844209a2366c155024205d22d3c5230ac51696297832c8193169428285a6818f031c00680c88caf0f4c31f88c30cae05fc54a46578cae0bd44c2465787a2195c56746a18caa1b3232bc65714f11a6632a86a08caf0f4c31f88c313e62a540c2865705ee261232bc4af05be2a5414582fd0d86195c34c82df158228ac0568e4093e712bc4f9892105862a524f9c2a91c6627cc16082c50206291a4f9c09913f60afc4f9469d8e961a72720c59b041607544908099140527ce04c8e33020627ca71fc7650d31038e071801c9c7b05540bb4e3b87d6107271cc47307391cee16583008e6b13e439d875f0e6938de15081ec8133054c04c867585b2059a329c6530ce938d628684fd05ba12fc71981650c72040c2fc416582a604140b24e3382a60592718c59b0b71) (q (ReplayFast.packedGroup 6 0x10a455d43cf885210ac67943cd972e31f463f8c7b18f213641c9836700463a941e687010da907fe6718cf5173e358c01181ff1d490da6390804f1a3a0f3c671835119e90006017800106d22e2c46e8145029216945ec8be317de09540ae823512123b2c0b184bd0651237613a83690002331c5f488dd17d629465f4827517b631cc5f38429198e035406f88bc91bb2f6c017827d17ce01142148535066e1b7c38d84d90ec7119430c83f90ec509f613e861317e10da6000802f198e23746398a53028a05242d280d514a20da2529c8dd18e600046638e8d09e21d5c66d8f1294a30e4c78848dd800200bc1898275198e13d446e81450292169406a825506d20e4c45c882114a601745288c29910e05b44bf488782e612444434a51985231dc11a8c808e4739ac5cb436984aa2e7466b8c3119e20da4391823502c612f452848dd89ea000413a8cc719de050c746874b1e0a3c4c1c98c7b1da605b446e4f13998e0354788c0df11713c1626881729da72e74759c15d18613a3666380d5000222fe06f88be9cd705746144d63973e31f40318f0499df331c06a84f50002037c66388b9072633b66758ce90c3e335a45fc8bf1ac6337626c8ce89977336467a81cd1975336e1ca839319dd21b620b833e89eb013c19d4001805e331c0008525065a13d45c58c7317ce0d245f48145029216945ec8ecb04aa03545f18bef02ba08d406f886c98e7013c68e44f5805e0004292832d065612d413a8cc718e60174027804d19b605140a485a508da03542b58ee70a7a14fc27a875102e6124c2c3838a99b731cc0278eb2914714f4773488782e205cc15882b3092603ac746475191060eb444344f584f609543878751114613d41c988aa91472e746188cef19e203441ca88a2997b31f41a48c7a800309d46638c73009e01340008f0e98e700bc06f80608cdf2fac76981490b4a2f8c30d8bee83232cc424e40018d0a0524788814518e60c341a5804118fe2e8465e8c3504ba03840b68063003e064408b866f0001228e11a88a298e71a146758f110b4a186c678475182da31ca387c16d18ed13d612e825f19050cd619084f5066909d666d804b0e1e347413a802b00521d446634cdb80961c3c68e8275005e331c09f872093ab2f9c1a18be4939b274c4e683bf13a91c3e6168cc704ea00bc014870f00561d4609f805f0ea11c3e025870e985b012c19d451b9cd6146a387c33b0dbb33b4675835119c10f3e1aa834f19c909d60258cc704ea0cec1e78061027e033409e8cd917c6335c26c834907262af4278875719be1c3c2b586dd0b563c4a1e7c04b067609d46638061027e033409e81370d0a33645f18cdb19ae30b426c80410a6a0e4c19a86db0dba1b4c38086cf079e0f3466a85b306c61ce466e4f138e020f3a28dc51b0ac13c4666d834b19ad3c3e5f5834b17cd3c36662834b19953bde5f5835117c93b4e5f4835517d53a961b38ea499db0d2c1a18ce486d30d8c1b3836919c233b439cc52b065509d6140804b198e0cec09f8eb304ea1ce42788f0b1dee1d5c7694f0b97da15aa39cc33b0e7233141c98be08eaf170c2b54739957a13646644275998e1d5c55d89cf0e5e09d4662873919911c8e140825518622e743918cf09def273c14a8a8e9da71d045f3839519dd3ace6638e91998a0d24664476180fe00723abc7610ead391e72f8e8497db1904183476589a238f23b1c32d0a5e2fba3b0c3930ebf2fa430f8bea8eaf33a430f8cea8ea3035445c875707262fa45ec875117151d5e6748b9d18621d4626c815d117e21bc3a5c4b302c5035606980d517151d061c9839117d91a163428ce9069633d239cc42719a11cc6248841c8e5f332c0e68cb68e47057411a89088e431c84674834319c51c861a7834919c11a161aa834919d5071e0aa81c68a7314e4342471f86263b4a0d0c60d1d6502961d380a4831f063c0d0415f829a057a38ec2831c8d05be0a7816e866f0c3419b41b7832206da367c3531d211ade36786b68cef1b3c33b470b8e621cba37ec7310e151bce39886fc8dd71cc437946c18e621baa326c6c10c991bc63a586f08dd31d2c374468b8e961a2a373c7570dcd1a9e3ab86a68d131d5c34446bb8ec61aea325c7630c951bb63b186ec8d7b1d9435e40658eca0192357c7650d5d19f63a0867c8e031d44380465d8ec21972322c75f0c8913e639c84f8890f1c8424346bf8e46121a35ec71d090d1aee38f8486854f1af415346598d7e0a9a325c6bb054d019632c80648003192c00046458c8a0002326c64d00013b2e0a98ef69d83151c19c470f80821c3a74cc4671d9509f618a827c84b30c5412c4e7983263b02324c3130c911cee177873a887b0c4c74c405980b210f233ac1530ce903ae0ab80ea83c7065c0f141c3832a070a0e0c19503810d8618b836082c3054c0b0416382a6058a0b4c15302d106b60c981ac8357064c0d541a78326069a0d4c193035106fe0ca81be86530c4c194432f86260cba116c19904590fde18c83f6834b064c0d2417382aa05ca0b8c15502e10cae189832a864f0c4c193427580ae09d202dc05b1cf13a4e1898e929c9b12ec726444387d6110a368c119003907fe33186d083f707ec15681fe9d2300947484f09809e3c1e2a38e8a88770c5421d4ee98a563ba2782c16d01613c0e0268ee28d0f1b043434f018916) (ReplayFast.packedGroup 6 0x15c428285f90c0a25b45758acf15f20ce42fe840c94a30ccc6fc4a4185de0c12206c33316f2103426e8a1988b637b24eec2ef04311036276840d09392766259804492db133c4b649d5858a129c03d89ad81e6057a4c0c0bd0ec925fe23684ad09d925b623384ec92cb150c0e046ff8d321bfa4a4c63f119924262a5833c91bb14c40d348cd85320c1a45fcc1f02da32b2451c361093921be047816690db2b3c2af89f0904b057462c4821806e069240fc527034d1d8e25986d68ebf02bc4d647518966059a3a0c2ed05320c0a398c02d0351038e02880e28e5f0394116472584161a7432c46bf8ca21afa391c50d0bf11c8616783008e371ae434681ec8a6700cc0d444398a6610e2380c0030355177e2ef822c8dbf1c4421746d9806a0ca236ac2ed0cad1b4e0f182bc8d0b143427e85f8887300ec1964437887210dc24e4681807221b233ec3730de21afa337c5410ad119b6292846d1d5919ae01680608cd317142b144878e0e121a332c5310355198e24484468cc313ec745465f85a6394a32ec0930711196e08e80ea8c8f1244275451f80960182191c04900c1067e28f819f0d020c8a322c533035515ce16683010a7b0acc0fe45358a6606a228dc02d0349105e0278060881700bc030438f82060b5425e8e3287130e24246838e8047146c01143fb85320c021e7c1f30ae609d21b4c54d038507860f08516866b05b4216898c8643330430a8cd084fb105c197427580d2078a139c2f1060907fe248841a831b14f47444117897a011207ac5210ac9038615681668047008c75240b1805e149419540258a7e15a2000cbe10002052427a802504ea3314663839318ea33040b689cf12fe05c417a82f114ea0a245474045859e38ca020c2f102e1000627a80e117ce09d45ed8be9085200040128cc709b22b142788abb0eae1d02000c4f5004a00040148275198e01040588bdb17d62fa45f385350852011419b86df0e3613643b1846517ca0fec309861f17de2fc41398be28163010427a802504ea331c0588f0301ea0e4c55d81170e0210b467b411798fa109c64140f598f633a466e83cf02da2b1478289808163331c63a80b119d9010627a8025000200a413a8cc70082050c0708bdb17b22fac5ef8be917ce14dc023842909b20cdc36d86df0da61c6c367876317c9038627a802504ea331c6628c7501631c04664404180821d7c5f1404189ea009413a8cc7008233141c989ce8083331465d872f0e0231da01fc22701d500960008275198e01041b48145029213d436e89d504fa00fc0b6840b031a01342a180b1038a3b3412d825503fe0e4c6708c3119e20384012823507fe045c07a866b0cd907fe4a4829312c906361b48149028a13d4205827d13aa05b436e802903fe017419a818d0dba0c8427bc53f1de50c86205827d13aa05b413d832102e63c142488489084211ba19acecd0a12142c29e853f19b609ec19081731e0a124419a440b99ae0d0c66a4335864205c415882a905e203ac127801d01060cd41dc8a5b15020a144ee433593b20a5454b432192da0a344a441ff93aa034c468818d87263312020c275198e01045ed81ff1e1e2f9c1a48be9028a05242d28eef17b22f8c5f7825517be08d412e88a30e8206320ffc04f1a3a19ba0e3ca31022a286206ac53f1db9010666384f50082051474840b1809a150c0e3404189ea00040148275198e01040a485a501621494196840b08da03520c6ca4104f614fc77340d58a4a0354014832b065a12d4774831302da063402e8083012215a4285853d003a336c07582ab05620c040b8897511c206244c7418d82da034c3a88171055218e206acc77190218442b4853f190502c627a8f0d198d01f611480ea808313d40008313005209d46638685197a034c0b68525065a0cac02088a319b5010625a8685029601f4020805d110605c478282a905e223340b288b1031221ca020c685005201840418041003901f628587b51d9a1cc40b9404187de03ac15582b10452089c14e856b0c7a0c1200fc72f1981000613a8cc7000207fc0a280d5031a007c5c58be517b20d9c0ae80df116e21bc25e8162803f09d400081ff028a331c06a818d09ea010400f8b9d072602c200fccc704ea00040ff8145031a035427a801f0616010401f806300460d9c058839318623b4c070807d0cb6197c32286d509ee0c82058c8211172209402f805d1851007e06a8041007e2e6c6178ce100c6038400f816d061a0e4c0588665103e191a020cb9718f631e4391806300460d9c1c9804100fa196c32f86d90daa0cd20c6c0d5031a3bdc63989d4831b13d413e803f0cc20d0c1c98b9b185e018c00f815d02da02c433286690cba19f403e83b90319198601f8ce1173a3b4c011836700c605b403e865b0cc2198c33e80b1075a063213ecc7b068631e20ffc00104ea331c1b481ff17162f945ed8be904fa2f9c02284290e422fac663836914a11c8601185351d4a1c9419b427d809e347413e8bea83ff07fc6398cc700020da413a872119d231f41c9816d157625fc216817119ee0bd43034721998e03540ff8c7300020da413a87210e0233740b688dd19b622fc3ab84f091bb2af4782897e8e43331c5cb8c7b18f213641c98367157a2ad42578387079b124c27541ff89ea331c000836904ea03541e6803f198a0e4c0ff87018726))) (q (ReplayFast.packedGroup 6 0x2d24189801d0a060caa7a3c2af057607f43efc15702b206a40c9850100391f760ab81590fba1f7c00e47e182fa1f823eac0db1cd11f4e0ab81590faa1f4c00e4ea3896e0b5c7514f458492069a765ce6700623cc2098c12d02620072126c24d1d951cd60ef82188be7128c76945ef8b0a15fc28b457b8bde17cc28b45778af615dc39a413385ea134c09981749e87141c27d85f89e830bd409081709e7f134c09181728ca30e6c32887149e7b134c09181749e770bd409781709e73161c1c64f35892e124c2234be388d22f8a772c5c11dc91cd639a85609ac715c41b046a985ba18d20f5c1eb130a1aa46b18a949e1b12fc7864f31897e3cc277bc2911ded3cae1608f0e9d9714c40d64a8f897e27ea10dc3a7151d085e10d82b3042d04160828eca91230b5479546a983d6261435488909cb3161c1c2489183d6224454a4e5187ce1af2448c891130a24842598e59148e05fc79b814f1ca2280c52a8ac90582132c16e8f311e6a05940768ab91586129c2f583e708aa1014381870d0caa08f415286bd06b62b02728cf371ca1396656083a3130a0b9479b88911cb20f5c1e98a0314aa2b3c55c82c1052215e417e835b0d8a1bb416e8e6702ca01cc56184a706e52f8e082841a8e1f1c3c5f14c77852231da79bc4b313f53cd646189211e6702447334f3185ba38ca793c2dd1cce0e047504f1f8122058a523c4cf08d613aa354c17b152907ae1688891130a07ac3548a47159e19041eb8bed029213c2523cf1f148d3c862588f20948f291c4904f1f93ae22444c281eb0d5212cc7198f2705322b3c3208a41028e13c41eb81010ec60f4404f800d037e13b4267813914f22b2408a8f1e9e4f2fb45674c818a9a0702354ca03159e3c9c31e830705360b441fd84bf1cce38cc797807301da15d452a8a7903de275a0f5c98503d61aa464048b9876622e2354c89103d6280c5238921059e059425987631c66040c52a8ac300e603b41fd8a7904420b142d582870bd608f435486930c7e3cbc798857505de3c3c5154f318c7e3cbc1818f23028e0e042784f2f85a218da0f5c985112207aa78bc2cb05360c0a4e8c053037d07ae16881eb1482274478b4f2d83aa15e403d81ec9e2f16ac2b580c913ae156c71249d193a228aa513c1d5015e082a0f5c63f03d527462cd8ac0939b2eb40ae8c4483d70b4450181eb0af227320f5c1eb139b3c9c7398ab8936f3a9431341eb9e4e07ac25f8e33020629520f5ce6702ca01cc04481eb01da12fc71941eb858a07ac5138f0f0d221a54353870b15860d8c25385eb136e08fe162819d052608fa4dbc5ab136d07ae11783630b5636ac1fd82810ad6069473289d313a2128c2f589b703d61ca24dbc9d3139a131c78b41eb858a1a3c352823d03d608844db4a279452289c26383bf0946117c2f584db0e521bb4382837308fa3c42795c10302c13ca629681a89e4f24840be8acc8dff082c37f839c9e4b0bbc32b4f238c7e18d431b87238a521c8c2c94f218c7e18da359c579157117862f0872e84d302bc134469d80ae06fa0f7c2c504420a140ce82391de607ba153c52d034d0996174814f054e1964359869d04c93c7e64281b114553c761b9847b09b507ae0ce81eb05470a8c11d4f1b859e0c0a78cc4a11e2f117c26d4f15834e14c429686389e2718146ba4e73812239ca240c23d0d461aac35c86fd09021012788c45f08093c3e0ea81ec9e1b0b7431b4f0385ba059277bc5eb1d9b0b0476686c505fa0a8414f81ed047a3bce35386909d9b1a3c3528ecc9ddf03b42014ed386b60dca766c1ed054608f2752c6550eb93a460dd8ebc851f0a3c7544891912226121fdc2ed07f53a363118e8989b62fc6385875a91232fc44488a9497b30b6c5ec4e6b87a612bc2754ced811633b26fcc28f05f933b6040801c93070f4c0498591079922f6249838a914314ac196489199da05fc6b18cbb11420b642598e331d0222ec2f5809905ca051415f8891051e2f6445e89829bdb19543864d6383062b32450c2d9197612cc7198103114134761ad836c8cf3156c3124675896619d47198031010a03dc00e426985d2132c08a85fd02de09a4359867897b312c45ec4cf38a5e0caa45ec5ab0ab60bf4363864f0c4e115445e84cf07ba13aa65dc2d9197533c61f780ea99df19dc3864ced82f62482671c6a10eb92f6631d8bd899bb18ec66dc3d709e132ee259886e84cb09940b6820497e332ec5f84cbd83ee14b40d54cbb99762b340be8c79124132ee16684b10c7e18dc2c48acf0ad6275c2ad8d7697e30b3464084b10c7e18dc3a0858917e211ac5238a791592181c49081150bfa38cc09d8c929907156c2dd4c81959a06044614c7f859a290263ec3eb088931e60478e6698ef17ac3114c598362099a614c08f02c110361eb840c97e312c431b859117bd2fbe02e80ca97d70d6c1ce43cd879a0e2a5f4c10b04a52f96029801c97bf0f742784bdb8092032a5ecc5890c6d2e5e38584da9717024c0fe4ac589a211ca53ac2d11481260617b8980881b2524545840d059a29d455ec63f060929d625883d307460b7c17782f115be2b3c575899f147a0d6c31f8a74957717742fc4a75815e19ec4b68af88cf7133408a83330cf605ba206c63f081a294e14d830692db133c23584ec881b252454583d3129212c431f82d10c6a18dc29485930a1a) (q (ReplayFast.packedGroup 6 0x71e136829f04d506de26483e70ca210c2059c0e50bbd016601c827c8087010c0278b010add010e0598b5302aa016402180211dd207ac0c8c7cb16de0d1c5b4404380b202cc02182b5009a0aec024821302aa2d2c5a68b050696211202cc0b316a6008c02c8b4a81672d442b58b530b9616f405985430a7e0644010804900962d3c58e41918166150c5a985bd0b96010c77481b7000601740c841b7836e2d2c5a68b55166a2d245828047068614e2059c0b316a506460a981590136162c04e404380862d4a0c6c033031903d62b08b7c81a704a40a5404381ea2d1c021805d01ea0ae415a8499009a09dc0248003055e0c0458e8b0502aa05b40c88afd01a6071c5a6419190fe0a2443e418d8a5a07d40d44043804200a41c9866f0cfe0ad407a82af0602055c24a848f02b205540c6801d032a010c03089cf0ace06442e485bd09de3a3c3da8b4b072220241cb8b7e831b008415a80f5055e0c040a98155062a09344d080dd03d62d2c0c683330e7914763dc817b0f2106360a9848f031a1474523866702f6060c3cc46678f1605f4408451d8f2a05ec406418d891e05540c68a470f7909360a98155049912660ab815900960084014867f0932010c0ca8667003a0c540aa813f0fbd1266025802100520e4c3378568831b054c0aa87ad0efe06243e040f5892a12640aa8149027a063407a81951dc6199c22386691cf61f7a126c24d0f5a06143bf424d82f205fc3c541c787023ad207ac13d0292125424c80f5038e14841268c72838f063407a83150a3a010a07ac18d01ea39a40c8c0d7004103d60c681910a4204f424a84990292111415d82b505720554012827f0faa017c33788ff01ea16f41098aff038e2cec59f8b3116711f563ee8060832304f424a8499029211140c6815702b205544b781eb0faa008c74b800116562d641a48b3c831b04f40a4815500920134027818d03d6251c0c88b23164a0d245904191829204f4024804d009e063402e80030286123c24c89470faa06444508309083925be0aa8b4116762cfc1a681ea831b125424c844505760ad415c81550a420634012821d04fe2bfc0e38b4516062cec5a1895d872e0cd20e3c1c716122de45ba8b710406098c2158a1a838f125424d848f093205540e38b851622098c216816d12dd071e0aa81c7161a2c542148263150d071e1018397038e257257fc49505760ad410e8499088a2c9457f8b1b16422c9c594842704062c6233fc1f50cfd15862b08b729603000c3eec02900410e4e0ab81590fb906460c88155167a2c041c98b2b16752c0658781cb1605064624a849b091e12640aa8cc703222c041c9c39302da034c4414b599706072c59f4b3d967a072c5be4b4f892a044c24c844d056a0aec1098b4d160a2d2c59a8b5516b62024101842d1461010e5a8804316692cc61a281ea96572dcc0e58b30939f03744d5c02900c114760ab81590a39251e011804f02921f52422c9cf135602bc4a34809872a0e4c5ba47b58f6a20240c1884496171a4c364439189361254247849916162c441c88b0896330e5c5184afd80422bf40678049160926860a981550ece1da40bd876c901f0d4c0f547df83d61f563ef87d5068e0d4c5b847df96ca2db41a68b6a8fab1f545b947dd8a02140c00e40238a5600bc01147d5868a2e0a3e5c34b06a22d9239ec7910f7205ec405467f805a1f7a334c5430165199e0ab8159062600bc00e456f8cde3a2a2b0c34316d906de15d82b5036d14de295802f065514760c9802d0039104611989a0849b009422341b7842a1f2a0c7c0370499018e2b78eb08087072c5954021804206dc5a886690c322d643158b60804306dc5a8802100862d2c017805980b22d22021c043004206dc5a8802d1656072c7438b34808706dc5a8802115fa1f740a9802f00562d2458c835102ba010c58280cf00be21aa021c7d5169900865a78021036e2d44334818f169205640ab8043003a0c545a58059868e1f72021c6690042063c5a4866f036e2d4457e8193032a2cac59a81cb0fba0d1c5a580591e0e096458e8b55160a033c0218062831f14ac011c37d065500860db8b5115fa19a415d8157055e05645a68667003a064c0ca85030a2207dc5958b350042147429b81cb0046203c77385610e7a19fc0c788a10826104458c823716b13b9e281834b065a2d2c208843b16b218345ad480f836e2d442ac87dc80472d3457e849b091e2d241c38351004616ac2c94667969a06dc5a88afd0936123c1898b49070e0d441b3881c836f199c33781b68f7f1efc0bd880e91ff3b9c337c15702b23bb2333c6690cce19a40178b490a4205545a6866f16961a0e1a181ea8ccf172c2b5453b8a42172c2b141b78cd202ce290856880c714ec0318203036e1a0c33380b3072e3a2c5a546698cd223fc0178b4891ff2bf45a9866911fe079c0168b2a91ff123c24d831b071a2bf45a9836b0cd20abc15d81fd02a623fc015815d16311f760aa81ea8fa7150c0e14669855e0aec0fe87df0cd11f2e0ac8155019519a633482af057607f424d8157056a123c0ac815516a62bf45aa8b2b0fba079c1c68313003a065410a8b350fa6080c0658b048cd30abc15d81fd0936055c247815916a62bf47a38b2b03ce1f741c5838d062600740ca8b350a16140c3e581cb0cd22d423eecb2b03ce055c0ac87dd06d6) (ReplayFast.packedGroup 6 0x196e2318a92811b023400e4227844e196a3c4c7ab02fa1e223bec18303121df2437c03110dd3d9e29583268f8314ac3e0495592aa0a5414589429ecb008424e4247805a0c8a120c24704813d8e22c845f15452cae11380f901d501460288053165522ee22f846311753d861018d6a9ebf157c313424d812209327aecbab03ce3322766cecd111e06044a24ecd8306062c43d496b85c2099a4aac945051a25aa4a9c95308c22552548c46308be2a4262cc2e718b110be261842e82df132c08a816e9d8f0eec57f4e778a2614042fc4bbb85ca26725b1cbbb02ba314a5afc1d5040d2d3629a82a710433b1c1c4473582fe259a349c125037609ea32cc9c702fe25322f9cec710420582137c2bd04de084a2cbc1650bf112e625c85f28a9b02540808160846300145a640c3800a000c06141ef92160614526418f95f6063c0fa8596831f39dc7988ecb0b7a0b740a9885f10c603dc0f78ab102fe267439a8ab114262a3c53282c51e6216f40c78e6700e603b478685750bca28ec2a681d51e1e1a4c1628ecd16c62d7c66982310cb107be5098e77151e299473380731e6203b4786857505ba1d0454481ef13dd39de49e8179030a267455882f11ced1cd67ac82f70e6a02cc0b882bd03be1b427adc4b70c6d26b616389ac9eb33cc407b87351e813d5e0ce89c6935b12a44d648e7829a053c4734bcd87be2f327aac4b708313d3625e81011e99087610e822c821f12e416c8095021d3d4e46e82a70c653d460398e669e9f0afc11e4f4d812e058a7a5c2bf058227d239acecb10f9182e7338ecb02d2182c39a4f4987e6127247fc49311fd3d1e1748a889e8b0754162864a9e731a9411e41f585b607d2790c2db05793c4625a83e10715166629785f88aab16642aa85b89ddb17f422a86228e7f005400780c48d0f1a1c39f4a6f85b616445f18e4c8c9b29bc3268a4c94df0a441438a6e9dcf088411d4ee3802a001c04e4ebd88d2107273dce7b14752f960798be49d7700a404e4eb5845209e2750c2f1059a0c1274ec5870c613a561708a8882a30c4c18b8b6d02a1087672f821c9d2315d42f286388bd3181c5bc8d368bcf179c2f484f89d0f03cc2f5823c9cf72c8c57d420d8bca083263bc3e70805290e22a8c768c9b0a2c521454d85c62ac21f7c5db1e8618121f6c2f1072103c61f783ed045903be07780f10c990ae67a081210a9a0ae273cc1f71cd314b43224da184520af26cfc11b19e1191601681aa841b066c11d4209841a0a84104403b807619125fec6730d4e08e25f2ce6d04792f8e0fe81f9170b00cc3324b839692190a5bfc493070d2df65448b798bfa2bda0c6c5f5021606345b54b7585de0e425b9c5fd1ad92dc616081ec806f0b5c01b8638831b063412a4215843208540298e9c96df0034001809e96db0064005809a96d70b5c2fa8b69896e18e2299c2d50a652d963cc802d049d14ce08185331121149e293852304a92d8635b875c96b7065c0ca821496b334c466081e717491e66127879903512d5634b874e825f083c75e412b825e04ac00e4b5396a2015c1094b518432084c2a4c54903892d3e25a8e94969b000c0624b4b951227bc0d88a3a8a671e64299824e8f33093c298825284a308943cc403784a214b401b471b97fa079c5f0448583da1c6c34a84850dd60dca5a4c4bb0b0e18e25a3c5790c7212ec56e4b4585ce2a22219c5fd07ce115408a843296870bc432b49838362260a5a0c1cf1a0115362a68278967f190c31b424b897e3cc41258638967b01240268212967704947484b398a12143c2d04b3585e20c0a598c493010a01c2595c22504ed2ca675d8170964f06c41468cfa8a9b153402981c2964b012475d4b238b362ba2590c02903ed260e1468982963b01340e24b1b9ad6359c2d68d689633320402d81bf00ae112258ac2c30582240a588c12302952c3e0858254961b15d40f64b098b1607ea582c5590c4d1ee67218e9e8b2f03343dc41d783ae165c105496592ca34ba581c5871d412c06199845b1a952bfe2ac85ba95fb122c24b838c9023066440848bd891222f2569c6eb06e11b4608f86d0943b04646784a1b8a3e052a4d0c55f03a121f6060887c93072fd44e88cfa92df1bcc365410d81fa043400e4947852a0a2c4dc48ff86be1f2a43fc1b1051233ea43ec0bf003921be07c801c806f09441298037035121163a486c89023089c00e4257831a095a404c5e504ad1f7e10a87df0431078672a81e105791f5617187d48fbf014c0e247dd82ce38cc018860a8fab0b8450e460989fe13ec30447cb82ea38f402880c48f8300d419747bd809a06fa3dcc3df15a635920f1c06d03c51ed60d181fa8483090415e479985ea0af23cac49707091cf61b986a98dd61a5233dc2e90cf519fe2508f10832312c44c140f5832203d22f9c3eb17c5067e1d385f282a312ec79c4027804e067a032c15100c919d62988f448cdf0b64437466985e21d92333cda10c1a18543098d9e848b0b3c0b240b3848a02ca02cc52f00b114d601d85348ca30b4479045bd897e1aa22bbc03b1cf115be1788f3c85470a8c0f445619d263ba40fb416982ce3b2c04f410f821e05a229cc2d7021617d412944998af215da1c9c2d90ce90e4631e8e768573048417a827684fb38f40f5426d842a08640338be484d70f841c3424d897a059a0fac5911d41)))) (q (q (ReplayFast.packedGroup 6 0x175c07a85750ba21e2c2b18501001606a4663814913da3ae43e745d18c7a17422ebcfb70aea03d431e85d68f171f6c40e85791055176607a863d0bb1147631f8d4f02920c1a0a8c147060d03d60a8886301ea353c2368f371cee16f407a815110c6054c41e8d4e81eb05444318b3901ea0f4472c40f59672054443180f50c82143c28482d10f1503d640d8fc70a3a2a4c0a888631a9e07ac59c83d70a12140418a83130ad203d441e8d648a3b3f1c28e8a9382a2218c2878509130216a23d9c841105e0e94427451d83d614741d2878d02f61eca464ccfb039634ba402c31d1bad170e14c873a8b830ac432b4151919220bc40d8b3902a221042b185c102920c1c2e188049193143c284818303161f243bd85a905ee02f40b8813f1a9d201e6cc8d85068e36322e3c5c71081201618a831307721f666ad8d3b068e35222e3c3a7109d1716262884e8b832ce42e2881b0b8e17040c48f0d0f411136244844c8b8b17141658b390b8e143c284878b948216a22e2cb390b82171c2e28f931e5e12dc73b45c5967217042e285c702a23c347ad878b0f8706243d0478b8016006405183150626201c3c587d900f620145e18bd48edb06745cc415191922ce418b831302a21db454985bf1ac91db60a88b391fb6143c28485c70b523ec43b682f70ef60c540c58f3d0f86355a0a8cb391cb2171c0a848c996720e8c72c480d817a3ee2308c17d0f911836406860d1c5618446d4460d8c1a186c6d7480d9b5a38bc30a8e289017143c28084bb0b25006e00d851307f6195c11647a58f0605f43d24801900217f442d47ad8ef606043e4476d9fd21db23b4c31706262db425d83868ecf1da43b381810efd1da60be87688edb1db40c087ac8f87202c406479b8f8605f43cd480b901620123b4c1870ed122de46483bf116d3fae19983989fd3062c0c187689fbf1bdc26d4f5b85b618cc2c48f5b1ced05467ef81f502a13f9e2c38f0c9fb3091416784bf151e39dc2de86390c7a3f627bdc31509a6048c0998f7a9fcb12a47f1c5eb1c813f7625f82dd1e1a2c0c7ee463385b616243194fe1833a33027efc3d51cb312ec72c4fdd8b1205a27edc317062612f41ea8091070d3f6628785011ce631e42c94ed387523b4a7ebc4b71fab18f42c48f2e9e3f12f478f4d9584c636527e9c2d704a53f46321818e9f970c5c1898591012639c2721c153097e390a7e4c72909b5396618b83131cb13f1e3bd81850f410c662588317063205547e34c8b9916352a7e0c4cf0889353e2b1882e9753353c66281e717513ef615981f69d5f0bbc7574e839f1a3a0a7cdc01300c1158e7e085631f7a3f047e5834d0ac60c4c69f8fc91f353f2e1898563062a34e27decfbd1f95158e7cd8fc1068a0d4c1a785090a020c546a485631a993e6e18a83131f353f3e26884b309d93f366a683531a713f2e18a83131f9636d41aa8db09f970d341a48dc09f93142428085629f8f134424e4fc585ee3cf27e1c4891c653f0618a83131f7a3efe6a58d67068e34f27dec5090a0215a2405c33310153d5618983191ea93eee1998aae9f730bdc71e45638b9e158a7dbc5090a02158a7dac2f702e9375e6e284e91bad20f627284df1c8520ce41e8833077e212241ec3a7076620f2645cd6d085a322a7d9c4fb0a0a164a7d8c2cf14813ebe26884ec97d317d45f44fad88b611844c94fab8abe15644a74cf3883633cc20e4fa9877e0ecc55a4fa79b22185c6fa45359d26024c29a4ad587720f141d68ad4994f329c7d38fa906aa328c0b68c149f5332840b68c129f4f0d241a588be994f329c0b68c1b18320d346084ca79952327c1a68ca69f4b12b42754acb85a20c024f6cd5b039e34aa4e9cacb13da15644e94acb8ab6157c5654bcb89622f2a0bbc17709d93e8e560859b159d198602786609f4311ac27a4f9f87a60caa12cc54b04b13e4627d860297970b447c84bb587ae0f440508bb497872f2c1a38bc28cd701343354bb58b8e2ed27cec52f1c753b3616781608487090c3974b8589a20bc40ba46599d9a196444a424984922e127cdcd6f1aae0d146a34f9981220e22627c237189d3e5e2678c7c91933e5c46083b911913e5e1e383c1156d26ae3e089aa916f0f141e588b69f2b024c0fd4f9385a218ca7c8c63f0c6938ee25684671c752af61688abc9f1f156c146862697d3089414b8be89f1b0b341fd4f8b8e921cb27c4c4a510f13d86168863d16053c8e14182fc97f316342f886388e03135c32181f4838307040df84fb0e0110ce265843282df0ba40b74a1d81f62872157c2bb008615d415781fc96b712c4791426d96b609b2151c2c50545214617182e1143d20a65fc8f6119fd1e2615482788efb1df43c4482790a220a4228882690a3115c22e8850844f03e41134f8780d20af23e0c00d0006026a1c1c3830f810d0627d83409f0b0b5c31c4f83802a001c04f4f7983263de27c0c4bf0c713dfe03682bc84a305541284f7d8b122daa086c10d1c653dee18c85130a1218142264f79832e07e27bbc43907113dd646583b911853dce2ba8042844f0fcc11348c58946128446246499d260c9c324852f04a93dc625f87dc9edf17f46574f6d8dfa1b2a492c4a5094612844924f6b8c9e189241bc4a3094220da7b4c45908be2bba2bdc2d70af618e21c2c4bb07092a4e25e83848f57106c20e85f70655) (q (ReplayFast.packedGroup 6 0xbb40ca87e70ffa06c4691859b1095005e00b8776813f0efc78c4017802e027c40b4017802e062c42f4797850608847a7467d8b123de204fc0170f2e217c0c087c4802f033400b84b10f360b7404f8bd90c762c0c0b4409f8f3603342858503032a064c798809f0cfa159400f87d08cfb04e433e409f813e05fc3e2409f813e18fc40b409f8f360b7406687a3013e205c4ec8021060e02640a38bde8f47399c3cd47a188d62c423cdc79b0f8a05e43ce479b8f361e5e0aa87968f37205c0c2879c813f18ec04f449b82f61f1224acf731ef10f361e983cc870b140c00484ad07d63a647cf841a84fb12fc0b14021870a09f401082ed0552142c28a81990326181424a829b026e093a24ac1950536123e24784950f36321a24ac2630f4233ea247cd370f42324a1c2c02105da1ff213ec02105de0bb43f787e30ffa1f9c3e88195032606c40ce8cb681470674669402185a2008414d83008043207400480170022065c0cc82d1057a00840518f61091e010c2ba86390a16169c40e8009002e00440cb819905a20af401080a3008615d4328882702aa09f43c287e10f4d09f60c9804305a20c0424785750c72140c28a85f90022008424d849502aa142c06b80dd070a169413e8e8b027a31f465380010f5206743d1484197620574623482b9056007a41ec193032a007c41bc50b0a061592419c193199d20be0c98cd29057142c2818568904f0024008801702a6026c01047bf832e06641668f791ee60af23cbc2f105a239523bec77d0f7e1e5a33ec4d10022005c782817505ee03121e6c4af079913360a784cd0cf9027e004801717b22c0c04f467d86b619f240ec15305ba395240dc4c7099a2ba2408c1210c0609fa405c3a917d5201640088b9118120061e383c5075a233a3f9c07900ee24123f5c5bf04d90276006800301391f6e1788abc85d3045414385fd05d227ca3e1c00d00061f0a3e9c33314311f3e1b7847d08051f3617b80bd02e11f26230831d094e10223e1c4d10da202e40b9400b859e12cc3a8800b1c651ece2f5840480172e14005866880c7076403147ad83b239f4031c2131ca6018c0fb47a585ae18d23d0c26104ba34123cdcc9304be3212005c0670062002a3c8ce3d0f1b0aa40b3478b8962134416e8e330ea23b2c3b2817500ce002a3c1c0550675110e2678442824b046c092808c870700d41c1832f0eff14bc31c40e38ae201ac1b0400b8016038a086c00b021915ee005857a8ef7002c408476b801621ba095c00b02551b4600586d08ed3002c7ac4767801621f20f0c00b03c109b6005826c8727002c1c94131801604c23b0c00b1cfd17be00585ee81ff002c07f46dd801633b232bc00b110d18460058e1e8bb3002c75845c780163a7a28bc00b0a2d0076005801c8b8b1b2417e459981b60c8a2b3c02f065109e61b48279037d158e48484448a5b150c58e451d827a05242234513809a1f4a287c5cf0ad514265738a390b362be2280cfa314550e1e15b82ad049d0c6636e8cc6811b002c041808c862b002c044876086270e0c2cc863880c7002c2968062822f2b547d48ab681eb0d8c1dc83a71f522afa06cc2bf1bf1002e07a831900161f240bf80f503d603647818f371cee353c189877b10ae1fcc79985eb10821ecc40240f58016218c0c187c91ef6216c06c8f0301ea114442b40f581b23c0c07a8f33106e17142e384db0e521c1406c8f0310ae0f9c5478f310fe603b42f5867e81eb002c0c5877a81b30364431800b0f4205ec18c87c881b31f0c00540cb9dde3cc200dc0bd1e81006638386ee8027134c406400b9036184428e88630b8a1474431850f062a002c3cd87eb0a1203d400980190196195c5ff400b8fd6045c166801b07f60e1c18a851d10c603d4750856f0a2614044008fcb1066159c39384db089e209c2b18f550c56002c06c8fa31c1d159e00d83150a3a218c08b8fcb10661fac28486ad10d22104427859b17d5142628e88630fd614240b5817d0bb2143e7ec801a8a13029c3e48501822e127e16682f1008204f4180400b822e1404005857303f60a6c0d543878036045c28e8863093e1294251866f1f961e320e1c45909b5006e0e182451c8612244fd8e770dae045c166851d10c618e40f9801b05e21eb20e1c11701ea070c3b385d683870e1c28480130386143c2fd856f0ace20021c3c3870ecf045c07a85090ece0bbc0ec85c30fbd1d9e08b850900263a0a1c3c51d10c60e1c3b385138a12144c2b786028caf166c42745d785de398a1c3c51d10c60e1c18a851d10c61424280800b0cae06ac2b28d0519a235d40e585d68c23045c16680f50a12004c1778e6307f607122ecc77f015e1e4200fc01f119207245a041178016045c7cd45d78ed6061c3c145678532048413d401b82a60b3c00d82bc8a1f14743b38862870f0bc43b341179fb21474431882f0f42158c308811701b604fc0204317829204f4224431585a218f418382730292158c0f54117905e158c28783150ed2051408b43158a1e175c18b80d71ce6158c2848501001606a42b3813f0bb2052418a878b198d0c5e18b8313070e202c1c443158a3a218c07a831500821e6c3d2855d1c0e376c1cb8c1a8f1727b43e645d98a3a218c1d683c51091175e7b0850e8ba30b3c1fd450f8a3a218c2e385090a0215a428785010ba217642c945d19aba) (ReplayFast.packedGroup 6 0x43c254840706160c4418684310e221c14204840088a7115408741b7821e114c3d78455036d114e08784530f8e06de3eb8407021e0c341878669170a029c08981b710991f5e4168407109a0ebc1d288671ec220fa087c10f1032215441686e310b212b4236845b0c7e25247d786070ffe1f1c42685fd022a1f4c6168cae8dbf0c4418686de8edf1b8c42c474787a63ada3a2c4a700330dbc00c84028dc711ac37146e7895e0f4427546c18d821d6a371c10f1032133c243c4b10c7e13b2203c10f10310dd6087863f1031043e1ba810f10ce1dbc3cf4375909a12c44168559075e101c243885508c20d5c3738a470e8e1f8c71887790fd23f141ba4487899e3a6423387e30ef21f5c1ba4407821e20b43cf83af06220c34187885908b613241ab86e30d5a1bec1cd8431014e044c7828744821f043c41f87ed105a1fdc79880ed071e118418587f1109a17ac1ab8487080d1fde78188548fdb1fb43f788668feb17ac20347ef8c763f9a3f6c10f107d05de257817709d50d5e185830d0ab20ebc1ab4447899e111a3f2c385003a0c9420d47e3821e0f4c41f47c3806a0cfa1bac17f0f8d043e1ba810f10ce18ec278810f10ce18ec1ba87e307ae3f3c3e147e38f8e0f5c0bf87788faf3cfc0918ed707d6096612c84448f3712c43cd47c38ef206143cf479b8c7613b23c0c46110590dd6087830b06220c3c22788670f021e7c2368855094e3cdc3f885eb080218ec7868e670e1215d403983748f03043c433876f830a1de43df874582f61f1a36fc7810dbd121e38286e486e3121c201436d8e3e21142dd410f8f861e6c416836d0ede0b941b1830b061a15641b885750af21e8c5b587e50be21fc408782bf05220cac17e86c90dd20d5c22d84b910b10dc63cd87c306161f5c3a286ed06e11f5e763882c86db0c2c188830d061e21542ac84a708c20d5c37286ed0e0a0db420085750bca1e8a3e8c36d003210021b8cf5106e11f0e3cf817b0edd1ee62ac83568edf1ee43cf8e6700e61f1c33e82f70b560d8c3e18cbb0ede0f742d580c9109a1fa42cd8d5e8f870c2c41687e90fca0eec2bc82c11e1e2b4c34a47b98f8e06143bc84ab029a26042d58311061a0c3c06487e9109a166c2e3878f10b20cec2648b770d761be41d483988f1f11ac091878e8f370eec1d4882286eb1bc41ba47738f8e002c3cf47718aea1e8a3b7c7710ee620ec1db876e8ee70eac1d487728ee320c442383c30ee111c612e8d14881317945e54407880e11c4204425796d617d412b4785844a3f4a3c0c30f06221aea3bec5810041182e16e84bf0c151dae258863881c30c5407080708ed303dc18a476789a204ac0ba476186fa3d9a38fc2c105f91b7626389968da30b747b846578f9a140230cc1df00e1045e16c81668013002408b45ef80121e6a2e3c0090f850496004812480170024005431580120c52046c00901190436004810c8af700242bd451780121daa095c0090255145600486d08a1700243b4450380121d9a1c9c0090f7104c60048130870b00243b042a3801217ba07fc00901fd09c600486dc84c700241c941978012195a0cac0090e3d064e00485c68043002428b401d8012007200bceeb0c690046457887102f62202004c1950fa2064c415850b0a0615a43e88193032a04f40a18149002e0a5c15180091992072c67f4009802e0a5c0a48143002200240308271027a0a8c2858515004218140cb40218fa2142c28a8193039631d4131860500410a8e0088009032a018428585151a02359c646827104c63c4a138c7f508c6116c23087fb0ff20e143fb4197832a341468081490c2633fa010c19319a1005e00b87d1032609c441b819700421f5c40987ed033a200c2ae8cca84e3005c138863d102d092e0ce82a2833312240ba401782860bec1388f31053a005c31d87850ef9005e17d87d1053a050c09e8149032a066441b824b04fe005c3f181971e620bec138850b0a06145432186030962291c1c280dd0bf21fbc30c8781046e210230cc1931992332c30c88328fcf12ec74e47e38fa206540c98c2b186e072c62247e1892210823e2c4b3148d1efe26887ad89620f5c7624787836234823c2c50b032a14540cc82f51e7a204226cc4d9198d1e063c08787033a1e12223c3eb08ce111a3d4c4bb0c71164e7e181748a1b14342c947a7895203cc20247a385ba3e02318c5230a4218c23cec2990c0d1e360b9817109121e323cdc0810dba1d846cf479380760e220ddc9ed198d045e17981d9042606ec16d81170dba055c6d0411785b60bcc0ec82af1b361eb207ac0f5022d1e2e0798fe48887119c221467d903a1e2a2cbc2d717d10dee25d8bf881c70dec071426f85e609ba16ac2d116b5043616a810c892b0b6c2c88b8a832f165c16d8495032d165e16d867c8937024c5844197832e066424d8f2084e31f4428585030ad209c2288c59b1b01126e12587d084e306544178d07039635da125c2a9002e14442818515107a09c425f8c79049a164c31c824b0b2d09c641e8021102e052409e801704e2126c3c7879d0312217a3c7c4b11d6e1dde06d8f048937142c008851503d6181424d4271829204f4285801105ea09c40f5849b9d16112424d878f16021e4a010c50b0a0606540c987770fa2159401082ff003d00863df80208eef0b4418287d110ca29d4288850b0b46))) (q (ReplayFast.packedGroup 6 0x14c404c803f0742262c1228181132e06044cf818112c606040818990863f13141d38f18814b131c0a780af074e0d6c78c87270e521ab435e86ed073a0e6c1f480a50b3e167418f831d0e6e1b6c19b4531807e045c298878d83062222298c11711690c3e1d388b0822f00fc0c0818b12f9040e1e084c50fc61bdc78c403f8ade00fa071c08500e2123408b403f8dae04cc01f8a8f053900fe79e82b11e7e1b5c16c8103007e1b5c79e82b302ca134c298403f9e7e04cc36b84d70c86038c14e803f061e2242071cf3d05623cfc0b282d909a6038c081c103048e093a298c09905b205542c484bf1cce1e8c71a81f9010a14c41b08aba81c7055425f8e671e1a16f4071858f15751de6371819e8e5f242476a46d78ade1b5c36fc18b030e247236bc56f0da722d4286c18910f10f0e018863f15ee1eec09dc03111aa12fc09d83c30a1a2dd47b08fd50da21c54600450d878616f401884bf1e5e09144fd8f310276235428686d30e4605460a887fc8da700c409d83c318fe1e7a286c7b7031d01a60b48069057a02ce059872f0f4613fc28643c3806218fc09d83c311a9164e13684079cbe1cba1e1c7b715ed039600a80e50da504ee25f803105a2235400582f1008a3b2c36f83c30b261b5c1ab850b080e0f7c303813b027215ac6cb46d7806212fc17880450dae1de4006813716511de60188ecb05e20b442c98515003a012402046df897e00c402282f105a23d8431e8fd50da20c0e181813900810f0e36f87f115e900c6018878d11a900c646a803107851dbe31d8fdc8063399c01880870ede3b2c79880f70a2a025c0248f0480631dbc0188f310c1f1b4409b8f048063235401883c38ef22aba018c76f17b20b6c46a80991cce19f401880850a1203241e18d811e6213440aa84b10c5638d407b83610bba127478183f68787181c5ec85bd1afa35fc1e184e90c1e35aa1e1cd5f07862be23ffc13b1e091ff679384f08ff711842f586268cfb0bdc33e47f98b7a1e8c2df860a8fef117c5064095812a0072310c55b19063a4431047f1876e2b8a3f6c0790af207b23f4c59b1d8500862c7858300411f8e26280ad0faf166c40547c79cbe08b23c6c78d155d1eee38488d48f6f06044cd47b185ee076416c854d0b26101c2818515166238f22c9c11901ee164a3d7ce451e9d1e7e46a80c701921c542848bfe87870f0c56d479188da3e923c6c17f13350dbe18e836e8f0301cc45e4779830a24ea3b9c28b1d511dbe57b8aaf031623522a6c2d90a991d9e17887208ecb156c14986268e2b1c544af80ad131901de3b2807900ee24023b2ca0500ea249a3b1c101012a3b322f3c0eb0039032e06585e681df032c07744998196126239bc0cb0e6d13e606584f88e8b15643124715815202ac518471186360dba384c18712751bbe1da83c115a11b7e1da86de8dd3131457346df87962b92354c225057106fe15582b880af27440df8057008115c62ad823f052626da018c4b30ea238cc01882f50ece019c3b243a1897e3f521abcf3101ee399c7658407010e1452188c6411f610c362ac83af1c6106de297832681fb0b441fd40cb819606dc0c488190d52032c0db8187094a0534188830d05e21de479e885901fa213422c83a10c0e1ffc2fe86df085e2e242b88b7b0e2a18f45c386e910ce30b41ab8656874306dc35482f101963cf442c8459030e1de442680fd05a212947a0801b0e82029c3f4863d10ce166c1d046a9819606dc0be87c681fb03f40db4571861a3b045bd45658ae218da290c6a91e1d043e2cd82eb144d032e08780cb10c1112e72287968197032c3cf44318a7e0dc61ba856481973c0c1b880ca812f021c04b801c87070c5473343758a4614843d1416582ca0aa479e437188be215207ec4c301f90cbe0b2810505560aa4044807f0895024678f8091097a3d3407b832e861f019c024802900390c2e113889100ba0c52096c2d91851032e0878861025a1e7c0658f3101da399c185856f048a1f1c42a814f098e06041b887791ce60c3c3b440cb825a1e7c40c818b03061de416e8f3302621ec40b287bb06ea032a098ce6700fe3b2c79884d3026205cc05c8768861f01640938431163d04b61c1885881fb1314421403f87e604b407e803e8197128c185830f01963d441b740cb86160c44377870701951bc61d984da87430c3418783a107663f7a1c1c3830f3d1b8e3768fc887073c0c1c1444b943a102428a817087070e0c22581b710aa3cc4076830b0622100c38486f11cce01cc185884d014a20fa225c10f0896214c253883888a710243c6444b8942128c41a443186160c345b3816d00aa2c1a1c1cf3307050cbe0b382a9081205c43c8811f065e1452204c0b9016a0072203c2f70a0605c21c1c383080d0dc61858311061e12841b843839ec2091479880ed036e130c185831110aa128420187050e523c641c18778880f043c430881903161de2200c0b91e750e0e1e583b5108d0cbe24980e080b30b7425f838304fa00e402c832f0a561e8a1a0c04f0682112a0ccc2f1033201121bac3a70f6d071e0d881c6836f2184087c6e310b210040db83750fae101c087830f105a1e7c3b984b30ec60114167807301da102441f824d109a1de4055867b0e821ffa204c30b06220c3c3a244018f02043a0dbc76f080e06dc22984cb080204544a487fe8803) (q (ReplayFast.packedGroup 6 0x5ac2ab4059845e193449e8ecb1cce01fc14e80590a2a1f3202cc22f1e060b7402c85f303d608ec18e8fe113c508ee11d8cd48b3b0194229801b0aaf05ec4ce4453927a06ce25f82dd1c66399c02e876880cb019451d419b9c8a08fa032c065036629945098a8f127a01ec2558a8902f626744f781b103350ae61b78acc83db06c4325869b0d62081462c80a71e7e2de20cdc28b05ae075416082e310461b0c36286c71c7e1abc338868f0c9e08140af81ed03d2029c076857503363cfc5b58af716f22bc4776880912d506ce509806503662a2414181d500f60afc22941d196f2181c5ae41b3927a2a2425f8f0305ba38cc1418af101da22bc065c6a501950196400806514ca089414b817b133a0bd415c406580ca284a065c6c5104501960bd899d15d20d6c7a080a710ba01ec0ea82c309560b8c14889ef033a07a434686910d2a38fc03286890d4e194c105820502be16742cf81b30196155c0e848019002240649e8a8f14c92006509893d1cce01cc27cc1d5057e0a44229c8230d8a1a3c0f4823b833a27ba111c5850bf103be0318adc819703bc27c80cb044608ea0b1c1d91201023e047840908a6047c40041018202058a4f6c19d1999221e321888680c7018c55849b78e86392a4c6c2c71d0d260e16389ad0bd62f924afcaab135a33bc3c549279dea06546c4490180360bdc07f452180ba0072031cafb0a422404493899d0f9a0bdc05e8119023e018a493cc79124705ec49e49019476190c57480c90a21233e4608e6d1359083616d820c919317f45218ea51181202610f8808918303cc4574861815e1f5a290cafb15d214844608a1309560ea41ad857900f60dcc0bd86f50d421a5c5b882a1133a006c4308a889183284c2bc893d097e399c79889fb1e062302462c6a10e3f0a4438f452187520d6c51d8a13058215e4462893d095601ec2908372918b15e47338f0300e62bc4787873d894e1cf2460c07301da299477b8af091730a44754410781f2041c00e48af8bd61e5a451c4bf13f63c0c443cf0d0e4616f2440c295136521f63c58cef13a921c62ac8e2490df0a5417e48698c0e35fa433c5fd1afd2196382878a90c7132472845b5877615642da486185161c7a42fc6a11045216642c8f0e86df129c1ad83a506dd216e148882290b32c2c411485789920d6c1d28fea90a709c40fd44f3855a077c0b442a390a60ce210ac2a30c6d030e279821501861f1a42ac2db0c722dac5f148538f06151a19bc1d905e60cda2a3c5471db2085a427c1df003908360fc820d0c711dc625b85750c56213c68e419f8bca1dc40cf484d874e2132427c31b084121361df8ae490970b0415f89f6909317345b5483f943e1f8c54147758bfa26f22bfc9070fc624ca095c83f0e59043617881d901fd03967338ecb01ca01fc09587cc81ff02f45a987cc81cb399c03f8f3105ba12fc0a982f508020c5407f810d01ca15fc3ba46e989861ba2423c3b31245018e73e827105b6397c0314843898a2a82420c0b70176007241fc749190520f679c87288c670b2403d85790c6520ee7c58e4a8c670efc31986951e1d1bae17381b116bd18ce251870b0dd63c72124c63d05a218cc2c481fd049207e241cc46309b520de1d383bf126120b615983908fe31294496430f8fe621e403d889c814b029418746818fe220b201cc0390d01200630888008c5f000c317480582ae3d2212bc2d704ad1cde39b880487d30b6c1f442418e76076417782af059a090241ac201130520ce16d85890c710f1e1e38f748437086c54b83ad1519086e1dc821a840f081c1ca8204906313144c841dd83b607741b0482f8af216da411c2c11d510c3e18788ae8fbf076441187de905b227c44480af11a120ae3338e188ac33a4c2b081f8904f3194631861b189918163028448846708cc6274823835616fc0fc462f800e1b6a2c1c62f0b06228a120c24103ed20762448eaa90330adc07586108adb13fc2b6460587e2181240bc1db00e11a0639c86810c71204e017802b08352046025804f18f9202e76c890904f5200e25284a1126d1fc640180a90fe1200e4c880ad12c51f1e0ec82cd197a39ba2ecc1d9167a01840168b20801f0bbc16684f31d5e003c72f8e5d1dbe1762007c2ef03b22d44279800f0f8d200600e809500e11fc60558a3481c7076c07147bb94da29ac18e8a688f2b122c3ca457b8a8211222b2c4bb0af50e6e262835b074e0e6a1c9c56507251ede1598f3c84b3048c26982591d911cde1da880107962afa08ec127023a1cda3cfc5830eeb1a143d14737812a399a36dc22d0a0e0712331c48b0cc519fe3088070878f0f1c1da83c11569164e00a83f3114514c6042809f824e027a04ac08501290fa62c48e52807f128401f433784523c82052c3b507822a5a01fc4a315b100f601f817d014a00f443c4117851a316201fc03f111202960c3803d007e0604475403d807a02941f48117066e045c01f8888822f029401e811707d3170c792810385de15340ec81531e62399c79080f70b2502961d080a502060cde0c188b4820700fc44480a58742045a04fc11d003900f65478103113e14c4122810311a614c43b18f3101ee399c042801d007a01cc07683a1007e040c44484c70132091446284250eea232c453809f0bd61ca4382867f08fe0294468409f9196027c46c41038302) (ReplayFast.packedGroup 6 0x3d845584013804e004c049859105b6394c01a8afb156203241b683fb1f2a08e40e08b4b1a05009e01a802700b20fb45584059804e004c0b1805901de15bc5448afb16f217ca013c0350026009c55881af8c7a0c1c4168248804f01640778afb004e3c94106402780262674013808100e631e449e8add1e8e2bec54488e705b629941638221050e260c57884b703a618e4574881b03e628ec1b680c9015e1f5c37c81af17b62c4a0f9c1d917c5074e0098c79127a299414380730442260c57884b7058e2b742558afb05b615d40f98ae91da61bb437a86b10cee0ba40af8af701da11a41f585610835009e0098afb18f224f454482db0472299401382c704420a1c73781fb03fa28ec0e081d316962cdc13242398482083614d85fb1475009e00982af004e076417787c71e42001c317822d1cbe175a013ca8914ca0a1c1108013147631e449e8a65058e15d456e84ab15f60794574881b06da0d6c05783a9073a1be435686a50dda1d0c4c68ed31a3a16d4725815d004e08e20f6c98d00cb3a943fd4059802600d416d83fb156100d602c8035002601940498591041a126c1ea865d054e00ea032c01300b200d417d80ef0b122b74544816300ca0a2c53281ed054e020404584530476121679f8227081108ee544823b15ed114e28a848b091205d40b982b10172102428b80ea8477004c0398add1066179477687530dda08ea153c01302c62a2416d81fb03fa068c15981db1696145479e81710c0e2de44e88d04806b016400980350126164410683d5117a11ca01ac05902d60bec00d803515b9083600981f505f6190a02cc55708a500d6032820c8027284c2a3801300b20b5c01a8b490bca161c5b58f6115e22ac41538e9515120a2c2bb86c30d8e38fc3278eed15ee3f1479f8a3b014e12122bbc013006a3d845588e95058221bc4f7454780b20b5c01a824d00263d84346448583aa2d2c102403580b200d4009838b8c7a294a153c2251e82100414b80b5020e2d9202cca1314ca016425b8013054e0fb431e82d1060e29041fd8f1505020b14544899d147627bc5a5822103aa06745968264854f0a9c3268013006a161c1ea838a81ff11a41f580fe87170a742a3838a854f01640098485024210042b28035096e0a9a2a3c577104113e62a38e8a890b13e42424565845203ec67844f98aae2ac2242c0591e0624f202cc013090a13e431e82d1060e3d841fd828100b2299208bc64b0d62045a02cc93d058a2a245788add13de08840ce805889f32994558869509f212142b2893d00262a245788a3b006a233c406858707aa1e022b2c48509f2193449e814d03aa3a54162801315122bc401a8221119e23042c383d500e61a8c1c486b9053a27bc2bb819d165d13e653284f90d2a006c51d44f9890a004c34a8473026600d42c383d5117a01cc27c85648d2b1214346cab10aae24f22b2caa512be2462242c013097e0b747988e6701da01cc242863d060e3cbc52083fb0b7a0a042ba85e50aca29922cfc1b11a09159651d82c50d1a08842cf85648d1b0b144dc823f0b3f3bcc78744859e6600d6558803515b90a9e2c383d5054d0e2e7f089ee854f02341c5401395f6284c4f78013090a0b447928a650ab60a9c2b5859f1ae223745a342a7854e194e2b58e64890b28ec009848505361b542fdc9ef1512156c593828d12c912165098485147517ce2b780c906da21a2242ca65002617cc14c89ef05a203241b689ed04ae237415387a9090917ce5098a6513de06742ad829301920db46d1881f19bd167e5328e6513dd12160ea8b4516ae2994544893d15ba2ba41628221095601ec2bc83a909090e361648f2c86db2c8c51d401395622bec0098a1280c706744a6401380c60bec07784bb0be6167c009880d0f9a124c00d811f023202341c685fb0aea3a545448ae913de2b3414483af0aba0db22fdc2d7167d0e3617d864d071a24f453289ef033a17ea1c6c577054e0e322fdcaf715d22b34616833319ae2e7409c8eb28be7018c2f98b15128e17ec3618e3f14762a24574859b0dd627ba2f9c063162a167c17a85f3052e1aa22f9cf41014e16742fd85f30d8517ee7548a3a8be738fc51d8ae905c61fa22cfc59f133917be3c58ded131917a622d874487170e241c5832506be00722cfc0631245167614888808acb08f411c819d086717ac4f1406385ba09340318adc857316342b2406385f6018a12cc2c110b1095e16e85f2841b29940e8899c83db29947be8af083a30a5c17a86a882df10cc389816e81ff096479f4065845e0194326803518f203bc49180ff127906be35281af0c9503fe0a687d5057e0b6c2c4899d151228ec11080ff15e212dc42a89ef03a60acc0f68f3d03a106be0e9820c81ff233c464807315ee1edc0fe406581de00d4032817b057e08bc16d858914762674171840108e604840998f4105ea0a44248848915ee029c05a88330bca2f8c0e982b71d521b0c36286c71c7e1c1432782050f1606bc578827f0bde0e1450e85fb03f63a5c311844f0835019663c893c80b327540798bfc806b284c032859d00b2240415c8a6515120a2c544807b133a3f143e682f701fe181c5bc8119023e0adc0ef8d371766041c00e814104ae312401a8d6d15e20ff46a242b982f6240211dc2b915d101665098059045e193414e823b151226747e285e88477))))) (q (q (q (ReplayFast.packedGroup 6 0x2acc5008aaf01e60b9c11083b30b36075422883e709b61c9c394872d0d5a1ae438287490906100c2dc8399068e2a521bbc37709b5082e37f84d908e63d0409980a704160f542c380d71179082e48e8485126e24cc482893f120e24ec0ea83b305c6166c22883ad0415136648e86ff0d32081e02d848512662444483890507aa0ae413288fd040e067426c4699926e247402d82bf10a212144998905127e244448383b305060bf436186cb1c7e1c2c3f484db014e114479f893a871f128c3f8423984721a6215cc2b9071e08bc29cc6ff00b50ae654785390572188634f897c871f188411786bb00b60e3c44889fb09120bdc7678e3c8da70b0443746bb857214e433bc97d03162222310c2b90b2f1b7c369454f8c0e24445b9893a88df234c0c3893685732a3c5a182b887171bcc261838b08ae061c1e584db0e5a1cac3a4864f07961e0449688fd0bfa0a3425d862088af130c45688990df217f433b438b898604ac39242b9871608bc792830b08ae0ae435d445788ae07aa15cc539133e11bc1178f250a9e14e43e385390572165c4cb42b98572262a3e3c63311d50ae61178f250616153c15c829b0f8d11be36a822f1e4a0fe4185853908dd1f1e212860712a225c42ad828d036217f46d38ee11a1911be212860709ae25c42fe846f1ad91aee11786bb1e4a016a3dac905030e227235dc53912b51a8e0c088b480e301c435480bb0d2914e654786a3053614e43da822f1e4a153c1c58a8f0d751ede47e812b8af20efc09584da8f6b05f454789048f27060444e45398a720ac45654781915a061c488477188b21fda3b4c81300c11d9e26388308dff1f3408f8119003602f417b805f0dfd1d16477828b11e11d0e31a85cd0c711c9644c818711f91c4e304802486133d84184407183be02dc1af808300e10ae627d84fd05711bfe4278b508c0b181422246f98cf21bce46c8187127d19e61e583b311a117ee08a8f6e86170c2c02d899b02fa2a3c49d430b8bf619e402d838b0de605f437c829b06160b2c1fd891111fa24cc05788348df31bcc0c0817d151e21e2379c29b05960fec35380c912e225441468d328d7705f4175c2eb098e24fc49b893308be02bc3f483b30b360eb2358c17d10f11aa606f805d0119148602f85208d4f26442cd899e8d07061c47545fb8d06060c341817d0bf51a0e341805b151e1a7a351c17d030624722dac3d50b691a7e0c488ea8d370c6c7384699906e24aa34ac05f00391a360c188ea8d07016c4be4679942e153e02d896302fa2a3c483412d852e04a4300827b0a9e112202dc12d00b6285c5a18a248cef156c14684db0b3f2fc4312405b8cee15bc178805b0b3e06fe14c81bf07f5167e5318607148a17f452289b500ae167a2f1c5e3045904e62b782f115961e7409c81471652010402a8c8a83331d9c09e8143033119de02d812d149d192e09b8b250081114e28d801e87cb014c79d43ad8c5e1a7a0d1c28d0cf1022637f84830e49016e096864b1686074453984d71542068c3038aaf0bfa016c3218ab30192114a02dc1d114e6068c55786071542210c044891d00b608161d68a9484071a643ae405b94e617f422c84a5029a135c26d87270e521ab437682051552042c1848a9d06b6016c5c08e130d760f943b88b6a80b729cc2fe8a950666215c1cd82031092349402d8dfc840b1bec22c83e7085e0ccc54a41a395420b9c044891d1e7e029c54a89cb036208140d18a00840b12940ea82050d3e1c2c0f9465b88b2196a325c12d1686192a337c5fd1159192e45a8187168617ea317c70b0de638e426d46239e3224ba2fdca8f1239151e2cd8aa083e713141d68838825b04b40f98a16825b04b40f9854705f6135c32181890bf6243404788a28bf706242a381f30bf504b60f98547031229742628623025a243452c8a63011e039425183a708b227dc52284db0516217c3994623831217ee048890c825b04c4486408f825a19bc2a680f7091a023a2dac0930b163ddc24d41f38a8e07cc0c48089120d15de0c4890683e707cc2a34239906e211a0f9c2fb09ae07cc32181890471114e2cd8e2c8473022449f80c91266166c490856b10e107ce0e880890b6a0624496891109460a2c2b0893b098611642fe8577120a0b4c49983a709b61cac32786230bca162441981f30472114a2bbc1d1011216d40c4892d0946158449d84c30aee24ca2f9c45908be24d22f3ca110bfa27e22ebcadb0bfa29fa2dac1d1011206242da84a1126e0b5c2fa8b488b6b02244998289120a12142b0857792761164488820711f915ce1d384da890b131449944538102114a0d1c2d3090a3cf404581a31f790a2604982d30b1607ca103c1d505c60a240d888230d861b2c71f870b040e136a044c9fb1122022403f84528ac3017c24245578316227a2a3c5470316229a2a3c18b151e143228bc3cb076a24c21cec46308be2b0a184c2d70bea2e0c75142af87aa024c2c5879309350a9e1748b611dd909e625a87e484ef04942b2808c84cb0f545a6424980be050c2f3424182363ad2031c95900c6259a11dc0930b223e5472683090ae508e604587b4841b09e413b40ef8aea03ba0eec1dd093907ce0fd81fd03460acc0ed851502ea05c424880b9020e20620e9c05f035503be2f28b68806b37d46e986831c15009e25b8854802700d4013801300b3) (q (ReplayFast.packedGroup 6 0x2ccc08b438b85ce088426183b30b36136c5c38d210e5206c47a289a8863f0eb44824139884a181c3218ab3154204e4539419f81121bfc04884d705f6190c0cf80cb0417062449d40cb896a0554065419f8192109430384d705f6190c05e8189127e24cc09cc59b0bfa38b2072c6ff02720fb451286ff01c904e604486ff09ae039409c819f096a055451086430195080e512819f8ade28e209cc6ff01220406261805b120e28d450f8a3d094a0ecc22c85fd050e136c4d7872b0ab63daa072c0910aed032e2698f3d024611a41f584451d922d3c154854b072502f60c489108113022473380731e6203b4072805b019602f451b810102761a64099819e82030404065808901ca399c79880bd08b2062c09c8aa88203032c05e88d281cb02f404482b901670d5c17b81551e6212fc28582dd01ee05a40ef82bd0bbe1fe405940cb817a022406580e5011202f4065813b1e6203b4080805b08a206fe26184a1078e059e10584da82030f9c22884c309420ae41e384db0e521c1417b81551e6212fc7658e670a160b7407680f702d210140ef85e5057a16f43d187eb016503963688f3e8197128405e8089057212f406580e5084a15bc79e813304062a4442188b514022a841548a730bd60b141da8e3304420a1c26d80ed107903960658089017a04ec3748f6906ae016c2508f3101da0394080872909b619e41da8aeb1ec22a82080c7051fc5039625088b51ec23f8c46c87050cf23f22065c089017a12f40728f3d1f8a04cc154805b1c66059c07680730316227444f80cb1159039604480bd0276039402d810101da3cc2080c10105c6155a080c2b9109612841488fe31eda0bf2072c357011102f605e80e501120244098803f037d02f60728089017a016c09880911e623b2c73380ed01ee01fc2048515008212845578a9d063e2a82072c089012202f40808a3705f6016c15c84d71e62399c44380ed00e603940cfca0f01962a12080c0890262067c3b884a105f602f402d86e901220ae426b8f311cce221c076807301ca27e450581011411067e0cf82fb011202f402d813101220ae426b8f311cce221c076807301ca032c54384a1150629fc18fc31f04173b447f1419f85f6022405e805b02621ba404882b909ae3cc4733888701da01cc0728a390942114451a8a2f143e04061d384db0e521a94376819f0f2d032e0ea82bf0506032c41187970d8a17943478b0d0f4502f640687cd017a1224249811f02320c5407081010039057e2f5815e8407293c2b78a62837f19c45774089837e11bc0df8089124a080c2cb820b01fa061c2cb856f11aa016c1c584c308060e9c11488aa871708a4454420b837e165c07e8089124a06fc101859709b22dd41c54203837e080c2cb856f1275080e10181bf011224942cb892d01fa016c05084250c0e1144239830f041618f45eb4203811206fc05084d71f8a080c46a86ef00620f0c03b8b751799080e0df85970906022449281bf1f8a17cc2cb8b75040514e603d8221050e260a0dfc1bf0a7206243398699955215bc57746738a7206240df8089124a19c6261842515b22aa45078f6907da2bcc09589e68a7324dc0dfc089124a06fc0c486730a721a642b786e914222b6c57389d5074e19c43948f6909b51a662b782b914c5100e22884028a7314e4228856f0dd2219439484db0d320efc1d383ed15d51a6656b83b307da2b7a339c2b9153a280452789d510862a8433883a70e522a4426d41bf811224940df856f12761144260c485125a24141f687b7127d11ce2fe8910837f022449286ff037e04cc49d847309820ae44868451097724b4482891d1266241c1d384db0e661a8442d41bf8112249437f84850572243422f81be86ef130c0dfc92d120a244448e8933120e0a0c1d383771045022640181bf0312061c04484bb09b222cc2b7845911a913660c384510dae235225dc4bb01123d842cb44bb8112165c16883fb011206fc2cb838b830e15bc10188d4837f06fc2b785f31ec206fc2b7893b037e0e2c241c2f109030a64565438b837e0224101420b898621e43c086f3079617ac14385fd1d19080e168838b0f6906fe044859682bf0a1c77640898112082c2b781bf0dfe016c7b080fd0192015c0af860715de2a145708af313ce17f42cd878682bf117c374815f1422142457c8a8713d61bac2f582031f1d057e241848113c22a0c142815e890708a454544818766100e26d88650e5106fe37f8a370ade1bfc02d81bf147208a450f420b8112100c10541bf8dfe0bc40df44038dfe016c15c84bb1ec20b4448280c91e2a03f402b83ad926624fc47e89110b360e660ce81b1197d082e37f890681131bfc1058189011108a611082870bdd057e11085ee8113016c163808907aa161c1cc8473026610040908491117a2074039808d063608a407580ed1ec6057c3398707155231dc55743998112016c51282c7155229cc50080f305ce08840ea8399155e3cf41548b490bca2a44143898d09021aac23f86fd0f4d0e6611089cb050a17ba044c05b011211cc7a081330926029c512884315422aa45598aaf076603cc2cd845107ce136c31787290e9a19c438285b7135a100c2ba80730d35022602d82c7029a28941cc8f3f1e7a029c16f8843154229cc5598a01076608842cd81d501110e665128843058e05345508aa914e6) (ReplayFast.packedGroup 6 0xb4431e84b7060e18d433a816501462542060c463078a130c74480be80cb022404d8019096e0b4406082b91e2a267c329895080330194507801901e201943c9401983c6026c73380731e6203b473980651412006450141e381e205f4032890483c30ab44ee412b85263d7a078c0f100cb04ac0c080650112265a095c12b11a60196044806503d5059e25084c302cd01960f1818103c2022415c89691e6203b40328950840f1a9c4b141e38256230c0f0812b0572229c79880ed00ca22620f0c1e10112060434141e182560224358888882833d746b4412b873a026c04482b905a204ac7b0863d07f60c1c7a9820702ca05040be819f814623f20a0c20f131504ae0d9812b028205f449f4141825605f4095814101360b440cf81e31221067e49b85eb11fa067c7528f8e828304ac15c81408257026c04482b9041639cc7988e6712d203b4039898b03c2265436e812a8417022415c820b12d1083e47589970a7225c2105c8eb132e25444c280f300c9081e0a18f308257128c2bc83bf0256136c39486ed0e0a0dcc23e87b31295078e14c8dab05d6241a0b2c969028305f4486409b82ca28040a08165013602247818f311cce03b403981e303d505060b281410136022415c8a491e063cc454c80ed03d626fc032c5eb0526157c032823e840b17ac14382a683c70064554419f858a06740cf41e1930a006625183b9063a11740f0872909b611ec23c801883c31bb438287ce83bf112c0d641b59c6e1c7a0d6c2e11e4505960d6808902c906b60d9809a834f0a4c4d0419f850a3b9a0b2c1830ced05060a0819f0d4602240b2419f8112060c0b2c67702833ccc04d413982361592084c2e916c202fa078c08912b5030604480c081cf131437840e5898a15ca060c2b912d1026e044809b123a05f44be409b83061882048c11102ae039a044c09b01120394048824501e10246048809b0062030404440f18ade1c22072c0890122026c46a856f018305942cb409b81123c0c06082f10722026c7818088813703940c3809b012222dc2618905127e24cc496845909460c3c2bc877881cb026c0488f89116e130c46588d111b22274065835b0af21164371837281970c3c465409b81123c0c06082f10902026c0488780818302442cb409b8122026c252818704b61bcc22c8456817f0a1c2fe85e88137024412d808902aa0ae426b80c10b2e0bc4168809b11fe0c143158f110f822ca408c80bf0bbe3e1c28a40bf85e2001419280cb0f95026e15c8091084a096c060859705a20bc404485f10bda181c0aa84d701ca01040ba80bf092603c4003809b1e2218ac13940f18bbe0af40f08211041e1e0c2b5855081cb0244212825b0b2e0bc4565814108b2153a065c119023e0b44248827902820f8459a862b10390306212809104b6181c04484b502aa0ae426b80c100b603c42cb82f105a2010407288ff019605d41bd86390e7e3afc0d684910b02078c15e822d0a0e3bf4084813908320df439b8cab1c0610a46f14139896a104c135410989ae0f8439b8c6b198e08dc70840f18182016c12d84250c0e05542cb82f105a20dec06581ad0a2a0394084849101e23dfc71e4109826e135c77d83e10e6e050466382331c21039612d8472819712d40028109064a1f843e540c1896a0bdc065817502e2124406080bf070a1084192832281970bdc12d8155023e04642cb82d10196140c28a81df057a1b6c10e40cb85ee0424192841f02822b2a05ec62f0eb5024604480ff0196024405e8a868123032c048808901ca1bfc09c80bd14fe27e450f845907da18cc545413981ca04e437f805b058e1294261809114022a74512845900f6075455089cb074e067426d8e7503d104e60c480e58986032c0488089065e0ae4496890d12220394251801b08b20bec25d40cb8196024404480ff0272067c5088adb155e0fb437f850915f22134101882f16aa0e320cfc0cb0112062409cc32f022f03fc49d40cb81960ae4072813913ee280416386ff022d04e606580e50dfe04e403d805b059212940a6819f022f016c06580e5094a053412d84250c0e022419782b9096e0b441f680c90202015c78a8116833f088426188151542289414384590bfa0e9c1ad82e703aa136c39387290e561abc37d86b90dda193c62c826708fe18a41b98625036a10bc19984988273016c06580e5094a053412d84250c0e024454e8a2f07da175c22c8adf01922b5c02b838a81cb0244044832f125a247425184590981032e0c482fb0986096c0488089065e0ae4496890d094611642fe837709461f3408989330e3a0e9c5cb86b48123022404880bd9e82100409080b50aca1a52048c0890122039406583ed01fe02f41058aae817b022406580ff0c0e0f541f686ff00b6024405e891d15422804539814d058e075411082e70bfa04e435c8205170104e6252872703e62a5205ec0cb012202f40c486ff00b60a0c11082e30122241441186c5040e11d423b8f4481970ae404486ff00b6135c0cf81390dfe0324065856f05a214245438a1106f627ac02b81a70731032e32180cb155d04e621286070986067c15c80890dfe032402d809109ae04e4168837b00ae069c18f814d094a0b1c08b8a83151626f422c83b30b3620ec26d411784420b9c22c85fd07260e2c50a811713e10e4e17382211416278408bc1d5033a))) (q (ReplayFast.packedGroup 6 0x1c1c7f1403d807a3a04570403d954217444c88205150500660078a89040a2672007c019007e062c007850c803300f401f818b001e00640c187b1111100f6020805b007e062c0078019007a23540c488791e623a0404c80ed117606fc4694041807e062c007878c807f00fc00c80bd01ca029439d85c31e4a0a045ba804081cb061c007817d00b62222020c01903b229bc0c3800f003200f446a815b0de6226445688cb0082234205ec03f0032029405e80e50c7a3a82072c019059a003c0c3815b0de6226439b855b030e003c00c803d11aa116426184a509b61ca4396872b0e0a1d24327878b0b761d9407788d2817b061c007817d1111029601f815b001e165a01fc171019a060401f80a50b2e23ac31e810c814b03340e18f3101da00647408a8f023e00f45548a91149e02940b3813a807f05c40c080cd007e165c379816511d600642b7893b11fa156c22c80e50b2239342f28933017a24447c787590eb61d2438585b901ce166c401890703b2009a05ec56f12761164261801911fa170c7a0890700b6029c2cd80bd0ec903960668597030223ac2b7893b08b2130c47e838f125a136c393872b0d5a193c072891108e6068a072c019019a165c2e1857e807f05c4066803f022e04ea01fc11f02e2074c07284c3084a3cc407680cd00320914547803f1ed203c43d888b700b6136c39386ad03c607b40b38af283db10947b484c3007e136c395864f0bfa059c0d189e683c72a2c41f8a7e81e310947b4818101e1074e2e880e481e3265c078816712d103960c080cd156625f400c8e810f62047c01e8aa91542289454e813b08a2039437b87e282e3003c0b88879116a070e1d0801882e305c40078879116a1cdc79880ed084a09145478f6911a6059c4534171801e045c46a41658a2e21e208fc0990031045e01e801881870764061410d9d420062080c54304f503d6239893a81e30f2c1e0898881d305ec4cb40c185561e22051c0a312b502ee5e2815d18c102e62fe8a7281370cec616805502e1023e28a81728117164432e40898126164416d8e52810317f431240418ab60102021c20312c5003e00c800f0112003c021801901023e340f58a79145615bc06485010c0e2b2402b89d70bfa1e1a040c081001f010c0078019011e07640b1808b059a3e34792849502fa267c4b880bb12d1023e021808f001e026c1e2846302fa02e205dc17d131615641e28463094a0b1c1438221018207b44cd8997096e11a41f580390bca189c3a9875b0d4a1bb4385823d09b603b40ae847b0e22106a01cc4b7083a00e420c40b9801e12943b3820709b61cb43a48e4b12a1026e007817d133d023e231801901163e3417d8043001e129426b856f05e2127c37486071596015c2b580b905020cec047809b078a156426d872b0c9e189c2f28e4d07b2358204dcaeb15162be44f883330abe06c468b408f801e056c08082028117010c00c84d70c8607d402180f509ae190c0078189156615641ec856b1c1902260b181ea808700640d780430103003c0c48a948087135c00c80430b6a0c241574043803206bc007808100860222040c17d02b61882021c00f031212941f688430436020454884db0e521c1454e8aa901e6010a040c00f03120fb410d8843045e00642c484a501fe12dc32d883309b617c439386ad153a2a8404780a70136022c040851502e20ac450e805d04e1026e0e981fa811f3eec1cd4043863a1fd2007c01918f200640078043011e026c3468b751239026e49681eb001e006425183b90d1a241c48e893311fa23ac7c6855f03e60d6c05789110e5619ec146864f03c624343fd8fd7126d023e4908019001e010c047800f07da2472047c01902c60224242892d09460ee441c87330d42241c47e82bf051d010e2c5849b041616d404983d50086347c14480df06be2fba021c58b0936082c049865e808311642fe859f01c9003e00c8c79127e003c0208019011e31e4021823b0472131c4838933015e0432021c019011e08ec63c892c801f023c020809b0032076424a816b18f23e3426b823901e2076424a82ef18fe3c947c684b7004e15d431580431e42003c07480b70176160c1c28ebd09a903c62638937122223f42f5845f1e322fc47c7409b80323c9463c890c8083006463c893f0032023c078823b18f224b44758019011e08ec63c8239090a135c4838933021a029c020809b023e0464138410d8b361f5c35689b711f903c663c8f8d021a23aa047c01918f2023c48e409b87b2037a047c68d0032023c49f801902c6023c06480f10472022426b81650c86026c10781170032023c24281630c461444483409b89460064047848503860064047848502c60224393809b0d5a3d0405389330fae241a107c09b026624ea0d3c19d034d038600680e081cb128c07241ad857e06b2105c2af04c9074615f88b88037006c0e8415782ae0cda0f1c22f061503a607485e2833f055c2c940e1802a03820b2c165031203c454e4165925a03c6380801881371ccc350891d057e06b4488408982c6016a032c3330f7100660328089003205f44ad401980ca026c00c824512090196032817d013603c400c824501120ae4168863d1ea6067c0b240f18136019400c82b905a212dc78a817d048a24342b5824511fa399449f40a3833a2542032c09b00ca006412280890572) (q (ReplayFast.packedGroup 6 0x4ec042846b099e12cc52384ed0c820f72042c00f022e038c00b87630132002c09d856f048a0b640a983a1023a3cc4733879f0862274c07b8085003a040c1f78b190ada17843d185bd01de06ac1e782bd05fe0452081c00f0ade180402485a30205045e07180170ec61744640856d035600940a4800f003e27ba08ac01f086626ca071c0170ec6002c09d856f022e025407b80e3022e002c09d81270229045e00b876300c2002c09d82d9024e05140278e330916113208ac04f0891040e73d810d196205b461040e3803a031c07140ef801e0ca41f189d30ad638246e881eb0686105c6f940958a9a0b6471981610a62198a01ec5590ea9006601e80191b3a249c1a28d90807b156444b401985220a544454017801604ec00b84b30132291c5ec83dc802f002c09d80f1014a045479880f71cce02540248f3e80172a3c0058019007a040c00b8019001619f40774103802e293a077c117114d01ae77d841f09220dfc2754017802e002c00c803d93b20bbc12283110c7e19445e58f1b18fe1c8c0a387fc802f005c01e806b0032002c781867d020501ae01e801700d500f600c803d002e02e4212860701de002c00c867d12f903be212816b09660b745ec8f311cce1fbc31d87dd01ee2dbc613813502da324a00bc03d0016006417984b302a60b747818bd90fde18ec27980170b7a088c786403d81de00f400c800b0cfa3c0c035810392e2039c4cb406b9e06040c102806a820705fc45640ef807a0064005867d12fa3c0c53982051551039e0af8ce3035900f67818019158a03bc4cf80ef007a006456281031e6203b44ad895101ce265a081c00b05e62b14259815305b2076471980ed132e0a442f581030ea61a947a7821f1e41040e22a85eb0eca2542077c03d01de05fc46c40ef807a01ac01e82e505220afc2f5845505fa1b1c32786270eca15644eb406b82fe234a01ecf03155200f42f584551cce3cc407b8ecb00161094035809702860bcc59d8693056e08ac742826c80d7006479880f705ba002c17984b3084a054c3ee84f302d2228c305821304de366c0358e85037a0fdc24e837109be20ac34285a0807b0064005826305e6076459e401980a600f40058b75003101a600789ee8033040c077800b007a0bbc122806906ae0062086c00f13390066007801915e101a60348f30820703bc0058103007903be2e8803c81cf17ac22a8570817b003c509404586462f9a01ec00b01561ec4059400b807a039c79b8a1701ce3cdc01e8045114e09140058f370ba225a452f80bd1489011608680ef084a039c562803d0c0e3cdc7988f0314be291422a85fd05160112086c0e7007a0432077c0e7007a03bc08680e7007a3cdc08bc17f12d1043679b8a4e81df039c79b803d114d039e01e8a8f00a502ae00780a5021a03c2029c00f14c901060078735114900f601e80530081021e2f581de8083003c51d803d0082014e2688f311cce3b2c05580f7010e014c04b40ab807a3cc43078e671d961344131808500a70124047404181560104007803d1e060bec02c82bf045e10940778053007e193475486c70c9e003c5218af080a73cc40768e671e060b7415f822f02a60bd40908f411652014c3688587169238d42f28f4304ea3b7415e827b043e0a0407340ef801e3cc40768f03097e0bec02c82bf045e109441985e51e86077c76e8a89001e0bec02c84bf106617947658e67010a145479880f7012a03b415f822f05ea0f9413f859d043e039e3d78ea880b3003c7e84041807a039c007804100b23cc416e84bf0fba0294178863d0605039e05580e7007901a673382dd097e054c03440e7801e063c7338f310c96190a055c89f007a03c426884b301560b7479887ef17b21e6c3ee87fe8157039c01e80f1001622d2054c45b1609011e00780ab015228ca01fc00f16f900f6023803f01de00f2023c89f007f045c023803d0fde18ec5ec8f031cce3cc4786807301da15d401f817f131626444ad899706b60eac39e8f2a807f232c44e88d31e56129c01f4117807a03c408ac00f021b05fc4ce40f1801e235a023c03d008e227c077c17f12c5011e01e80ef1e6203b4781888905c60afc4cb899f03a217ac36186c903be38fc3568749008e2642077c17f01cf236478188d3052207442f584550d8e193c31385591185011e264859b015a0edc3f487d70b6e082472585b903ae0e7c2aa85190afa011c34381b8808b35b40a38d36807b00f407384bd008a03bc31f815081df003c1228af10ba20062073c00f007a0b745588751010e1dbc45a897d144a02a455980c70192151c5ff40bd815205ba051c221050e09a202dc00f15d100f601e805b059e031c11784251cce3cc476580f7017a18f41d08741034a2dbc09a868117e62f7407381150145039e4fc819d137902f606380bd0c7e03967988143060d02f600780c907be2bec46b8c1d1475016e0638e671e0601cc02d80a50c763c342ba88b512fa2aa454e868107ce129c1d58b17099902960078ab080b7031c264897d144a2aa454e8ab30d0203240a7854707ce129c1ad87d716261afa01ec03d00822a8416784251cce18f43688f8316de1d0409a868113222a0c08a8bdc80830e840078bd9156100f601e8aa1008209145704041848a08bc79880ed05aa003c46b8afb15ba28ec50984a7058a07543f6803f8d22) (ReplayFast.packedGroup 6 0x3fe4c08165146e171c562898108da03fc19d8607143e28d40818a3882cb2604515415f930228e45628a1f07a6181c7534065958a260418e815f143e1b943a9828b08c2156403287fb1472158450b415f8e0a1bb4352831d07762b1425589810962287c51a836f1a3a23042ba8a171f0a17940ae87c880c7018c0bc8165033a057a0eac19d00a505a60bc816883a70c3c03a892c83a32ffc0b68c908387063c07841bf801604ea0dec0a5037a0a4402941bd81e206e60528185151e02220b3c167030a054a0dac13d0491066e1a986cf0e32066a0d6c35b094e0c741d287d0801f003c1b64013801e004a0c7c00f031d0696007864c8347003c4b041a1801e231a0cdc00f08c9064e0078a7c8317003c53b4189801e2bc20c3c00f1535060e00789f48303003c52b417d801e29820bbc00f140d05c600789fe82df003c4d24169801e25320b3c00f138d0596007890282c7003c48f4161801e24a20afc00f1215056e007887682a7003c47c4151801e276a0a6c00f1501051e0078a2c8273003c5194135801e263a095c00f14b5049e0078afa823b003c514406b895a11b41e6838500d5045e08585f50839043e6ce81cb1a15042662b8c69068e317a07bc88911d606144be406780ce035c75d409d813a273a077c4b313f60062074c333075e377a06cc0f70b8e0c52032c3af00c902fe154853c8167003c0f740a9801e24f40c28ab0813302240bc810c812f037473c4095895e1d1a038c2f3048201c2043c00f0026021c04a89810f7e298c51c8af91592047c573409581b2021e0078013001302544c08ac50012181c043809701de260456288510e3e1b1c32786c90e9213443c883a307a60264059857901522bfc56040b394fe02fc55c4099852211cc2f48920812f2b1404b87bf0165025e2688ac50b8e11b43c883d70676045a043c095158a181c4c085c7012e16ac19d8086812f1efc53340958012025c04a8291013205ec07489970f1617bc386829f118903a623689910152262c1e9898508b60ebc6ac40a9858212ac1d4807b0af20d6c1b986f50d421a5c0da4099852223ac172871f0d861b243638e3f0d5e1d2432782e91222026449b85eb0152248204cc1391266043c483809907a601c204cc92d075215e457f8920812f002404a8099012e267c04a817b0131025e14883d702f61eb431d8cdd08da025c0a34099927e18ec66e844f08da24dc2f5893312420ccc04c89070546355a04cc29110461b1c327812b11f90256074890c8113003c49e4009801e004c04c80950012243404480e982f625a2044ca6714c6171c56281630676181c043ca45142e032452a8a5d0bfa166c5284009810e022406c800f002611b40c88087023a03a449988eb125a13240938907001224440848920824f07444b7886081d303a4004817b024d002609c8008824f003c009846d0c0e25c42fe899105461f4c4c240e9824e0744364874902f6264418689848113021c08e808901b324ec0bd899a811303a409a808911d624dc17284550bd623f406c8ce30ec90226044829102f6051e0a689971322262c3c584a90bde0d6c38182a510c504d6483812782f6258a074c1d10d8a1b24382874901d224cc186892081d31e2c074411d933e05ec49f4087801e004c2e38ac502c6181c19d808708da045c08e8ae7159228e408fc30d108a074208ec0c9023a287c5158103146904760e886c90d8e1d24327811d14f20c34541411d8bfa02fc7d18d7e822f2be45678a8b15d6040e2fe87d2810f0afc05980ef15de24ec54380f3010d03be077891101ce24da077c0ef03a2287c1148a3681df1b1436387050c9e1e2c54280bf158502ce57c8a8b15e608a449f40098012017c420409593ee003c00980950b8e2b14059846d142224144fc8229141d02ce19d8a0b1422181c50185e70fa50266007801317b21efc04a40978b0e1f9c40e87c3117902564ad817b1209010608181168033005c005813b1cce00640598b251e7d00660208f31028604dc04a8f0305ba399c259800b0276054c2678a47002e3b2c1bc849d07e20c4c07b846b0f3603bc0bb8381012e38d43d1804d009e3d0c22984490132272c148801902fe250208bc82b0cce369430b8e26820717940d086671c3618746d340ef801604ec02084cf08d61e6c25983dd148d030e3598a02812b002c09d8f311cce3c0c0a28137022e0dd404a85c901de1e8a04ac3750205010679881431e063cc4005813b008216f47868529028a04dc07740419e6203dc00b8e67001604ec0208f3f0da2012404b4041801e399c0398f3101da3b2c00b825705ba04dc321809500c20c8c08e8b6f177601045a440999a5e349c4078d2c8083003c04c80950bca196402080c302fe0bf40cd89588187003c44d80c30d8a1b4a08ec00f12f2038c38741179e1a16f416e84bf002e002c09d8ee909723d0c342837103263f9c2248b6f1d1504561bf86d882070dc4730857a81df3d0c2fc85db067a1122071c00f13fe3d5c5264063801e018a061c00f0d4a1a3c452889b0496225204cc00f1e950256007859d149a0a4c4e34085801e2b3200bc0170ec6002c09d856f05b2054c04281d905de174463f80e3018603bc04c85bf1cb607e404a8243057903be1778153057a101c79840e3802e021439d81471e61026627f85070fbd021600b80990016)))) (q (q (ReplayFast.packedGroup 6 0x61404040518342302c60883471835009e16b8109004e0a5c17a82511e8204840368051025e0312013c1091686009c0f180f0821303c4547809881cb0c7403940e38502038c04c80170b8214ca039c07302122a52042c231064501ce04280731241021607281eb02620bec077808481cb0394084c1eb0fb60212072c0e512422a54039c08503d6061426888c300e61eb456740e59592021400581eb033213441978a950f5a01cc3c7811880f301e408440ad892613b203cc07918c60d0c62d4079869601e2050c1631952326c1a38c9e80f30d4462a403b80763f347df405786563e741944053867e14bc0ca841506ba0caa01dc3311f7e0d141a68d3e802f01a400b807900a5005e16683fb002e00ec009856f01e2015c0c5814d0abe18f41d88607007e15ac1f08e0a80af03c414280a1040206c402b8607007e3412050c2f107860b342ec8139023a116c2fe855f07620ccc31286c106b1005e00b8013013203c203cc017002603c45a1809880eb16ac013406383e607aa00bcc79151e005a01dc1bd019a00ec75080988077294c00b40338786009c2d5818e804f06f4093813500c606bc09381bd026a068c0668063002e059c09381bd026a068c0d280cd00c6005c2c4802703f60fa403a803b03820a746988d2706d6051a013c58905b63b8c01381f903b63aea013c1a50b1200ec01981f10cca009c088829d1882349c69a83ff031101d614e8ba480c7068c066807900c600640b880a100ea02b428d876c80c7068c0728075019a028431e82d11ea601e45cc827300c501e60d1816f02a201e4072815305a218f4139816881cb18f40724171830201e40c140ad815a05c20d1ca8f037218f478b82f1013104d609381bd026a3d840668019015104d67b081b8815b06144824047808e068c056813480eb033403a41778552086203ac7f300ea05da0dec01301e1069e19e8316825f0adc09741a18342303c1a18c1483430d441a58c0882d7077402e81b482c705ac1a8834b1931058627f8f9082b7004c1778abc81c7014c1498068816735c42d78d7280f712c40094079819a006405980cd003201ec071818502a60674162807902c2056c0f4868b054217120b0c6910d12038c0c2815b819a00640a981a702c5038e0f2851b019a006403c81e501c60d8c0508b9880f703340de407580ea068403d815a80eb01e403a8160819707940e980ca83eb0c9c7b3877e83e707cc0fa8e0b0686374a0fac34b068e371a0f9cde31b760d446fa41ef9be637841a88db883373c042764193975a2e545d58ba7030f0ff40cd4147830e051c43f819283db16343be41e38b5601620efc1df13bd02be10389e1015e26ba0efc75f129d048e0918ade8227044c55941dd8916191a0ecc8a10799075e2d28e4c838f30fc0ae8ba2835b109c2148cb282d732a46518343193905963ba89ea814f029c576415f875e0eec4c3414f8a5e1daa091ca2f0b362b5a032c3d309d2019208fc0a715f104660538ac68227151c512410b8576077207fc8a106520cfc3d440ed8cc6291a074c4af16fe39aa073cfab12aa3eb46ce40c388d60022032c0c31e6e019420688d902f224fa032c0c31e6e019446c817f02f2246a032c0c302d62b7c03281ea81b3017402f80dd01b619fc29040659e6e12c475182d700ca18dc2f2857512da00240bd8a9f154e2ab423083e70359002648d80091271030e0c7801311b102e605c89988013029c212801309623c0c23680090216045c5b585f50922107c0118790814f029c49f817b01732bcc567899f024e2b144c080b90226030c1998aea818711541f38a8b147a0a2c2fe84350e2e1adc0e389f081732b14212860709a226042e3817306762bac1998a8b147a17f44e889f103623462053c0a7024e267c73380d91e61029e0a784cb00263cdc7998f3114ce03b456f8af305220afc1f385eb094e2bac720835b0e061c3435e8655054a08f204ac4cf08d6121a032c4b10f49010e00980a708d62b142d5807300ca010c23685c71302032419d809508d6181c05c8a8715ce0c3408f874f14c61a8479b893b05861dca05cc86715060ccc07484e91bf502562d5859b0a120254570828b0bfa17a4073875d14ba1a8425889fb0ee60b0c49940a78b5601cc0218ac5130202d43c78607014e142404a845b16e5029e4c080c90ad635ca04ac59b150501963c78ac500ca010c4c085ab0a8e032405a8607010215ac711408181722aba039c15f010a01cc65d8921058603fc53c8043014e1dcc36186af14f20a2c0898123159217f40e389d680e703fc53c80850086057c0538a03058201cc04a844f05161dcc363864f024602d40408ac880e7280c07f8a7902be021402180c302ca248473380730231059655c80ff14f2057c042804300f604661458258814f02142688173014e05d417a82df05660aa42d586570086057c53c8119049a248416187730d8638fc76184951405046604284d1158216ac08c86570d9a2ae41d48d5e82bf02140328a9482331ddc0424103896213aa07fcac5010902d62ac8e5680cb2e1433480b502321482021c0ff130205ac51a8103084a11ac0988043012a241c51780651455040e4c080ff0b8e040c5158a35145e28e41fc8ac5063a0ccc19d8a39143e181c2ac85fd1bea10f46dd4103930228e451a85c7067628ac1d7833302bd) (q (ReplayFast.packedGroup 6 0x4f40a4805f003a014c0438062826312b46794063824600542b580090a3613d403180a102c20cac0988a0113960674527413199ea33ac0a68ce480c7146c2b58a4b138a2ab473289fc80af13d4050405380d204f40a480ed00a60684034814300be015c267805d015204f40a483d701b63a3c783890909f23cd433188050326081c0d88d4302e635ca029c1a100d2050c02f8057099e02a403f813d0292111424581dd12da0f5c2878183016a00d449f4009816a002401ac06302f6064200ec29700fe01a409e814900a6007430384f5006a0f5c06d856b026205ec07a8d751ada055c6aa41318c0e02040318c2302da32ca01ac01d029204f403484f500a60a5c02f81a1015201fc0a181dd035a159c01a81230ad5018e05980b5139100d63038131006a05ec07a8062806b181c04080b3006904c6303813102f6272a098c8f711de057c2fd401d844e14840a4805d052e04f40d080690286017c02b84cf084a014c03f80ed07ae037406d856b032624242b684450c0a125c00e85451f6606940984193829204f403480ed01b603741eb85210342050c02f8057084a017403f8f350892069c06c81a51e0e13ec7d98131835204c40c981d1022605ec482871b03ce05b46474053852e017402f81a1015201a409e8149028606d426782270a42056407683d701ba15ac02981b91e6a11240d380d9034a3c1c27d8fb3036206a41038953199a35e40f38bae837324242228605092e15140d281b1040e35440ab8d7281db133c0ee856301d906d614b80a9027a05240da40ad891a02b20dac4f50c0e048c2b581910142266a0d8c207019235aa0d6c4ad0f55069642086188347057c0b4899283430624034814900ba017c09e8143034103a60ec80e8834339ac248818b011a2cac03e829c83170f4c2788e6b092212bc07483cd0c5610744504053899e014c63e4189815206240c5807f0195062e03f818b033705fc0bc891c832b25d40c288e0832302cc05a894e831f06144bb418b8152062603f80f6830734fc6a6814d1acd05ae69e81571a7101fe03480ef028612cc71982ab0e96052406e807f02d502a60a18149027a01a40548f050646050c0a4813d00d202a4268817505ee08c478240a989a205d41588f0500be036c20481dd01d501a603480198532004c14b8019015203c2034c069037906060a88d4c8263332463a816d17c2036c663812102a2332c77c8cc480d301a405ec0cd004f009c052406980ea01a400b80bc80d3049c14d80170a3601a40ea855b0ad6332a013c18101e2009c098418181e20bec05440738aba01ca0b9c35300e505c61de807282df0ebc039416988c201ca0b3c3c900e5058e1a8807282bf116c0394157869a01ca0a9c34b00e505461a48072829f0d1c039414d868a01ca0a3c34300e504861aa80728167157c03940a18166028201dc30f007503b623580ec81d30f4c0744037824200da098c2fb003104be3d6801282473374009411f8a4a3ab208bc7bf0025042e0908f8480a712b4267844707d638ec2a5841b1d16000c02940fb869e01ca07cc3c31e5e00c2073c87502f622ca065c87902f622d2062c8b102f621ca061c91b02f225ea05cc97302f2244a059c1ad195a10b470d40a1994637942158df4812f133c0cd408b876201ca03dce930c922c3c20785f710260caa013c0cd004d019675c80b31d7216c42d98d788077032c504401585b6004c03d801507a6037406d803b09ea0cf42678505033e0194276811d03ee076c290406580263e8401dc2db002600541e9807317b201ec01d84e909ba18dc31a858f011611b404b80a11f5601cc2ac8064812f017402f80970bf2042c1fa861081430054009803b09d22f642b58d7681170054009803b09ba036c09f8172807b270c47880f3136100ee009801505b60f4c01e807317b200ea03cc93b02f62a8a028ce17195a379460f895d1c3500f6017812e807318dc276802303fd005600a801317b215ac03d8a4709ea00e416d808b03ea01cc01e855901921f646b983bb024500560098bd90ad601ec52384f500720b6c04581f500e6017402f803d008632ec0ad8079002a055c30381f3010203d404380f90ef602e40a4813f04a62cac05080c300a2124431584ee80a3197c033816d00a1030e0af8955100d02e62b5807300ba07740da817b01cd01e6138884101bd00f6062808b007201e40db801317b22b7c65d807b148e052403984f50ad604e408b80c3158a02e45538a9f007a0c741d28dc0817305ec05c40c5811600e403c81b700262f6403d84eb099e031203cc01300f601e427584cf0072022c16d86390b1e0c9c5ec80c580e613d401dc56b007501e60a280fb00260b6c03d8039011618e42c7832717962f640398a47029213d40628079022e1e145338e690261045e303811f03e503ee0098bd90ad500e6045807b00260b6c3c8846d00be017424884f1025e00e408b841b0be218ac0d580fb10a5022e009819103ae022a09cc0130c7e0c1a09ac3bb00e5047e08f8080814f029c5534131846e0c62097c739029e0caa090c07b0962009a00ec49707e6205c00e411d805a013c48484f51df2133c235811d05a6018406f822701b2184424b81fd0a3a18ac020411d867a13ec3224119866601ca084c66f11a903160f780c506860d1c70440c59b8a0d2c6e8406d81ea) (ReplayFast.packedGroup 6 0x3c735803900be05440ab814d007e0f5c2cc80dd008e15ac6c44047801e055c2b3802301623a4c0828b59180e07ec4828b63026e3c147cb8c9702da10a44ab403f801e00e43c885671b0900de00a8fb28067003c1e9816b1d2603745d44027801e0f4c78480a11a8216b46a1402182a2354200cc1670032232a00dc1511a51003e0de800f017a033402c856f05e200cc02c8607007e026c02d400f813202f4167800f019a0c14176801b00ea070a00dc00f019a002a007c01b03320334063800f00370bbc31f80690e41003e31f863d024e0664023800f01922ffa00cc13502ce236200bc0c311b1004646580110325004e07e80370026006c09484cf08d6139c00b81171016034c63e8fc10056008424b811d0121005e2358129002e111c4848f96802f00dc00984e708d6133c00d8129022e008406d805f1016034c7e0849707e602440708520802704a4013846b00b2006400982ed002e01740ad810d07f5005e013846b00b2005c009c0130155038e2b48025020103466c8811f1b05009e09480ff089204440138117002e01740ad83691de1005e17681170e42005c02c80f11c9226ac07180d0804f04440098026822304a407640ff8252045c405401b81fa252409680fd01de11ac2678037025212c431d862b0c5a13ac1ee818f01fe006c0888f43067a3f0207fc02f01fd04461f9812d01fa11ac00d8afd005204440bf418f83a603f2096c0fd08d6133c09481c701fa00dc31f80fd08d6133c73581b7003612c4342819f00ba017c00e83830222034a00dc01b01fb004c02c80fd0155045e14c801c806f00dc00981170385042e31b81b503da0f7201bc46b0252063a010c12908d60a5c40584490bfe04b4112810b004200da0eac5670305006e094846b052e202c00d8a47031e04b40ea85cf0305075614b880b0b4e060a0dac63b0369074e23384cf0252071e3978f96838311ac0c741b9837200e45f641b983523d841ed41b5896208520d4c3d7002506566ab814f1a8d047631f80ee821b0aac106405989060434093804300b1043608680cd022f0654013410d822e03c204dc09b0232355206cc10d09d205c2068cba51a5603445fa40ad867a13ec27a80dd005a1cc40d5811d044e11ac05680d882e305c40d48def028e38120d4c163029e37720b8cdcf1b6e054c6e1410d82e206a408681571b6d05c66e58e15029e379a0b3c16702e22b7a0d8cd471aae05346b7418982da265a05cc0b9031106be0b48996835b2a7409a8ab281472ab44bd8a9f14e2288c0518a6682670a543a2410d8352373a073c567070a014a052c8f1138a26fc4e189a310fa26c2044c1191381006e00d846b0252039a00dca8f0112006c07881790265006e54780890daa006c086817b014904ce099810c8237041c0d6811b0a4106b614b822516ca0aa410641a982e605346f7405980b203c20d3c15f016a359a0d2c1191bb5060e0c1816b82d6053c0b98d4a832b18f4466419182be00c20c2c1850322306c0a88c14832304840ab8c10830b30646098153183d06060c08c0d1826053c60f4181830230240b98c14830305340ab8c0e82ff00e40148a1a82fb00e4183414384be244209ecb8f172205cc5c9413b82762efc0a78bc48277055c0b98bbc81f3064405980b502f223ea061c0c302fe03e2095c19502fe05e448a40bb887602ea07cc18511d103d61eb856a818b03144414033806603c203bc077199203d46628151198e055c665850f19a5028601780a081eb0cf403b8cc90a82152c665861319a10286330832a80ef052403b8ccb0142330c0a78cc508760c8205dceff04f502860a48cc100ee332c2d2861b199d01de77c8cc500ee028466381470cda330a050c0bb00ef15ac05080f500ee15aa07acef9198a331c0a38cc30b4a333c76d8c2b023e330412a823508d205f408c812a817713a466940a18b9e334a04ac0e51ba9002e259800b12da04ea033c1c703922d8a02bc46b010d00e600e8069012a01dc00e8069027a2e1414c81490f3a019c00e814900d2015c3ce84f500ee15ac14d8143027a028401c8af9017605bc57340518302356a01cc56b09ea02842578b8501f239241e1858105a22f2c27880391e861684028816915dd02ee1e98d5a80af0524034801d00ee1e7409e8b850532015c033c0b5016606944f4405780d2007405d805d00ee15ac0a189d9027a2e1414c814900ae069c0338cb318e203d406e80db17a6308c0ae816d11c903d60ee8e0b00a603ec6e940678ad627645c280f515f2266c56d8135139a273c0338ca902da306a0d3ce1b18da03d44cd815d117e035c5e740bb803a01dc0348149017506960af8191016a02cc2fd89ba817718fc5ef4077803a050c03489d9027a2e1414c81490c82336c2788e4907a202740c784f5034a13b43ce849100a606bc5ba86510f7a161477285cb0176235438a8077171902ee050815f016620a405d88ec834b12c403441a182be322a0c7c96d01cf122c33189091f8102a605488da817302e40738884817305e40c740118022061405c419d98b605745e04193817205fc46f4189922e238c0bf8874817702ec0a7807f904a2efa031c063016601fc054c86b02fe23c203fc17902f6223a031c0b300c621ea00ec01d0311018e4a2818511b500d605a803511f5014e0178131065100760d080a900fe))) (q (q (ReplayFast.packedGroup 6 0x23a046c10d01ea008c01c804500e600a4016802b0026063c03d852d01160234044815d178a0ff4047c99702f2224a046c1c919f9022601c802b031e00a413e810d01ea008c044408b84fa31545de8ce11a1e05740e48089833202a203dc0390056063c014827d002600b40228073021a03d4011807b0276187c6308ce902ba073c054886b037203e203dcdb51bca318c5e383fd02ba23d4146890e80c3043407a802300c101e66c18d8f1b22061c626407588e23282039c10d01ea008c07883eb10221da2022c10d01ea008c02288110815011621c811f021a03d40118073005e00e403a8ceb19ae004c006832300c2011404f808f009a31ec65c807782da073403b407580ea0c6c08680f5004601cc01c80d11b1e00bc006832300c2048404f808f180601346c68c9502da342408a81cb176e033c43d4075823e043407a802300e600bc03a8013001a0c8c030809f011e30540268ca302da345c0e4807784ba250a03ac61f023e043407a802300e600bc6f2833f0c3637aa039c02f082d014e224853f021a1812028c05302420142029c05302a203ec6da405380a63702006c005001a0182035c14f029a3872029c14d1bb5014601f815702e636c2023c16f0116236201ac05b02b2393a010c0690269006e06580f6800306cc023805d0046043419d807300421654000801b00d602ba00dc01b008e00e403980d700ba008c086833b000206140108595006a014c028806b8baa3ba40c14051939601440dd8395153d014e0f08daa806b00842ca807301ae085c01a805f0356146c27d8e7d05e62c7201ac01b008e01cc02e8023021a0cec00080210b2a12240c1803900be0174774807b0baa019404980830ef6041c5b282cb1565006e00080210b2a00e403980d700ba008c086833b0912124402f8087030614d400d807b0126020c046877b020e2cac5b28387024a05dc34e401b8072008c08680870002017419d848900a600842ca803900e6035c10b8023021a021c000805d0126020c08d8078800300842ca803900e6035c0238023021a017c02e8117006a02c477486e10a6a020c13b806b000214b406a8217003620a451280771a59006e086801b00ee020403a81c91a0901de069895502f604ca00dc10d0676006c6954035808e0174011810d067600d4044407582be271201ac03502a203ec69c40359a92053469d40218046043402380bd006a1d5c02e833b1ad600846af4035808e0174011810d067602b401c807301ae011c05e805d0046043419d80d300be038400a8139019239747238731006a0bcc12086a9065601d40c68087016500d62a4801f006a059403b8e1a80e7048c03940b395422abc4e5815f023202cc6f24073808e037c03980b700ba008c086833b019215ac05680af8a12057c6b380b510d902b605680af1c02055c6ef40af8242054c6f440ad9c2e37c40a88e0680e7048c03940798c0e3a6a03bc6071b2e04840a88fa680eb00fc0d1815f02d201e2039c05d00be01d403b405180e601446b340778046124402f805d00ee0e14098407780ba00e402f80770ef6041c00a82d70f3101de0238023021a00e40438077035a005428d856b014b06ec0524077807204e203ac0e9070a062a029c07b0305011e0d4856b0072008c03a830701ba017c2cc81a9018e0174086833b01a6124c24484910306159c195807b00a6039c0828e5d010e04dc30c811303a225f2011c03900be01740de8023020606a42cc80dd1d1e0cec76c833d09f202b479f84fb006e007c19580471e1206a419e8037163601dc01380af1ae5009e0b9802680ef2fec0b98bf6808f07ec0ef89a70e3604f2019c0370679008e0e18193019a017c0de81c3008e069c06e8105035200cc01c81d71a5a021c2b581831ace008c74981fb00ee05040e789a2838706f42b3818300b2069e01981bd0386159c044cd4b1ab2051c69e403f807e36fc6d981531b9100fe01f8dd9029e37fa01fc14702c63792019c1bd006605440a6803f0386159c69d403f837a00fc2b381a9038100fe06e805f035200cc0ab803f037a04140c98047034e075c043808902be0a4c52541d781e200e403d81c18ad6060a0d3c1a90072049c0ad8117019235cc0d385088113033404489c4808f074c1f58137026100ce01f81bd008e016406e803900be060c6a6856700463a4c195803301e207ec03b852f00f6073c2088d52801f0704007410b8216003a0dac1b5001d02b6056800e81b3036400740e781ce003a02bc057001d002e005800e83a73e5c00741318262003a029c053001d03be077800e81db03b4007418b8316003a074c0e9001d025e04b800e838f1f1400741038206003a0e1c791001d01ae035800e837b39ac00741b78dce003a0cfc79b001d0666243800e832725fc007418f8f42003a0bfc443001d059e5da800e826b291c007412d97b2003a094cac5001d049e206800e823b3c1400741179e16003a088cbed001d0436267800e8203137c00740ff89ba003a07ec46d001d03d6235800e81e312b400740e18c76003a069c4d1001d033631f800e818f0f4c00740c387a2003a05ec4f1001d02ae277800e814313b4007409b89d2003a04cc4e5001d0246271800e80eb138400740698962003a02dc4af001d016607a800e808f003c7358791008e03ec6a440478ace34e201fc0391a52) (ReplayFast.packedGroup 6 0x640118e530075008e08885d3010a047417c851304f5003601b80f5004e030c04d8019029204440df800d017e008a006c2b5004e141c29d80c3012203fc04d814900320034306403b837e008e01d802317ad00f607a8027018600640df812d0076059a01bc0270186006407a81bf013900ce0a48111037e00cc303402981a63ed4042811c804f03d400c8149022206fc03480e101560096069801a8033000c00380e11ac900560018d648013071c0df4005800600140048018800f03d407e801502920094003811f004e044438980290102059414a8d268053047c6a240278ad6001e012814901fa03d402e814500be00a421c8567067e0d044508ead1e3e095427d8609010e009c0e2801f000e299c4dd89e913ca08a447d40079e3e000c088803d0102001c638402981ea005400184f50031009601b8149002a03f407a800300523ab4012402989fa13ec01b80290292005400180fd01ea0ce401f85670a5617542d4816100e100fe0018018806f0524014813f01c601a40708630805315ac0a4802907f60bb40ad82ab00ba04fc1064029829200a401ac0fd005e228419f8567087203d40a283411e3e0954043802714ce2a7c48d80a7155a03cc08c88268053052400a80f50006009609f80bb003100560a48003063600540128389010620743ca8f9901fa03d402e8145027e035c290811d01d62cac03e82ab05620adc013808706022d4409780a2804b03d427a8163028e353401480f509ea051c09f8c890292045c0a280fd01ea009427f84fb0a46149c01a8037029215ac09f80f509ee03040da4037947e1eec53d82910bd6364a01ac25b0a5a182401a4025829204fc2b4802501c6150c53f8035806a098412e8d18806b3654684402981ea03f400a84f5028e0d941b380e5179204fc06b8ca5023a062460b401581ea13d400a856b0013058c00440158b0e005407a802909ea058c0a38df6805300540a380f518e6355a013c0350052000c01381711e12019201ac003006900a60018029006b047c032802f065a16ac72e40298006009c03280290b6634fc0a38f091a9900a6013800300ca3c2400240278b5615aa004c1471a99001e633815318d5001601a800380520164000809b1aee031c00283270352000c00a8037007d000e00180071e120652003c09b1e1205aa001c003000e00242d6809b1a8605cc58d4007800635ec04d80d9004e2c6a002c0030352397400380590012001427d80411c4a38ac71080430ec20cf46ea8df701b601ac612839701ea04fc19a8cb48083000c0d48e5d000e016400484fb1af61d8401fc33d032900266bb85ad1b01001e0d484fb018e026c19e8567038100160d484fb018e15ac002809b067a0752002c007000a0244000400789f613fc0868602800b13fc27d80a101ea180a001c00501ba031c000802901ea0c9c19484ff09fa001c1fb8002800b016409380c703522b7c06e80010136036c01480f5028a017c09f805d014e09f40cb80090129000e07f8091000a000c1b08f64805303f40004015802a04fc014401581c20052011c1bf0066008a006c5dd001a358a019c1290035006669d8d3f02a634e200ac537006600542b580290032026c01acd5b1a76053c6a4402d8056005c0d24015805203d401481451e6200b4014809b002a033431580fd00be0524794825500ae06b40524033806600a40808099006a055408e817500aa1e0c17b806f086d00d606680ef003500a601a856b006a000429b83dd005100d629b85cd0b9200a601480218662008427a4017816a005a016c5c90ad500a6028803e804701b4084401380420cc407a805b00260fac40981d3005205fa009c0f500420cc42b580130305006e011801a805704ac0624029821a027c21f8034802703d4017832d067e047c0098021066215b418b80408047066c07b40218052008c0104029808a01cc01c80f500960124027804d1e7e004c01480530302328c6f2816d035d00a62a98181005200ac0b98c9900ee343a015cca11a2a01d40b681cd128500a66c181731b1d008e02280730072043407a8023084a0184014802d0056004c0c7814b00ce01fc03d807919aa061c66c407f989a312c6288ef902e6314a03cc27d084a01ec2a980790846110403f8d870c26362a03fc553030e2ee4087815d10d6033c7248c0480f709f403d84411b06363c0468d9080f701ec6c18ef91b1101ee03d8ef90a1e025a03dc27d1b3a0ff45b1893680cf03d401c80610056052c0c7802904fa004c016804500e60434011842500f6108c2208ef90116024c03f808900ce346c0e488ef11ea097c1fe8e1a80cf019c047815d07fa2f3a044c1870112057430a8bd08113073c47a80e511e606dc05a88fa80ff09f405481cf0c3e344403f80891b9902a613e8dd3033a050c68940938152073c056817318ba024c61c40ad98de30f4049c25f012502a66388c3f04be0724049c88d128605e4477408b84fa024c0458c2f186a05cc619408b9a3605740454093973e2e840b98b9a8117024c0548ce50116339a054c17307fa33e412f890e812733d467b808b839a022612f88ee80f700e4015818f005209f4009802d008a01cc08680f5004601ec296808b011233a4618808d87fa02e40dc856a8113043407a8023007201cc0158013031e01ec296808d187607240448c6102d2)) (q (ReplayFast.packedGroup 4 0x642004c0230002003400180130062001c0af8d58800700e400c8007000635646ad861f1a55001609b8004800f04fc00340058042001c00080050046003400483dd002600c40df8019002d00260038001000a03b40118031001200342b58014800f000400280070046003407a809b01de00c427a856b00350006006802300010016011800d0052000600080f5029215ac27a80350009001e007800701a63ed2003c023000e002a00dc023001a005601680470055003e00780078002001c00a400f801e008c005c00b0035003e011800d003a003c094811d0f7a15ac1238607091e007c4de4023819a05f200cc00d0ad5005e0008017005604640af8de4802302d44984003801a000c1ee400d801a006401180c30162004400c802318e6173c0d84023802213d400c80030022008c01380308047008c0088019000606fc013802b02be04640318de4804f00e408840238252004430381830032000c017851f0341006600680e10179004607a810d033d003607a802709ea03f4061856701fe026c00c8149022200c409f81bf001a05d400880b90056039408c8dbc801b006407a803305520ac401e80f5004e13d4048809b0292051400c80fd001a008c2e58743021616142fc85510cd6093a011c2a9007a00dc07a80270186026c0a48111027e) (ReplayFast.packedGroup 2 0x10746000a000c0070206008c000810d037e0092001c0190002001c011800d0006004c0188009000a057c6b34005800e0064006801309ea060c1bf8001037e008c01880050016310c6a58bab023200340ae80108017003400980010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23952 : (runProg 6 (evenMask 217) (s23952,get4 s23952 0) p23952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h68 h76 h80 h84 h88 h100 h103 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23952 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4512 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R (R Z5463 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2157,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2157,Z2157⟩,⟨Z3045,Z7799,Z3045,Z3045⟩⟩,⟨⟨Z276,Z4775,Z276,Z276⟩,⟨Z1413,(R Z5682 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z7317,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3495⟩,⟨⟨(R u76 Z496 76),Z5096,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6114,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3691⟩,⟨⟨(R u16 Z786 16),(R Z5271 u100 100),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1966,Z6623,Z1966,Z1966⟩,⟨(R u126 Z2768 126),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4558 u100 100) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1255 29),Z5536,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z7159,Z2187,Z2187⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7836 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z297,(R Z4828 u100 100),Z297,Z297⟩,⟨(R u29 Z1474 29),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z7363,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3543⟩,⟨⟨(R u76 Z544 76),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1735,Z6258,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z7628,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩,⟨⟨Z907,(R Z5314 u84 84),Z907,Z907⟩,⟨Z2003,Z6953,Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),Z7716,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4620 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1335,(R Z5590 u103 103),Z1335,Z1335⟩,⟨Z2235,(R (R Z7227 u24 24) u88 88),Z2235,Z2235⟩,Z3310⟩,⟨⟨Z343,(R Z4864 u100 100),Z343,Z343⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z7501 u24 24) u88 88),Z2382,Z2382⟩,Z3613⟩,⟨⟨(R u76 Z601 76),(R Z5195 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1817 u103 103),Z6426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩,⟨⟨(R Z984 u84 84),(R (R Z5365 u84 84) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2045,Z6995,Z2045,Z2045⟩,⟨Z2869,Z7742,Z2869,Z2869⟩,Z4236⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),(R (R Z4707 u63 63) u127 127),(R (R (R u68 Z190 68) u84 84) u100 100),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1370,Z5638,Z1370,Z1370⟩,⟨(R u60 Z2256 60),Z7258,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3376⟩,⟨⟨(R u1 Z408 1),(R Z5065 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1554 29),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z7522,Z2469,Z2469⟩,Z3649⟩,⟨⟨(R Z718 u80 80),Z5230,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1920 u103 103),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2651,(R (R Z7664 u24 24) u88 88),Z2651,Z2651⟩,Z3868⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z7083 u24 24) u88 88),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u113 Z2934 113),Z7773,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4522 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1171 u24 24),(R (R Z5480 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2162,Z7128,Z2162,Z2162⟩,⟨(R Z3049 u124 124),Z7805,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z284,(R (R Z4783 u63 63) u127 127),Z284,Z284⟩,⟨Z1418,(R (R Z5701 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u109 Z2313 109),(R (R Z7334 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3510⟩,⟨⟨(R u76 Z500 76),(R Z5117 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6134,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z7579,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3712⟩,⟨⟨(R u16 Z793 16),Z5281,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1973,(R Z6711 u64 64),Z1973,Z1973⟩,⟨(R u126 Z2775 126),Z7691,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4146⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4568 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1292 93),(R Z5546 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z7174,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7841 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z308,Z4840,Z308,Z308⟩,⟨(R u93 Z1484 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z7371,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3568⟩,⟨⟨(R u76 Z548 76),Z5160,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1760 u100 100),Z6286,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2553 113),(R (R Z7634 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3759⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5326 u63 63) u84 84) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2033,(R (R Z6973 u24 24) u88 88),Z2033,Z2033⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7722 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4202⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4636 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1348,Z5599,Z1348,Z1348⟩,⟨Z2239,(R (R Z7236 u24 24) u88 88),Z2239,Z2239⟩,Z3320⟩,⟨⟨(R Z351 u103 103),Z4872,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1508 29),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2393 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3617⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R (R Z5200 u84 84) u103 103),(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨Z1823,(R (R Z6454 u24 24) u88 88),Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3829⟩,⟨⟨Z991,(R Z5369 u84 84),Z991,Z991⟩,⟨Z2049,Z7004,Z2049,Z2049⟩,⟨Z2877,Z7748,Z2877,Z2877⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4720 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,(R Z5653 u100 100),Z1383,Z1383⟩,⟨(R u76 Z2272 76),Z7266,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3386⟩,⟨⟨(R u65 Z452 65),Z5069,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1565 29),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2478,Z7532,Z2478,Z2478⟩,Z3656⟩,⟨⟨Z722,(R (R Z5246 u63 63) u127 127),Z722,Z722⟩,⟨Z1940,Z6538,Z1940,Z1940⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7668 u24 24) u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z3984⟩,⟨⟨(R Z1116 u24 24),(R Z5404 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2089 45),Z7088,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2961 60),Z7778,(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,(R (R Z5498 u63 63) u127 127),Z1190,Z1190⟩,⟨Z2176,Z7137,Z2176,Z2176⟩,⟨(R u60 Z3056 60),Z7815,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z288,(R (R Z4789 u84 84) u100 100),Z288,Z288⟩,⟨(R u60 Z1426 60),(R Z5710 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),(R (R Z7339 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3530⟩,⟨⟨Z510,(R (R Z5137 u63 63) u127 127),Z510,Z510⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6154,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z7590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1983,Z6894,Z1983,Z1983⟩,⟨(R u126 Z2780 126),Z7699,(R u126 Z2780 126),(R u126 Z2780 126)⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4591 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1309,(R Z5560 u103 103),Z1309,Z1309⟩,⟨Z2211,Z7206,Z2211,Z2211⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z322,(R Z4851 u103 103),Z322,Z322⟩,⟨(R u93 Z1489 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7384,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3574⟩,⟨⟨Z556,(R Z5168 u103 103),Z556,Z556⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z7638 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩,⟨⟨Z941,(R Z5341 u84 84),Z941,Z941⟩,⟨Z2037,(R (R Z6979 u24 24) u88 88),Z2037,Z2037⟩,⟨Z2846,Z7733,Z2846,Z2846⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R Z5608 u100 100),Z1355,Z1355⟩,⟨Z2243,Z7241,Z2243,Z2243⟩,Z3335⟩,⟨⟨Z357,(R (R (R Z4882 u63 63) u103 103) u127 127),Z357,Z357⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5790 u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2412 109),(R (R Z7510 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1830,(R (R Z6470 u24 24) u88 88),Z1830,Z1830⟩,⟨Z2626,(R (R Z7656 u24 24) u88 88),Z2626,Z2626⟩,Z3854⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R (R Z5375 u84 84) u100 100),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨Z2070,Z7020,Z2070,Z2070⟩,⟨Z2887,Z7756,Z2887,Z2887⟩,(R (R (R Z4310 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z244,Z4759,Z244,Z244⟩,⟨Z1393,Z5659,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z7281,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3452⟩,⟨⟨Z476,(R Z5077 u84 84),Z476,Z476⟩,⟨(R u93 Z1582 93),(R (R Z5846 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2486 u80 80),Z7536,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3675⟩,⟨⟨(R Z771 u80 80),(R (R Z5257 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1947,Z6574,Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4019 u103 103)⟩,⟨⟨Z1127,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z7093,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2989 126),Z7783,(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4551 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),(R Z5524 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2183,Z7145,Z2183,Z2183⟩,⟨(R u60 Z3066 60),Z7820,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z293,(R (R (R Z4798 u63 63) u84 84) u127 127),Z293,Z293⟩,⟨(R u76 Z1445 76),Z5718,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2324 109),Z7353,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3536⟩,⟨⟨(R u76 Z539 76),Z5143,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6186 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z7603,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5299,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1998,(R (R Z6947 u24 24) u88 88),Z1998,Z1998⟩,⟨Z2794,Z7706,Z2794,Z2794⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,(R (R Z5576 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2220,Z7217,Z2220,Z2220⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z331,(R (R Z4860 u100 100) u103 103),Z331,Z331⟩,⟨(R u93 Z1494 93),(R (R (R Z5760 u63 63) u100 100) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z7492,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3589⟩,⟨⟨(R u76 Z594 76),Z5179,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6410,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7643 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩,⟨⟨Z960,(R Z5358 u84 84),Z960,Z960⟩,⟨Z2041,Z6985,Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),Z7738,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4691 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R (R Z5624 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u60 Z2248 60),Z7250,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3361⟩,⟨⟨Z383,(R (R Z4900 u63 63) u127 127),Z383,Z383⟩,⟨(R u93 Z1534 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z7515,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5217,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1843 u4 4),(R (R Z6482 u24 24) u88 88),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u60 Z2645 60),(R (R Z7660 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3862⟩,⟨⟨(R u93 Z1070 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2077 u100 100) u103 103),Z7039,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2891 u88 88),Z7769,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z4328⟩⟩,⟨⟨⟨Z263,(R (R Z4767 u63 63) u127 127),Z263,Z263⟩,⟨Z1409,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z7310,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3463⟩,⟨⟨(R u76 Z488 76),(R Z5083 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1604 u127 127),(R (R Z5859 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),Z7555,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3682⟩,⟨⟨(R u16 Z779 16),Z5263,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1954,Z6594,Z1954,Z1954⟩,⟨Z2750,(R (R Z7678 u24 24) u88 88),Z2750,Z2750⟩,(R (R Z4047 u63 63) u127 127)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5453 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2136,(R (R Z7111 u24 24) u88 88),Z2136,Z2136⟩,⟨(R Z2996 u124 124),Z7792,(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4514 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1167,Z1167⟩,⟨Z2158,Z7119,Z2158,Z2158⟩,⟨(R (R Z3046 u124 124) u127 127),Z7801,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z277,(R Z4776 u103 103),Z277,Z277⟩,⟨Z1414,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2309 45),Z7318,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3501⟩,⟨⟨(R u76 Z497 76),Z5097,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1655 u80 80),Z6118,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3707⟩,⟨⟨(R u16 Z787 16),(R Z5273 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1969,Z6630,Z1969,Z1969⟩,⟨(R u126 Z2769 126),Z7688,(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4559 u100 100) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1261 29),Z5538,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2188,Z7161,Z2188,Z2188⟩,⟨(R (R u60 Z3075 60) u64 64),Z7838,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z298,(R Z4830 u103 103),Z298,Z298⟩,⟨(R u29 Z1477 29),Z5732,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z7364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3563⟩,⟨⟨(R u76 Z545 76),(R Z5157 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1736,Z6262,Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R Z7629 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3738⟩,⟨⟨Z926,(R Z5316 u84 84),Z926,Z926⟩,⟨Z2030,Z6965,Z2030,Z2030⟩,⟨(R Z2835 u127 127),Z7719,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4627 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨Z2236,(R (R Z7231 u24 24) u88 88),Z2236,Z2236⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1503 29),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R Z7502 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z5196 u84 84),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1819,Z6434,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3826⟩,⟨⟨(R Z985 u84 84),(R Z5366 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2046,(R Z7000 u64 64),Z2046,Z2046⟩,⟨Z2871,Z7743,Z2871,Z2871⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4708 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R (R Z5642 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 Z2259 60),Z7259,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3382⟩,⟨⟨(R u65 Z434 65),Z5066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),(R Z5823 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2472,Z7524,Z2472,Z2472⟩,Z3652⟩,⟨⟨(R Z719 u80 80),(R (R Z5234 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1924,(R (R (R Z6491 u24 24) u64 64) u88 88),Z1924,Z1924⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7665 u24 24) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3875⟩,⟨⟨Z1091,(R Z5398 u84 84),Z1091,Z1091⟩,⟨(R Z2082 u100 100),Z7084,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u113 Z2939 113),Z7774,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4524 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2164,Z7129,Z2164,Z2164⟩,⟨(R (R Z3050 u124 124) u127 127),Z7806,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z285,(R Z4786 u84 84),Z285,Z285⟩,⟨(R u60 Z1420 60),(R (R Z5704 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R (R Z7336 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3512⟩,⟨⟨(R u76 Z501 76),Z5122,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z7581,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3713⟩,⟨⟨(R u16 Z797 16),(R (R Z5284 u63 63) u127 127),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1974,Z6887,Z1974,Z1974⟩,⟨Z2776,Z7695,Z2776,Z2776⟩,Z4148⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4576 u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1293 93),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,(R (R Z7203 u24 24) u88 88),Z2199,Z2199⟩,⟨(R u126 Z3195 126),(R Z7842 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z309,(R Z4841 u103 103),Z309,Z309⟩,⟨(R u93 Z1485 93),Z5738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z7375,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3569⟩,⟨⟨Z550,Z5161,Z550,Z550⟩,⟨(R Z1761 u100 100),(R (R Z6354 u24 24) u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z7635 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3760⟩,⟨⟨(R Z933 u84 84),(R (R Z5330 u84 84) u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2034,(R (R Z6975 u24 24) u88 88),Z2034,Z2034⟩,⟨Z2840,Z7730,Z2840,Z2840⟩,Z4210⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4646 u63 63) u103 103) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1349,Z5602,Z1349,Z1349⟩,⟨Z2240,Z7238,Z2240,Z2240⟩,Z3323⟩,⟨⟨(R Z352 u103 103),(R (R Z4875 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1527 93),(R Z5779 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5201 u84 84),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1824,(R (R Z6458 u24 24) u88 88),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3830⟩,⟨⟨Z993,(R (R (R Z5372 u63 63) u84 84) u127 127),Z993,Z993⟩,⟨Z2050,(R Z7008 u64 64),Z2050,Z2050⟩,⟨Z2878,Z7749,Z2878,Z2878⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4752 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1384,Z5654,Z1384,Z1384⟩,⟨(R u76 Z2275 76),Z7270,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3413⟩,⟨⟨Z455,(R (R Z5072 u63 63) u127 127),Z455,Z455⟩,⟨(R u29 Z1567 29),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2483 u80 80),Z7533,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3658⟩,⟨⟨Z724,Z5247,Z724,Z724⟩,⟨Z1943,Z6542,Z1943,Z1943⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7669 u24 24) u88 88),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,(R Z3988 u84 84)⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z5407 u63 63) u84 84) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),Z7089,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),Z7779,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4538,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R (R Z5502 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,Z7138,Z2177,Z2177⟩,⟨(R u60 Z3060 60),(R Z7817 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z289,(R Z4792 u84 84),Z289,Z289⟩,⟨(R u60 Z1428 60),(R Z5711 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2319 109),(R (R Z7341 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3531⟩,⟨⟨Z512,Z5139,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z7591,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5292,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1984,Z6895,Z1984,Z1984⟩,⟨Z2783,Z7702,Z2783,Z2783⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4592 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R Z5561 u103 103),Z1322,Z1322⟩,⟨Z2212,Z7208,Z2212,Z2212⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z323,Z4852,Z323,Z323⟩,⟨(R u93 Z1490 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z7386,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩,⟨⟨Z557,(R (R (R Z5171 u63 63) u103 103) u127 127),Z557,Z557⟩,⟨Z1770,Z6395,Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3764⟩,⟨⟨Z942,(R Z5347 u84 84),Z942,Z942⟩,⟨Z2038,(R (R Z6980 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2852,Z7734,Z2852,Z2852⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4655,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R (R Z5609 u100 100) u103 103),Z1356,Z1356⟩,⟨Z2244,Z7242,Z2244,Z2244⟩,Z3337⟩,⟨⟨(R u16 Z362 16),(R (R Z4888 u63 63) u127 127),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1531 93),(R Z5791 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5212 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1832,(R (R Z6474 u24 24) u88 88),Z1832,Z1832⟩,⟨Z2628,(R (R Z7657 u24 24) u88 88),Z2628,Z2628⟩,Z3859⟩,⟨⟨Z1042,(R (R Z5377 u84 84) u100 100),Z1042,Z1042⟩,⟨Z2071,Z7025,Z2071,Z2071⟩,⟨(R Z2888 u88 88),Z7757,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4314⟩⟩,⟨⟨⟨Z247,(R Z4760 u103 103),Z247,Z247⟩,⟨Z1395,(R (R Z5662 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z7307,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨Z478,(R Z5079 u84 84),Z478,Z478⟩,⟨(R u93 Z1590 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2487 u80 80),Z7537,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3677⟩,⟨⟨(R Z772 u80 80),Z5259,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1948,Z6578,Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4035⟩,⟨⟨Z1131,(R Z5433 u100 100),Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R Z7094 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2990 126),Z7784,(R u126 Z2990 126),(R u126 Z2990 126)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4552 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1199 u88 88),Z5526,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2184,Z7146,Z2184,Z2184⟩,⟨(R u60 Z3067 60),Z7821,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z294,Z4808,Z294,Z294⟩,⟨(R u76 Z1451 76),Z5720,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),Z7354,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3538⟩,⟨⟨(R u76 Z541 76),Z5144,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z7612,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3729⟩,⟨⟨Z883,(R (R Z5302 u63 63) u127 127),Z883,Z883⟩,⟨Z1999,Z6949,Z1999,Z1999⟩,⟨Z2797,Z7710,Z2797,Z2797⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4607,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R (R Z5580 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2223,Z7218,Z2223,Z2223⟩,(R u126 Z3304 126)⟩,⟨⟨Z332,(R Z4861 u100 100),Z332,Z332⟩,⟨(R u93 Z1496 93),(R (R Z5762 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7494,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3591⟩,⟨⟨(R u76 Z595 76),(R (R Z5182 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6414,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z7644 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨Z979,(R Z5359 u84 84),Z979,Z979⟩,⟨Z2042,Z6986,Z2042,Z2042⟩,⟨(R (R Z2866 u24 24) u64 64),Z7739,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4692 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z5627 u103 103),Z1360,Z1360⟩,⟨(R u60 Z2250 60),Z7251,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3372⟩,⟨⟨(R u68 Z386 68),(R Z5057 u84 84),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5806 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2456 u64 64),Z7516,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3644⟩,⟨⟨Z671,(R (R Z5221 u63 63) u127 127),Z671,Z671⟩,⟨(R u45 Z1873 45),(R (R Z6486 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2646 60),(R (R Z7661 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3863⟩,⟨⟨(R u93 Z1076 93),(R Z5385 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2078 u100 100) u103 103),Z7054,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u113 Z2921 113),Z7770,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z4768 u84 84),Z267,Z267⟩,⟨Z1410,Z5673,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7311,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3464⟩,⟨⟨(R u76 Z489 76),(R Z5084 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1606,(R (R Z5865 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩,⟨⟨(R u16 Z780 16),Z5264,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1960,Z6595,Z1960,Z1960⟩,⟨Z2753,(R (R (R Z7681 u24 24) u64 64) u88 88),Z2753,Z2753⟩,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R Z1144 u88 88),(R Z5454 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2150,(R (R Z7112 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2999,(R Z7793 u64 64),Z2999,Z2999⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4516 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),Z5475,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2159,Z7121,Z2159,Z2159⟩,⟨(R (R Z3047 u124 124) u127 127),Z7803,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z281,Z4777,Z281,Z281⟩,⟨Z1415,(R (R Z5692 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u45 Z2310 45),(R (R Z7320 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩,⟨⟨(R u76 Z498 76),(R (R Z5101 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6122 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩,⟨⟨(R u16 Z791 16),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1971,Z6694,Z1971,Z1971⟩,⟨(R u126 Z2771 126),Z7689,(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4560 u100 100) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z7162 u64 64),Z2189,Z2189⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7839 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z299,Z4833,Z299,Z299⟩,⟨(R u29 Z1479 29),Z5733,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2333 45),Z7365,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3564⟩,⟨⟨(R u76 Z546 76),Z5158,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1756,Z6266,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7632 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩,⟨⟨(R Z930 u84 84),(R Z5322 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2031,(R (R Z6971 u24 24) u88 88),Z2031,Z2031⟩,⟨(R (R Z2837 u103 103) u127 127),Z7720,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4630 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,(R (R Z5597 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2237,(R (R Z7232 u24 24) u88 88),Z2237,Z2237⟩,Z3317⟩,⟨⟨(R Z349 u103 103),Z4869,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1505 29),(R Z5774 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R (R Z7503 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3615⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z5197 u84 84),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1820,Z6442,Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3827⟩,⟨⟨(R Z986 u84 84),(R Z5367 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2047,Z7002,Z2047,Z2047⟩,⟨Z2872,Z7745,Z2872,Z2872⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨Z218,(R (R Z4718 u63 63) u127 127),Z218,Z218⟩,⟨Z1381,(R (R Z5646 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2264 u12 12),Z7262,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3384⟩,⟨⟨(R u65 Z440 65),Z5067,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1556 29),(R Z5824 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z7525,Z2473,Z2473⟩,Z3653⟩,⟨⟨(R Z720 u80 80),(R Z5239 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1936,Z6534,Z1936,Z1936⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z7666 u24 24) u64 64) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3881⟩,⟨⟨Z1095,(R Z5399 u84 84),Z1095,Z1095⟩,⟨Z2083,Z7085,Z2083,Z2083⟩,⟨Z2946,Z7776,Z2946,Z2946⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4532,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1173 u24 24),Z5488,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2165,Z7130,Z2165,Z2165⟩,⟨(R u60 Z3054 60),(R Z7807 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z286,(R Z4787 u84 84),Z286,Z286⟩,⟨(R u60 Z1422 60),(R Z5708 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R (R Z7337 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3527⟩,⟨⟨Z502,(R (R Z5126 u63 63) u127 127),Z502,Z502⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6142,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z7586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3715⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z5286 u103 103),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1975,(R (R Z6889 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u126 Z2777 126),Z7697,(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z4156⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1304,Z5554,Z1304,Z1304⟩,⟨Z2209,Z7204,Z2209,Z2209⟩,⟨(R u126 Z3197 126),(R Z7851 u64 64),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z310,(R (R Z4848 u63 63) u127 127),Z310,Z310⟩,⟨(R u93 Z1486 93),Z5739,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7377,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3570⟩,⟨⟨Z551,(R (R Z5164 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1762 u100 100),(R (R Z6355 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2555 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3761⟩,⟨⟨Z934,(R Z5336 u84 84),Z934,Z934⟩,⟨Z2035,(R (R Z6976 u24 24) u88 88),Z2035,Z2035⟩,⟨Z2841,(R Z7731 u64 64),Z2841,Z2841⟩,Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1353,Z5603,Z1353,Z1353⟩,⟨Z2241,Z7239,Z2241,Z2241⟩,Z3327⟩,⟨⟨Z353,(R Z4878 u103 103),Z353,Z353⟩,⟨(R u93 Z1528 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),(R (R Z7508 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3619⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5203 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1826,(R (R Z6462 u24 24) u88 88),Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3831⟩,⟨⟨Z998,(R (R Z5373 u84 84) u100 100),Z998,Z998⟩,⟨Z2052,(R Z7015 u64 64),Z2052,Z2052⟩,⟨Z2880,Z7752,Z2880,Z2880⟩,(R (R Z4284 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4755,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,Z5656,Z1385,Z1385⟩,⟨(R u76 Z2281 76),Z7272,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3424⟩,⟨⟨Z459,(R Z5074 u84 84),Z459,Z459⟩,⟨(R u93 Z1580 93),Z5839,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),Z7534,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3672⟩,⟨⟨(R u16 Z729 16),(R Z5250 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7671 u24 24) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z4008⟩,⟨⟨(R Z1119 u24 24),(R Z5408 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2115 109),Z7091,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2978 126),Z7780,(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4549 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),(R (R Z5505 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2179,Z7139,Z2179,Z2179⟩,⟨(R u60 Z3061 60),Z7818,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z290,(R Z4794 u84 84),Z290,Z290⟩,⟨(R u60 Z1431 60),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),Z7344,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3533⟩,⟨⟨Z531,(R Z5140 u103 103),Z531,Z531⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6162,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z7598,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3721⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5294,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1987,(R (R Z6905 u24 24) u88 88),Z1987,Z1987⟩,⟨Z2787,Z7703,Z2787,Z2787⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4595,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1323,Z1323⟩,⟨Z2213,Z7209,Z2213,Z2213⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z328,(R (R Z4858 u63 63) u127 127),Z328,Z328⟩,⟨(R u93 Z1491 93),(R (R Z5753 u100 100) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),(R Z7387 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩,⟨⟨Z564,Z5172,Z564,Z564⟩,⟨Z1788,(R (R Z6402 u24 24) u88 88),Z1788,Z1788⟩,⟨(R u49 Z2578 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩,⟨⟨Z954,(R (R (R Z5351 u63 63) u84 84) u127 127),Z954,Z954⟩,⟨Z2039,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2039,Z2039⟩,⟨(R Z2861 u64 64),Z7735,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4671 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z7248,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3339⟩,⟨⟨(R u16 Z368 16),(R (R Z4893 u63 63) u127 127),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1532 93),(R Z5792 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z7512,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5215,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1835,(R (R Z6478 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u60 Z2633 60),(R (R Z7658 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3860⟩,⟨⟨(R u29 Z1044 29),(R (R Z5378 u84 84) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2072,(R Z7026 u64 64),Z2072,Z2072⟩,⟨(R Z2889 u88 88),(R Z7758 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4316⟩⟩,⟨⟨⟨Z261,Z4761,Z261,Z261⟩,⟨Z1406,(R (R Z5664 u100 100) u103 103),Z1406,Z1406⟩,⟨(R u45 Z2300 45),(R (R Z7308 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3456⟩,⟨⟨(R Z483 u12 12),(R Z5081 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1591 93),Z5853,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z7546,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3679⟩,⟨⟨(R Z773 u80 80),(R Z5260 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1949,Z6586,Z1949,Z1949⟩,⟨Z2734,(R (R Z7676 u24 24) u88 88),Z2734,Z2734⟩,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨Z1140,Z5438,Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R (R Z7107 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2991 126),Z7785,(R u126 Z2991 126),(R u126 Z2991 126)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4556 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1200,Z5527,Z1200,Z1200⟩,⟨Z2185,Z7148,Z2185,Z2185⟩,⟨(R u60 Z3068 60),(R Z7822 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z295,(R (R Z4812 u63 63) u127 127),Z295,Z295⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5724 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7356,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3540⟩,⟨⟨(R u76 Z542 76),(R (R Z5147 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1723,(R (R Z6246 u24 24) u88 88),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z7616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨Z894,(R (R Z5306 u63 63) u127 127),Z894,Z894⟩,⟨Z2001,Z6950,Z2001,Z2001⟩,⟨Z2803,Z7712,Z2803,Z2803⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,Z4608,Z88,Z88⟩,⟨Z1330,(R (R Z5583 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2224,Z7220,Z2224,Z2224⟩,(R u126 Z3305 126)⟩,⟨⟨Z334,(R Z4862 u100 100),Z334,Z334⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5763 u100 100) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2364 109),Z7495,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3593⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z5186 u63 63) u127 127),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6418,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7645 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩,⟨⟨Z980,(R (R (R Z5362 u63 63) u84 84) u127 127),Z980,Z980⟩,⟨Z2043,Z6992,Z2043,Z2043⟩,⟨Z2867,(R Z7740 u64 64),Z2867,Z2867⟩,Z4232⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R (R Z4705 u63 63) u127 127),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1368,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1368,Z1368⟩,⟨Z2253,Z7255,Z2253,Z2253⟩,Z3373⟩,⟨⟨(R u68 Z392 68),(R Z5063 u100 100),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5810 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2466,Z7517,Z2466,Z2466⟩,Z3645⟩,⟨⟨(R u16 Z682 16),(R Z5227 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u109 Z1905 109),(R (R Z6487 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2647,(R (R Z7662 u24 24) u88 88),Z2647,Z2647⟩,Z3864⟩,⟨⟨(R u93 Z1077 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z7067 u64 64),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u113 Z2927 113),Z7771,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4334⟩⟩,⟨⟨⟨Z269,Z4772,Z269,Z269⟩,⟨Z1411,Z5675,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z7313,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3472⟩,⟨⟨Z491,(R (R (R Z5087 u63 63) u84 84) u127 127),Z491,Z491⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6054 u24 24) u88 88),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3686⟩,⟨⟨(R u16 Z781 16),(R (R Z5267 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1962,Z6606,Z1962,Z1962⟩,⟨(R Z2759 u62 62),(R (R Z7682 u24 24) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z4122⟩,⟨⟨(R Z1145 u88 88),Z5458,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2151,(R (R Z7113 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u60 Z3009 60),(R Z7796 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4520,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),Z5476,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2160,Z7122,Z2160,Z2160⟩,⟨(R (R Z3048 u124 124) u127 127),Z7804,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z282,Z4779,Z282,Z282⟩,⟨(R u60 Z1417 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),(R (R Z7332 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩,⟨⟨(R u76 Z499 76),(R (R Z5114 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6131,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩,⟨⟨(R u16 Z792 16),(R Z5277 u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1972,Z6695,Z1972,Z1972⟩,⟨(R u126 Z2774 126),Z7690,(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4564 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R Z5544 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z7172 u64 64),Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7840,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4837 u63 63) u127 127),Z300,Z300⟩,⟨(R u29 Z1483 29),Z5734,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),Z7370,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3566⟩,⟨⟨(R u76 Z547 76),Z5159,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1759 u100 100),Z6278,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2552 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3758⟩,⟨⟨(R Z931 u84 84),(R Z5323 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2032,(R (R Z6972 u24 24) u88 88),Z2032,Z2032⟩,⟨(R (R Z2838 u103 103) u127 127),Z7721,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4635 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,(R Z5598 u100 100),Z1344,Z1344⟩,⟨Z2238,(R (R Z7235 u24 24) u88 88),Z2238,Z2238⟩,Z3319⟩,⟨⟨(R Z350 u103 103),Z4871,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1506 29),(R Z5775 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R Z7504 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩,⟨⟨(R u76 Z607 76),(R (R Z5198 u84 84) u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1821,(R (R Z6450 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3828⟩,⟨⟨Z988,(R Z5368 u84 84),Z988,Z988⟩,⟨Z2048,Z7003,Z2048,Z2048⟩,⟨Z2874,Z7746,Z2874,Z2874⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4719 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R (R Z5649 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2269,Z7263,Z2269,Z2269⟩,Z3385⟩,⟨⟨(R u65 Z441 65),Z5068,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1564 29),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2475,Z7529,Z2475,Z2475⟩,Z3654⟩,⟨⟨(R Z721 u80 80),Z5242,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1937,Z6535,Z1937,Z1937⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7667 u24 24) u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3980⟩,⟨⟨Z1114,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z7086,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2950 60),Z7777,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1186,(R (R Z5493 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2170,Z7131,Z2170,Z2170⟩,⟨(R u60 Z3055 60),Z7813,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z287,(R Z4788 u84 84),Z287,Z287⟩,⟨Z1424,(R (R Z5709 u100 100) u103 103),Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R (R Z7338 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3528⟩,⟨⟨Z503,Z5131,Z503,Z503⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z7588,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,Z6891,Z1976,Z1976⟩,⟨(R u126 Z2778 126),Z7698,(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1307,(R (R Z5558 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2210,Z7205,Z2210,Z2210⟩,⟨(R u126 Z3198 126),(R Z7852 u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z320,Z4850,Z320,Z320⟩,⟨(R u93 Z1487 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z7381,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩,⟨⟨Z555,(R Z5165 u103 103),Z555,Z555⟩,⟨Z1763,Z6359,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩,⟨⟨Z936,(R (R (R Z5339 u63 63) u84 84) u127 127),Z936,Z936⟩,⟨Z2036,(R (R Z6978 u24 24) u88 88),Z2036,Z2036⟩,⟨Z2843,(R Z7732 u64 64),Z2843,Z2843⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1354,(R (R Z5607 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2242,Z7240,Z2242,Z2242⟩,Z3333⟩,⟨⟨(R u16 Z355 16),(R Z4879 u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R Z7509 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5204 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1829,(R (R Z6466 u24 24) u88 88),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3832⟩,⟨⟨Z1004,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1004,Z1004⟩,⟨Z2055,Z7016,Z2055,Z2055⟩,⟨Z2883,Z7754,Z2883,Z2883⟩,(R Z4300 u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4758 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨(R (R Z2289 u100 100) u124 124),Z7276,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3427⟩,⟨⟨Z465,(R Z5076 u84 84),Z465,Z465⟩,⟨(R u93 Z1581 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z7535,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3674⟩,⟨⟨Z750,Z5252,Z750,Z750⟩,⟨Z1946,Z6570,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4015⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z5411 u63 63) u84 84) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2116 109),Z7092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2979 126),Z7782,(R u126 Z2979 126),(R u126 Z2979 126)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4550 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),(R (R Z5520 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,Z7140,Z2182,Z2182⟩,⟨(R u60 Z3062 60),Z7819,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z291,(R Z4795 u84 84),Z291,Z291⟩,⟨(R u76 Z1442 76),(R Z5717 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2322 109),Z7347,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3534⟩,⟨⟨(R Z533 u12 12),Z5141,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6167 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z7599,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5297 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,Z6918,Z1996,Z1996⟩,⟨Z2791,Z7705,Z2791,Z2791⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R (R Z5571 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2217,(R (R Z7215 u24 24) u88 88),Z2217,Z2217⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z329,(R Z4859 u100 100),Z329,Z329⟩,⟨(R u93 Z1493 93),(R Z5757 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7489 u24 24) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3579⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z5177 u63 63) u127 127),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1789,(R (R Z6403 u24 24) u88 88),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩,⟨⟨Z959,(R (R Z5353 u84 84) u100 100),Z959,Z959⟩,⟨Z2040,Z6983,Z2040,Z2040⟩,⟨(R (R Z2864 u24 24) u64 64),Z7736,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4672 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z5620,Z1358,Z1358⟩,⟨Z2247,Z7249,Z2247,Z2247⟩,Z3341⟩,⟨⟨(R u68 Z380 68),(R (R Z4897 u63 63) u127 127),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2435,Z7513,Z2435,Z2435⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5216,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1839,(R (R Z6479 u24 24) u88 88),Z1839,Z1839⟩,⟨(R u60 Z2643 60),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3861⟩,⟨⟨(R u29 Z1057 29),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2076,(R Z7036 u64 64),Z2076,Z2076⟩,⟨(R Z2890 u88 88),(R Z7767 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z4326⟩⟩,⟨⟨⟨Z262,Z4763,Z262,Z262⟩,⟨Z1407,(R Z5667 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2301 45),Z7309,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3458⟩,⟨⟨(R u76 Z486 76),(R Z5082 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1593 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z7550,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3680⟩,⟨⟨(R Z774 u80 80),Z5261,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1950,Z6587,Z1950,Z1950⟩,⟨Z2744,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2744,Z2744⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z1142 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2133,(R (R Z7108 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2992,(R Z7786 u64 64),Z2992,Z2992⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4557 u100 100) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,(R (R Z5531 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2186,Z7152,Z2186,Z2186⟩,⟨(R u60 Z3072 60),Z7830,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z296,(R (R Z4825 u63 63) u127 127),Z296,Z296⟩,⟨(R u29 Z1473 29),(R Z5728 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z7362,Z2329,Z2329⟩,Z3542⟩,⟨⟨(R u76 Z543 76),(R Z5152 u100 100),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1729,Z6255,Z1729,Z1729⟩,⟨(R u49 Z2532 49),Z7621,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩,⟨⟨Z906,(R (R Z5309 u63 63) u127 127),Z906,Z906⟩,⟨Z2002,Z6952,Z2002,Z2002⟩,⟨Z2806,Z7715,Z2806,Z2806⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4619 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,Z5589,Z1333,Z1333⟩,⟨Z2231,Z7221,Z2231,Z2231⟩,(R u126 Z3306 126)⟩,⟨⟨Z340,(R Z4863 u100 100),Z340,Z340⟩,⟨(R u29 Z1501 29),(R (R Z5764 u100 100) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7497,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3594⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z5189 u63 63) u127 127),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨(R Z1815 u100 100),Z6422,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3817⟩,⟨⟨(R Z983 u84 84),(R Z5364 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2044,Z6994,Z2044,Z2044⟩,⟨Z2868,Z7741,Z2868,Z2868⟩,Z4234⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R (R Z4706 u63 63) u127 127),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1369,(R (R Z5637 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u60 Z2254 60),Z7257,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3375⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5064,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1553,(R (R Z5813 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2467,Z7518,Z2467,Z2467⟩,Z3647⟩,⟨⟨Z696,Z5229,Z696,Z696⟩,⟨(R u109 Z1906 109),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z2648 60),(R (R Z7663 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3866⟩,⟨⟨(R u93 Z1082 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2080 u103 103),Z7082,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2928 113),Z7772,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4336⟩⟩,⟨⟨⟨Z275,Z4773,Z275,Z275⟩,⟨Z1412,(R (R Z5679 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z7314,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3489⟩,⟨⟨Z492,Z5093,Z492,Z492⟩,⟨Z1639,Z6106,Z1639,Z1639⟩,⟨(R u113 Z2508 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩,⟨⟨(R u16 Z785 16),(R (R Z5269 u100 100) u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1963,Z6614,Z1963,Z1963⟩,⟨(R u126 Z2762 126),(R (R Z7683 u24 24) u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4124⟩,⟨⟨(R Z1147 u88 88),Z5459,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R Z7114 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3041,Z7797,Z3041,Z3041⟩,(R (R Z4511 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23952 ok23952)
