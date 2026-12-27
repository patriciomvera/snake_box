import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 127556503011396) (lf 57349)) (node (lf 8412490009117514285188) (lf 7895918118056491204636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565911115702338) (lf 918834384776822838) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443580645) (lf 1130531063778312272) (lf 16443580645) (lf 16443580645))) (node (node (lf 11342520455) (lf 756694358065217564) (lf 828753596807315494) (lf 11342520455)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 828747552714588168) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 8781478916191355863048) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 112155286855732) (lf 1098992666073038928) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1008898681950601256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 16107724912) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834534455200006170) (lf 116559775957036) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 107762206408726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 129756331606096) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 7084333436405832597532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503909063) (lf 963875879145553984) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020136461) (lf 878296495940796446) (lf 1153052357631524902) (lf 3020136461)) (node (lf 1062944631225090188) (lf 819741997224329246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1107970729612066824) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 81373255860236) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 918841539252813888) (lf 140753998102616) (lf 117108525703317)) (node (lf 105015777091751) (lf 7822338313941447966760) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 1130504671606538262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986683961) (lf 1153012773601722382) (lf 7986683961) (lf 7986683961))) (node (node (lf 237595) (lf 6420223625954293252120) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 8855301942174068244526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 1130517866820010022) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 828744800714293270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 130857722298476) (lf 13221601413)) (node (lf 3825541157) (lf 7822284264148849655836) (lf 3825541157) (lf 3825541157)) (node (lf 1044949476048404616) (lf 7896161338824648720460) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13282160193960349040680) (lf 78074452492296) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918828892453707908) (lf 918841537642201128) (lf 9076734934150581715000) (lf 918828892453707908)) (node (lf 1071961176664260774) (lf 8265060166213724373022) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1130537656284774412) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 17181016076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 954875284275494988) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 783720896652492844) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 16845668388) (lf 761939) (lf 761939)) (node (lf 17248944320) (lf 140747018534926) (lf 17248944320) (lf 17248944320))) (node (node (lf 990878240020267148) (lf 7822203197156533583896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652176) (lf 1130531062167699512) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506491) (lf 91270471270436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 711652308504789016) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 101716168319113) (lf 116558702215196) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625468997) (lf 8855446079352376918102) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742797) (lf 114358336749576) (lf 7315742797) (lf 7315742797))) (node (node (lf 783713206178758790) (lf 954870334929666092) (lf 8707800059272789360708) (lf 783713206178758790)) (node (lf 925741) (lf 7084324435803647606824) (lf 925741) (lf 925741)) (node (lf 64327403610133) (lf 1130512367651176462) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 891789697939456012) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 1335374) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543145) (lf 864785691690139692) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 15838961772) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 135249863294996) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 954846689524039704) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1008918473160097844) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1130537660042870852) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 130853024677926) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 135253084520516) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 756690502795198492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295867589) (lf 1008906378532208694) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 1130537660848177232) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342651529) (lf 878307490923020316) (lf 7305793449980110340134) (lf 11342651529)) (node (lf 7315234853) (lf 774706002561171486) (lf 7315234853) (lf 7315234853)) (node (lf 8707800064226900869260) (lf 891797947497889800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 9076734907762302648328) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 117660831105076) (lf 8781695128555888640080) (lf 14161436819)) (node (lf 31339772796967) (lf 7822239234749645635624) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 137998642118676) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 108861181181966) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 702645108243398680) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548443) (lf 8855446056262632734764) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1130533259848810532) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 127553416003606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 17181573200) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382981) (lf 8265096213702441074752) (lf 14027382981) (lf 14027382981)) (node (lf 16577798375) (lf 1130534364192292972) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 107212987547678) (lf 8707746009480191049784) (lf 95118293049483)) (node (lf 1433647) (lf 963857187447668766) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1130484879725854732) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211053) (lf 7674521151578461880332) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 1153055660864077932) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 954855485617061928) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 7047159865) (lf 9002839848374808018958) (lf 7047159865) (lf 7047159865))) (node (node (lf 1302683) (lf 7822176175558769311768) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 8855355985369596788782) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 1130531060959739942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 8560181045397803286550) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 105563585773596) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 6051198663690790535176) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154370575) (lf 1080956280485314600) (lf 1107986671322464312) (lf 3154370575)) (node (lf 8781505959233624260750) (lf 963857187447881758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 698140415144149006) (lf 5839151123) (lf 5839151123)) (node (lf 132507057856721) (lf 7674593209172499939340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 1008918479804039244) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 8855220876281263800364) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 16845832248) (lf 680011) (lf 680011)) (node (lf 141303352131776) (lf 1153055654555844622) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 1008889885857579032) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 918834384642424884) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 1130538758749208632) (lf 942147) (lf 942147)) (node (lf 3506497) (lf 11006574628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 83567380430872) (lf 891802892078989348) (lf 10134610055)) (node (lf 828755251310133384) (lf 8855446047466539712540) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 137999849668635) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 130851011411976) (lf 7315693645) (lf 7315693645))) (node (node (lf 122889) (lf 11543085091) (lf 1153035867104346182) (lf 122889)) (node (lf 11216124835161132335144) (lf 8855211866882985787432) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 102762974726246480931749908) (lf 1044920335231418382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 1153035863212032012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 963886881576763476) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 8855301941074556616748) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 16375832692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375377) (lf 1153022669609173012) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 7896161310237346398232) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 123151745400884) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1130517868967493702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 107764488110136) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 127556637229126) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 7822176177757792567324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295801989) (lf 8265105215404137693238) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 127553751547992) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 107212853329948) (lf 9002947947960004640806) (lf 9597722763)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806791) (lf 85221278679048) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 1153049057083326472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 1335348) (lf 8781713142954398154832) (lf 46731190542357)) (node (lf 30239992635415) (lf 7527136365566029725736) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1130534358286712852) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928128694) (lf 129751902421006) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 6198817661073102192664) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564827) (lf 963865983540690990) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1130538757407031332) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 135249997512726) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 16375513176) (lf 4630683653)) (node (lf 22542605918217) (lf 85767141883932) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027382921) (lf 8855401031261475225664) (lf 14027382921) (lf 14027382921)) (node (lf 16040911047) (lf 1130538762373087342) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 10603749406) (lf 8781541992974418231352) (lf 112710479093893)) (node (lf 7449468967) (lf 7822239229252087496734) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 1130511268005314572) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 107761535320076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954848893111279748) (lf 1080969474624847936) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135801968320663) (lf 8265096200508301541416) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 1130531059885998102) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 9076689875064563744782) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 92369177608216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 1008901980485697582) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1130537658029604902) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 8560226081394077073430) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 17181884534) (lf 2617319431)) (node (lf 7046766601) (lf 8855355975473992138780) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 1008923970718318670) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461608) (lf 82472499068936) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43433863667727) (lf 13087604776) (lf 9003056044246666379320) (lf 43433863667727)) (node (lf 7583686701) (lf 116558836432926) (lf 7583686701) (lf 7583686701)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587536) (lf 828739303156154380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615582834823) (lf 13690830915) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 94563234906156) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 16845946950) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 1153003977911222292) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399822) (lf 100065759117336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 105558351282228) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 134151425392676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 954846689523949592) (lf 1044925280483475492) (lf 13355901063)) (node (lf 1044936279962452104) (lf 6420223629252828135454) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114897932) (lf 698139315229851656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873069) (lf 738665111585325064) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435924489) (lf 918829992434565166) (lf 140750776631366) (lf 5435924489)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1130534357884059662) (lf 134704470204565) (lf 134704470204565)) (node (lf 958517) (lf 8707908114877520871436) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (node (lf 105565532897448) (lf 8265060173910305767468) (lf 105565532897448) (lf 105565532897448)) (node (lf 794717) (lf 16846340214) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 9002947938064399990804) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 1008923970718318644) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 127555697705016) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 135253218738246) (lf 1335435)) (node (lf 100616656707719) (lf 7527046286976412385308) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 131953610063926) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 138005084799064) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 1080971123422527516) (lf 8707908129171172032550) (lf 13624270987)) (node (lf 130303739076749) (lf 7822203200455068467230) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 1130533257969762312) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080995317913796782) (lf 7305550241306580729868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 86321931657363) (lf 12215148598) (lf 1099005860212703320) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 738675561106538518) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913369) (lf 17181032462) (lf 7986913369) (lf 7986913369))) (node (node (lf 101165338640532) (lf 7822131139562495524888) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 100067235512366) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 8560027923010472411158) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 130857453863016) (lf 11074084997)) (node (lf 7046766631) (lf 1080949679992504348) (lf 7046766631) (lf 7046766631)) (node (lf 15637979273) (lf 963882476215320652) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 140754334679156) (lf 15503777959) (lf 15503777959))) (node (node (lf 918820095354028164) (lf 783718705078321192) (lf 8560226100085774745656) (lf 918820095354028164)) (node (lf 105015105872015) (lf 864777995108745246) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 137998105247756) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 127552744914956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 8855401018067335692328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 1098963531296833558) (lf 5973385241) (lf 5973385241)) (node (lf 208914457788476) (lf 1044913185855569934) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 85837127663780156267462668) (lf 8855211858086892765208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 116559910174766) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 1130512370469748792) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 1098960780235833366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 8707610890496253411364) (lf 4764852231)) (node (lf 128104447402149) (lf 1008892084881047580) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 16107044942) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1153003977105915912) (lf 16040943819) (lf 16040943819))) (node (node (lf 86871016292486) (lf 864785690951942188) (lf 9076897063737167347768) (lf 86871016292486)) (node (lf 368681) (lf 123155906297886) (lf 368681) (lf 368681)) (node (lf 1744981) (lf 828747553117241358) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 9076626823570268815372) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 117653516173379) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 1080958476085526572) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 1269848) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 9932832788) (lf 3482023) (lf 3482023))) (node (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592313) (lf 12885426228) (lf 4362592313) (lf 4362592313)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 108862791794726) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751668233) (lf 10939990040) (lf 9003056033251550101540) (lf 2751668233)) (node (lf 11611234443) (lf 756691604051656734) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 738675560167014408) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 9002758780282980319240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 11678277678) (lf 1153056757825585222) (lf 1204243)) (node (lf 64325255864357) (lf 8855220874082240544808) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 16845537300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443654372) (lf 7305586271203111387150) (lf 16443654372) (lf 16443654372))) (node (node (lf 31337759301641) (lf 15033720928) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532782744) (lf 963864884029276204) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1153055654958497812) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 711654506521411612) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 16107044916) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 17181376568) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 8855148809891132719132) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953868503918561476612) (lf 8265060179407863906358) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 1130533262801600592) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325701) (lf 774708756574732316) (lf 8560118003799113007142) (lf 92919001325701)) (node (lf 3020251173) (lf 774706000816341022) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 9076626821371245559816) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161191059) (lf 116559171977268) (lf 1107999865461997648) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 11274715176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896983) (lf 91268994875406) (lf 7986896983) (lf 7986896983))) (node (node (lf 48932092846101) (lf 5829873772398985314328) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 90170356072484) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 108861718052886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3162467) (lf 130855843250256) (lf 1089541)) (node (lf 8486322024707362447522) (lf 7822203199355556839452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036103) (lf 1008911876090347584) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1130537662458789992) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167620109) (lf 819744752982736926) (lf 1153055656166457382) (lf 5167620109)) (node (lf 1062952877763674252) (lf 918821190502875166) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 1130538755527983112) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 666609716570521612) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 105564055650368) (lf 8781713156148537688168) (lf 117108257235077)) (node (lf 105015777091735) (lf 8265060171711282511912) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 882790749182656534) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597337) (lf 7674674275065304383502) (lf 7852597337) (lf 7852597337))) (node (node (lf 253979) (lf 756688303771942936) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 91269867700262) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 9076626829067826954262) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 134156257230956) (lf 11074183301)) (node (lf 2751766537) (lf 7896071240443822080028) (lf 2751766537) (lf 2751766537)) (node (lf 127556637982856) (lf 8855392030659290234956) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145191) (lf 6789041405042750504968) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 107213658636328) (lf 1044936275599753272) (lf 1171471)) (node (lf 1071952929991475342) (lf 8855355976573503766558) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130538755796418572) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 6789140486433576091660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517546408279781031942) (lf 963882476215304259) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813353) (lf 7084333445201925619756) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 11141341222) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 9003056021156922195982) (lf 17248813248) (lf 17248813248))) (node (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 1130533261190987832) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 101166076067876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 756694357796782104) (lf 8707691955289546227748) (lf 10134560903)) (node (lf 128105521160357) (lf 8265105201110486532124) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 123159664394326) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 9127526408) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739465) (lf 963877534184423468) (lf 1153035866970128452) (lf 1006739465)) (node (lf 532521) (lf 7527046293573482151976) (lf 532521) (lf 532521)) (node (lf 64327135043605) (lf 936833944174329870) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 936825694213242892) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 639043) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543129) (lf 7822284272944942678060) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 16846258284) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 17181081620) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 1008889885857792024) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1080976068271767604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 134151559610406) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 17181474884) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 6715371533333206204444) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369609413) (lf 1080963973643878454) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 1130538760359821392) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 918820090991370268) (lf 8560181054193896308774) (lf 756688309476966532)) (node (lf 7315234829) (lf 7822194193255813709854) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 1130512367248523272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 1153035862943596552) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 123158389325876) (lf 9003056057440805912656) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1044920335634071572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 114358739402766) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028832560988168) (lf 7084252369413516525592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056381) (lf 123156845821996) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 129752439291926) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 15570108504) (lf 2483134469)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 15637995717) (lf 8855392024062220468288) (lf 15637995717) (lf 15637995717)) (node (lf 15638257863) (lf 1130537662727225452) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 954870333990141982) (lf 891813887195267128) (lf 112710479093899)) (node (lf 3154468903) (lf 1008893184392462366) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 10403020812) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 90169349013516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848893111279762) (lf 954870336271843392) (lf 1153056760912593012) (lf 954848893111279762)) (node (lf 135802102669463) (lf 1008898681950814248) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1130517865746268182) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862694456) (lf 9076626824669780443150) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269907) (lf 7895963151853741735960) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 112161863598126) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1130533259983028262) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326257) (lf 9002902903167637831702) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1105927) (lf 3187075) (lf 17181818990) (lf 1105927)) (node (lf 57727112224777) (lf 918820091125661724) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 123158993305676) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 6124985639985762959368) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301854223) (lf 1080971124227833896) (lf 140749837107256) (lf 5301854223)) (node (lf 3154485289) (lf 1008893184392675358) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 1130485979371716622) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 747674509863337996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 87421443301511) (lf 1080976068271767619) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 95669054717996) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765570287955020955674) (lf 13154607172) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 82473304375316) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850382935736334) (lf 10200973336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 1008906378532012084) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 140754334187576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 127554355527716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 918817891968114712) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 1044936279962468516) (lf 123155772080156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827885064449117683724) (lf 138001057775643) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 134149546344456) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435940873) (lf 11544059948) (lf 1044943972181147718) (lf 5435940873)) (node (lf 1466419) (lf 94569274638376) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1130531059349127182) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 1044912086343942156) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 1008922877850550356) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107875993) (lf 105564659515436) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 16846323828) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 8560181044298291658772) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 116558433779736) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 639028) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 138001997561926) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 108863999754296) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 129755660517446) (lf 1335431)) (node (lf 100617059377319) (lf 8264898035527627112476) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369543813) (lf 8855401025763917086774) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041038983332) (lf 138004279394392) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 954848888547205148) (lf 1153035864956862502) (lf 11476770955)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523106831) (lf 137997836812296) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090799) (lf 5534662810227242549260) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801155093) (lf 548916) (lf 9076897076931306881104) (lf 46732801155093)) (node (lf 34638307581975) (lf 864783492666884136) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805122822326) (lf 130851414065166) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 6346391613663047041048) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 11677368366) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 140748495478820) (lf 6510338127) (lf 6510338127)) (node (lf 3490079) (lf 17181098006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 16509747288) (lf 4630814725)) (node (lf 57727112241189) (lf 954848888547082268) (lf 57727112241189) (lf 57727112241189)) (node (lf 15637995657) (lf 117660629778496) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 1108019656671526939) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 13087522846) (lf 9002902921859335503928) (lf 112711552835717)) (node (lf 7449468943) (lf 8264961087021922041886) (lf 7449468943) (lf 7449468943)) (node (lf 7583965261) (lf 1130512367516958732) (lf 7583965261) (lf 7583965261)) (node (lf 7584194665) (lf 108861046964236) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 1080969471201927232) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855392010868080934952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1130533258909286422) (lf 5973401625) (lf 5973401625)) (node (lf 208914994790492) (lf 936826793724870670) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10478164980977407000588) (lf 6420241640352802766872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499757) (lf 1080959575597367342) (lf 499757) (lf 499757)) (node (lf 141302345490641) (lf 1130538757541249062) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 9076734915458884042774) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 6789149506826970382372) (lf 4764803079)) (node (lf 57728185999369) (lf 112160655638556) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 1080981565829988430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 6789077433839769534472) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 9076843020541638803512) (lf 96217938911371)) (node (lf 385065) (lf 8265105202209998159902) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 1130493675953225742) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837136) (lf 8560117989505461846028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 118207768879239) (lf 13691805772) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542185) (lf 954857684640104492) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 13959913552) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 101165002326036) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572064459407374) (lf 7822284261949826400280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 954868679756480564) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 135250937036836) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 1062939679261392932) (lf 13356032135)) (node (lf 1400875) (lf 756691602306826270) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 698140414741495816) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 9002749773083725561864) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 663565) (lf 107214061289518) (lf 9003056051943247773766) (lf 663565)) (node (lf 16308920467) (lf 783718699374067752) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 1130538755930636302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 9003056020057410568204) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 14228676692) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897432) (lf 8855355984270085161004) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321693) (lf 2097307) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 1062930883168370708) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 131951596797976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 1080981565829988404) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 129754720993336) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 17181491270) (lf 1597579)) (node (lf 100617059360903) (lf 7895981168451274506268) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664488512300269574) (lf 8265060184905422045248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 138005219033176) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 10940022812) (lf 8781695105466144456742) (lf 13624500363)) (node (lf 130304812884109) (lf 8264925058224903012382) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 1071941932593037320) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080995317913796782) (lf 7674485122781442850828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235091) (lf 12214362166) (lf 1108013059601662040) (lf 117108257235091)) (node (lf 101717107957927) (lf 8855301938875533361192) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130493676490096662) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 7305658328797149446158) (lf 7986913337) (lf 7986913337))) (node (node (lf 101165338640520) (lf 8264852997332330070040) (lf 101165338640520) (lf 101165338640520)) (node (lf 1400987) (lf 7822284274044454305838) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 891803996086911014) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 9076536757075279380502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 134155988795496) (lf 13221568645)) (node (lf 31338833174537) (lf 10469408796) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638077577) (lf 1008918473160114252) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266164902) (lf 140754334695542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 878297596123529256) (lf 8707800052675719594040) (lf 918828891447050372)) (node (lf 131403384938639) (lf 8265006123018195828766) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 1130531059214909452) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 129751768203276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 112155421147203) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 117659019165736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 1130537656955863062) (lf 6510288921) (lf 6510288921)) (node (lf 1711431637323710524) (lf 1071934784022446094) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 103914386137229) (lf 94568200896536) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 8265105211006091182126) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668572) (lf 936849887965347896) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 140747555405846) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 9002758795676143108132) (lf 2617434119)) (node (lf 101716168335497) (lf 10469621788) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 117661971955796) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 95667109314694) (lf 878307491996762156) (lf 891820484265033796) (lf 95667109314694)) (node (lf 7583670313) (lf 131951999451166) (lf 7583670313) (lf 7583670313)) (node (lf 64327135158341) (lf 882790748645785614) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 882782498684698636) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 117660831105102) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 11543150636) (lf 3825639465) (lf 3825639465)) (node (lf 2056415) (lf 2056280) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 918817892102406168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 112155421147188) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 114360350015526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098481635332) (lf 10201096216) (lf 1153055656032239652) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 7822176178857304195102) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1153012773199069192) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 13087653934) (lf 1044949469739286608) (lf 1543675923)) (node (lf 64325255864341) (lf 95668786282536) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443654356) (lf 7674521152677973508110) (lf 16443654356) (lf 16443654356))) (node (node (lf 48929945346057) (lf 15033172035) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 1008900880974069804) (lf 516157) (lf 516157)) (node (lf 761933) (lf 828752501791981604) (lf 761933) (lf 761933)) (node (lf 3490073) (lf 90170020102166) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565637) (lf 7526983236581629083676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 140754334302278) (lf 7852564549) (lf 7852564549)) (node (lf 3424597) (lf 108864805060676) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1106053) (lf 3211609) (lf 130855037943876) (lf 1106053)) (node (lf 1026915284114751620) (lf 86871887822876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512599404548) (lf 112162400469046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 1071971070926241872) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778629) (lf 878296495806578716) (lf 8707691956389057855526) (lf 10268778629)) (node (lf 4094009381) (lf 7084324430306089467934) (lf 4094009381) (lf 4094009381)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1153022668803866632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 116561319460916) (lf 140751447720016) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 7084369471799921393704) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65426915254295) (lf 936833944576983060) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 101164599672846) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 6198808653873847435288) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 8855401020266358947884) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 137999715860516) (lf 15101304989) (lf 15101304989)) (node (lf 3473693) (lf 114359276273686) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 134154378182736) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7895990175650529263644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 1080969471202017344) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1130538761970434152) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167751181) (lf 918823944785068062) (lf 7305793459875714990136) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 86866653511710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 140747891343368) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 8707529812508821061644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 105558351306816) (lf 1153051262549065832) (lf 117108525670533)) (node (lf 135802505339063) (lf 8855355982071061905448) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 1130511268676403222) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852597305) (lf 828740402667782158) (lf 7852597305) (lf 7852597305))) (node (node (lf 221203) (lf 6715371531134182948888) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 918829986730311726) (lf 4362575925) (lf 4362575925)) (node (lf 53332555800657) (lf 137999850078246) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309863) (lf 1153022669743390742) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 135255768875116) (lf 13221666949)) (node (lf 7046766629) (lf 8265006121918684200988) (lf 7046766629) (lf 7046766629)) (node (lf 127557309087880) (lf 116561923440716) (lf 127557309087880) (lf 127557309087880)) (node (lf 132506789404841) (lf 5534689829625983565832) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301723147) (lf 954870334661230632) (lf 1062950674377670712) (lf 5301723147)) (node (lf 1071961176664260750) (lf 112160789856286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 140754333827084) (lf 7718215763) (lf 7718215763)) (node (lf 141303419363537) (lf 738667310608580620) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87421443301523) (lf 963882483530252364) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 7527055302971760164908) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 16845684774) (lf 778323) (lf 778323)) (node (lf 141303352131776) (lf 9076842997451894620174) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282651873420) (lf 819738698689445912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 131953073193006) (lf 4228309039) (lf 4228309039)) (node (lf 827459) (lf 1130534360702631992) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 108862657576996) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 9002839860469435924516) (lf 11208302727)) (node (lf 128104447385737) (lf 8855401011470265925660) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 127552476479496) (lf 7584194605) (lf 7584194605))) (node (node (lf 122893) (lf 1080958479508570156) (lf 936857580050448454) (lf 122893)) (node (lf 925737) (lf 7822194198753371848744) (lf 925737) (lf 925737)) (node (lf 102762974726248130400632900) (lf 85221681332238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 8707800028486463782924) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 1597518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 7896071249239915102252) (lf 3825541145) (lf 3825541145)) (node (lf 2056395) (lf 15973179502) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 7305739396888977145876) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 1080947480969461784) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 13690830900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 140754334285892) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 135251071254566) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 114362497499206) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 7084306414808068325404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931077) (lf 12214452278) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 140751448268880) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 918841536836894748) (lf 8560226090190170095654) (lf 1138699)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 936833943771676680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995278) (lf 1044909887320686600) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1220629) (lf 131952334995508) (lf 9076843033735778336848) (lf 1220629)) (node (lf 65424767508519) (lf 8855256902879259574312) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1130531059751780372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 9530179598) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330573028832560971784) (lf 7526974227183351070744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564851) (lf 131952938975276) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 1098968479434702884) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408159) (lf 130851950936086) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 15838576728) (lf 4630618117)) (node (lf 2751782949) (lf 864776894657495068) (lf 2751782949) (lf 2751782949)) (node (lf 13356277897) (lf 116561118134336) (lf 13356277897) (lf 13356277897)) (node (lf 15638257831) (lf 140754334613612) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 1080953531370700830) (lf 8560181064089500958776) (lf 112711552835723)) (node (lf 3154468879) (lf 10603626526) (lf 3154468879) (lf 3154468879)) (node (lf 7583965263) (lf 1130493675819008012) (lf 7583965263) (lf 7583965263)) (node (lf 7584211049) (lf 91268860657676) (lf 7584211049) (lf 7584211049))) (node (node (lf 954846693886673028) (lf 1008911880586788928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 1080956277062484008) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 137998776336406) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693417238545760312) (lf 7674737325460087685134) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269899) (lf 8264898033328603856920) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 954858784151945262) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 1071947981182058534) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 1153030366324899862) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 135256305746036) (lf 1006706695)) (node (lf 3825541129) (lf 7822338307344378200092) (lf 3825541129) (lf 3825541129)) (node (lf 5302214667) (lf 131955086458956) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 666607517547266056) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301985295) (lf 11274616867) (lf 8707908139066776682552) (lf 5301985295)) (node (lf 4362461229) (lf 1080950779504345118) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314385) (lf 7231952416195958210572) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 100615985504407) (lf 1080976073842098252) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 864785690750517292) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 16845930564) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 7084369463003828371480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 12214255668) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 129753378816036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 918841536568459288) (lf 9002902910864219226148) (lf 13355835527)) (node (lf 1044928033423917192) (lf 131951865233436) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1130480481410842632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 135249057988616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 663567) (lf 13087637548) (lf 1071965570348023878) (lf 663567)) (node (lf 3691421747) (lf 783718697629237288) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319253) (lf 1130533258372415502) (lf 134704470319253) (lf 134704470319253)) (node (lf 958579) (lf 1062926485121859596) (lf 958579) (lf 958579))) (node (node (lf 7896026205551489900678) (lf 1080980471888609364) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288604825) (lf 918828887218683948) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 16509747227) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 936830092259754004) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1008922871206674484) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 114361557975096) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 130855172161606) (lf 1597575)) (node (lf 96218610196615) (lf 8855193845887406506012) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 117659958689846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 138004547862616) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 954870333855924252) (lf 1044926379995103270) (lf 13624254603)) (node (lf 103915460010125) (lf 783713200071098398) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 1044920334828765192) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058031) (lf 78074720927756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 1597492) (lf 1153055658985029712) (lf 46732801187861)) (node (lf 65424633159703) (lf 7822284270745919422504) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1130538756333289492) (lf 135804116164759) (lf 135804116164759)) (node (lf 1112522164304265398) (lf 134149948997646) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094446217) (lf 6420178589958019465240) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 7822239238048180518958) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 7305649325995941199894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 2097240) (lf 9463472261)) (node (lf 3825541159) (lf 963856087936040988) (lf 3825541159) (lf 3825541159)) (node (lf 15638077637) (lf 123158187999296) (lf 15638077637) (lf 15638077637)) (node (lf 16577781959) (lf 1130538762775740532) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 774711505823563816) (lf 9076689898154307928120) (lf 112711552966797)) (node (lf 61026049777679) (lf 8855256897381701435422) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 1130517865075179532) (lf 7584096337) (lf 7584096337)) (node (lf 7584194641) (lf 114358605185036) (lf 7584194641) (lf 7584194641))) (node (node (lf 17044108140551) (lf 12886237248) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925158) (lf 116559507521576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1071941933532561430) (lf 6510288981) (lf 6510288981)) (node (lf 208914994790460) (lf 9076734911060837531662) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478164998020038606868) (lf 7084324427007554584600) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499741) (lf 11677581358) (lf 499741) (lf 499741)) (node (lf 141302345474257) (lf 140754334040102) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359031) (lf 1153035863883120662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 747687704002871332) (lf 1543626759)) (node (lf 101716168335525) (lf 954848888547295260) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 14362001486) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 7674521149379438624776) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 94568939159596) (lf 8781713129760258621496) (lf 96217938911367)) (node (lf 532527) (lf 8855401012569777553438) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 747682759824424974) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731804368) (lf 8707691942095406694412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 118209782161559) (lf 116553870327875) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 963864884029063212) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 16846028880) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 107762072190996) (lf 3350935) (lf 3350935))) (node (node (lf 105014031999119) (lf 8265006119719660945432) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 963875879145439284) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 107762542116932) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 17181212708) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 963853888912908312) (lf 1107975676206186532) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 6715371534432717832222) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 10402988040) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 1153011673687425032) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663561) (lf 954870335063883822) (lf 9076843028238220197958) (lf 663561)) (node (lf 1089971177395601554) (lf 7822203205952626606120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 698140415546802196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852433461) (lf 81373390077966) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040758936) (lf 112161729380396) (lf 101717040758936) (lf 101717040758936)) (node (lf 6241820749) (lf 2097403) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 1098959680724205588) (lf 3375385) (lf 3375385))) (node (node (lf 88255274414894044026257412) (lf 6198817663272125448220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 14362001460) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130534361642156102) (lf 7852630117) (lf 7852630117)) (node (lf 3539279) (lf 134152767569976) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 13959364688) (lf 1335443)) (node (lf 127005875364007) (lf 8855211860285916020764) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 112163071557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 17181925464) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 10469531676) (lf 9003056034351061729318) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 8855220868584682405918) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 1130534357481406472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957436268718) (lf 639588118806249484) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117108525670547) (lf 13087719478) (lf 1099008059235991640) (lf 117108525670547)) (node (lf 101717107957911) (lf 105564391079976) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 747682760361295894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986815065) (lf 7674593210272011567118) (lf 7986815065) (lf 7986815065))) (node (node (lf 101165338624136) (lf 86871619387416) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056363) (lf 7896071250339426730030) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 1130512369261789222) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 7305739397988488773654) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 135255500439656) (lf 10000375941)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 127557309087940) (lf 1080976068271784012) (lf 127557309087940) (lf 127557309087940)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 92369915904040) (lf 8781587028970692018232) (lf 918828892453707914)) (node (lf 131404458745999) (lf 8855301933377975222302) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079633) (lf 1130533258238197772) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 134149814779916) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832446984211) (lf 112163272900684) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 1130538756467507222) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303419248833) (lf 1098956382189322254) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 121506572181645) (lf 783709901536215064) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 8855401021365870575662) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1130517868027969592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 9076843001849941131286) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 1153012775078117412) (lf 4764917767)) (node (lf 128105521160359) (lf 7896161312436369653788) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 91268592222216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95668115988618) (lf 918841537910636588) (lf 9002902928456405270596) (lf 95668115988618)) (node (lf 532525) (lf 6420241649148895789096) (lf 532525) (lf 532525)) (node (lf 64327403610181) (lf 1130511268139532302) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 131948912164931) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 8264961094718503436332) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 15570526312) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 8855355973274968883224) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744825) (lf 954875276826345524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 11140792358) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 7305739406784581795878) (lf 92919001325703)) (node (lf 11745452171) (lf 8264898036627138740254) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 747682759421771784) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218402152652) (lf 7305739390291907379208) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 82814444134824463330082835) (lf 105564055535668) (lf 1062963868517204048) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 864783491727261736) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 747682760227078164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 134706416615636) (lf 675618015336906766) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48932092846103) (lf 15033983072) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 11543363628) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 882795697320525860) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 91269531746326) (lf 3522841) (lf 3522841))) (node (node (lf 774711505958748292) (lf 711654508266242076) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 114359611883600) (lf 6778560549) (lf 6778560549)) (node (lf 3539285) (lf 114362363281476) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1138821) (lf 3277145) (lf 134153572876356) (lf 1138821)) (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 963870381587415094) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1130534362313244752) (lf 16443613413) (lf 16443613413))) (node (node (lf 11342520453) (lf 864776894858919964) (lf 9076626837863919976486) (lf 11342520453)) (node (lf 3020201997) (lf 7527046288075924013086) (lf 3020201997) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994217999302828) (lf 936823495189987336) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14161207443) (lf 117653516083252) (lf 8707908152260916215888) (lf 14161207443)) (node (lf 1499191) (lf 7527091329569755938856) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1130517865612050452) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798700558169410289718) (lf 107761669537806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 6346382606463792283672) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1044925283906158628) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 10067050518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 135253889826896) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 8264925057125391384604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 140754334580840) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217805837) (lf 918841536971112478) (lf 7674728341350577111096) (lf 42334217805837)) (node (lf 1062952877763625100) (lf 954849988058710046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 140754333794312) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 82472767504396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 702645114753925252) (lf 107215269249088) (lf 9076897090125446414440) (lf 702645114753925252)) (node (lf 101717107859607) (lf 112161460944936) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 891797948437413910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 8560117990604973473806) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286299) (lf 7084306412609045069848) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 8265060175009817395246) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1044926383417786406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 17181802604) (lf 13221798021)) (node (lf 31338833158153) (lf 8855301932278463594524) (lf 31338833158153) (lf 31338833158153)) (node (lf 127557309071496) (lf 8265105227498765598796) (lf 127557309071496) (lf 127557309071496)) (node (lf 15638257833) (lf 81372987424776) (lf 15638257833) (lf 15638257833))) (node (node (lf 5301723143) (lf 963877533915988008) (lf 1098979471933505592) (lf 5301723143)) (node (lf 1071961176664227982) (lf 954849988058923038) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 698139315632504846) (lf 5704933395) (lf 5704933395)) (node (lf 141303419347177) (lf 9002749775282748817420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615582834835) (lf 1008918477656555596) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 12349300792) (lf 778315) (lf 778315)) (node (lf 141303352131776) (lf 1153052356020912142) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8117414155484147122316) (lf 864774695634239512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 864791188308672564) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 1130537659237564472) (lf 843843) (lf 843843)) (node (lf 3408193) (lf 114360215797796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 774702703288090648) (lf 7305793448880598712356) (lf 13355786375)) (node (lf 128105521160329) (lf 117658213859356) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 131956428636256) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722466349) (lf 129751499767816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435940877) (lf 1080971124496269356) (lf 9076734941847163109446) (lf 5435940877)) (node (lf 925761) (lf 8264916056523206393896) (lf 925761) (lf 925761)) (node (lf 102762974726248130400632852) (lf 137998239465486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 8781587004781436207116) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 963886874261880899) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719529) (lf 8265006130714777223212) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 16846274670) (lf 1663131) (lf 1663131)) (node (lf 3457291) (lf 7674674278363839266836) (lf 3457291) (lf 3457291))) (node (node (lf 1368227) (lf 10201186328) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 117653516173364) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 936857584546742342) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 17181229094) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 13288276038) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 7527028272577902870556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369674949) (lf 116560447045686) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 140754334384208) (lf 16443547813) (lf 16443547813))) (node (node (lf 80396297311661228071944203) (lf 85767142006812) (lf 8781587019075087368230) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130517864806744072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 140746615881736) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004497941) (lf 131948912074804) (lf 1153049061915164752) (lf 29139004497941)) (node (lf 65424767508503) (lf 100066832859176) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1130533258775068692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 127552879132686) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 819750793317351470) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130537657895387172) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 134150485868566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 15972810840) (lf 2483200005)) (node (lf 31338833174565) (lf 918820090991247388) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638077639) (lf 8265105220901695832128) (lf 15638077639) (lf 15638077639)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 10940039198) (lf 8707755016679445807160) (lf 95118293049477)) (node (lf 3154436111) (lf 7084369466302363254814) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192781) (lf 1130504670935449612) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 101164465455116) (lf 7584211025) (lf 7584211025))) (node (node (lf 954848892909928580) (lf 1080969471201902627) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418967) (lf 11274928168) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288983) (lf 1044920335768289302) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 891790797451083790) (lf 2056435) (lf 2056435))) (node (node (lf 1286173) (lf 8855193843688383250456) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 963865983540903982) (lf 499765) (lf 499765)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 936831191771381782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 17181868148) (lf 1543577607)) (node (lf 7046897705) (lf 8265060165114212745244) (lf 7046897705) (lf 7046897705)) (node (lf 15772262603) (lf 14227767374) (lf 15772262603) (lf 15772262603)) (node (lf 16175145129) (lf 1153002877594271752) (lf 16175145129) (lf 16175145129))) (node (node (lf 43433863536651) (lf 11275624488) (lf 8781695115361749106744) (lf 43433863536651)) (node (lf 385069) (lf 10603839518) (lf 385069) (lf 385069)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837160) (lf 7674674273965792755724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118208171548823) (lf 13691543628) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 918828887084269612) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 13288824902) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 675621313871790100) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 8264961083723387158552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 918839882200645684) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 130852890460196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 107212584894488) (lf 9076689887159191650340) (lf 11208417415)) (node (lf 1044936279962468488) (lf 6346436652957855711262) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 698136016694919176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873101) (lf 17180983304) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 106505) (lf 864786796906020910) (lf 1098987168514900038) (lf 106505)) (node (lf 12282388627) (lf 6715398561528040243240) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1071941932995690510) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 1098955282677694476) (lf 958549) (lf 958549))) (node (node (lf 7896026205551422750854) (lf 14228414548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495894168) (lf 7822338316140471222316) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321741) (lf 16510050422) (lf 6510321741) (lf 6510321741)) (node (lf 3522835) (lf 8560226080294565445652) (lf 3522835) (lf 3522835))) (node (node (lf 29140078370853) (lf 117657945423896) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 14227767348) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 12348751928) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 134153707094086) (lf 1204363)) (node (lf 127005338443943) (lf 92369446043676) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 123157516910646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 138004682096728) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 963856087936163868) (lf 1107976775717814310) (lf 11476787339)) (node (lf 130304812884133) (lf 7084333437505344225310) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 1130531058946473992) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957436268774) (lf 6789041407241773760524) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 83418980840614172431630340) (lf 1080963977066709046) (lf 1062977062656868440) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 7896071247040891846696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 16845553686) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913385) (lf 135249460641806) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122707067016) (lf 711652307498156056) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466523) (lf 7896026214343152943150) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 882796796832153638) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 738672808166719510) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 129757942218856) (lf 10000343173)) (node (lf 2751782921) (lf 1008892084880834588) (lf 2751782921) (lf 2751782921)) (node (lf 14027366537) (lf 131954281152576) (lf 14027366537) (lf 14027366537)) (node (lf 16577781927) (lf 140753864188020) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907278172292) (lf 878296496611885096) (lf 936849883469054008) (lf 774704907278172292)) (node (lf 96218744414351) (lf 100066161770526) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 85221547114508) (lf 15101206733) (lf 15101206733)) (node (lf 7584161873) (lf 9395961868) (lf 7584161873) (lf 7584161873))) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 8265105207707556298792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1130534358420930582) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994659388) (lf 1153035863346249742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10478164998020038606860) (lf 7822194189957278826520) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 8855392014166615818286) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130511270958104632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 1044917583902081046) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 92919941079177) (lf 963856087936253980) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 15033172046) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 675614716802023432) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 925743) (lf 117658348077086) (lf 925743) (lf 925743)) (node (lf 8929188018558074372242) (lf 1130494775464869902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011597586640) (lf 9002839847275296391180) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 100615985488019) (lf 116561319460942) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 1008900880973856812) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 720923) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 114359142055956) (lf 3449251) (lf 3449251))) (node (node (lf 855771350710796430) (lf 8855301930079440338968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1008911876090232884) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138001863344196) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 101166210285606) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 1080953530968047640) (lf 8707908128071660404772) (lf 1122313)) (node (lf 11745468587) (lf 7084306415907579953182) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 16845438984) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 747672310840082440) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080049508360) (lf 1080959579020197934) (lf 9076897071433748742214) (lf 1225023080049508360)) (node (lf 31339638464533) (lf 8264925063722461151272) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 10403086356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706416615636) (lf 82472901722126) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48929945346069) (lf 14362894422) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495894168) (lf 954857684640317484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761941) (lf 747687708499165220) (lf 761941) (lf 761941)) (node (lf 3408153) (lf 140747421188116) (lf 3408153) (lf 3408153))) (node (node (lf 95119098552453) (lf 6346391615862070296604) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 15033172020) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 135252279214136) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 127557308317776) (lf 1597587)) (node (lf 127005338427527) (lf 94568469331996) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736550504384708614) (lf 954868679756595264) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1130533264412213352) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 13087506460) (lf 1153049059096592422) (lf 1155085)) (node (lf 1062952877763674276) (lf 95668115193886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 1130537656016338952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957436235950) (lf 1152999579327774732) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657349) (lf 918839882200670272) (lf 1108019656671527000) (lf 86321931657349)) (node (lf 135802102669491) (lf 918826688195428392) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 1130494776001740822) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986815033) (lf 8781397854696597929998) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269787) (lf 6346436649659320827928) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 936839992360697894) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 7674674279463350894614) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 17181769832) (lf 11074117765)) (node (lf 57727112241161) (lf 7527136358968959959068) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362498449544) (lf 13690847308) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584161833) (lf 9076428662987640897544) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046286980775231620) (lf 878307491728326696) (lf 9002947957855609290808) (lf 7527046286980775231620)) (node (lf 855780147877691534) (lf 105563719991326) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131956429430988) (lf 1130534357749841932) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107217) (lf 135249326424076) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447049751) (lf 954875276826345539) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 11007123492) (lf 778333) (lf 778333)) (node (lf 17248944352) (lf 1107963581578280974) (lf 17248944352) (lf 17248944352))) (node (node (lf 846763051944411276) (lf 783709903281045528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668560) (lf 138001058037816) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473723) (lf 9076897045045469675542) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 734173610880778264) (lf 7305739405685070168100) (lf 4765048839)) (node (lf 128104447402121) (lf 8855392004271011168284) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 131955623329876) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 107213927071788) (lf 936856480538820676) (lf 95668115988614)) (node (lf 7583834157) (lf 774711498374479912) (lf 7583834157) (lf 7583834157)) (node (lf 48933972254741) (lf 891797947900542990) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 7674737324360576057356) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 131954482479182) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953443865) (lf 100067101294636) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 16846225512) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 112160387203096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 963882476215304244) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 1130534361507938372) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 127554489745446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778631) (lf 878288799225069596) (lf 7674674288259443916838) (lf 10268778631)) (node (lf 15772016811) (lf 8855193846986918133790) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 1130494775062216712) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 7674674271766769500168) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 112161125400628) (lf 1071971067906162768) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 954855485616848936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 16443539668) (lf 9076473702282449567758) (lf 16443539668) (lf 16443539668))) (node (node (lf 31337759285257) (lf 16107044931) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 8855392013067104190508) (lf 417835) (lf 417835)) (node (lf 761885) (lf 891802896575283236) (lf 761885) (lf 761885)) (node (lf 3375389) (lf 101165136543766) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284316102818) (lf 7822131141761518780444) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 55531042086981) (lf 105565330604086) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 138002668650576) (lf 15906709733) (lf 15906709733)) (node (lf 3359063) (lf 13154058308) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p34486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f21a1c35906860d4c4e6527186ca0d844e346ff81fe049a37dc5810b711a1e37f85d10df51a0e34385cf0d05452e25b8583091d27960e080ff2295277693889e5094e2772938c4b3095a276a937c7410b7d49b63088204a4d70cc4195826aa4d313ac2b44f438caa1a6279ec091016d3ce636e86f89e531b7430686f89e4f0c9418f83a084530f4c1ea82289e4b0f441994eef9e723c9276bc0ff02cd3b4e7778ed11dae3b4a792cf251e4e1c8c7944f399e721ca43928f3c9e733ce43938f42a4cf42e485e86a521753bce3f388530fe13bbe7798eef0e4a3baa779c7290e4e3bca76bc7231dad442e933910b21f61c9c85c41f183c200ac14681f0a4cf499c8808725216d499e3948723217d499636e917aa4c703fc09652618122036a92fc09101ad1c4e04880ba8e231c442ec8712a2b706a48ad8568a4a70474929525d83ce496e31b8228a4b30f348e045c187ea16042c184168b7f17042a685be8f7321243dc52578e0a274292ac3f50c1a105c2c484f1225d494e2c4912ea4a30a7c15382790171493e387870d0662147a926c32b0a3d07160d381c4a497167c2dc5249812202e2923c1ad034e02e2922c4cd0dd1490e04880d8a48307a413c8020a47f0db4093523d8c4e1a5a91dc30d041d48e61e683e0a46f004c2f452358c4a10761f7841ca1b34364919c7250e46432286cd0d90e52447a918c6310d2d48be1f7805f083d48b638d8719218504a60228128a457079c31985e88ea31e943a887e1083d48a634e875e9c7f03cc07a8e3e8f331e64913c84d0ec14896320820d24471a7441447a990961ea23edc7db10961d7a910c011002e036290fc7171c15487613b82bea437139490cc8550ff721243fd52178bd21cbc3718568a42b189c3284847874e0f6a395c8550e561d5e3ab8846a42715c4399440587da1012908c84b0fb5483e9078fdf045a3f2a907c24504723f02906c1e103e148163979204a4171af430392069ab335bc6ac871d1ab948261f685f10809481e8c186f8a40b1b7c2b4520384ee025c06b40c1818203cc0728f0a81833a540768eb4817b02f400380c090470f4c41152018b0e102424351ff83460f1c09b81cea3fb068c1e480d103a11f261d9866b0e7111c640e881f0f91076e0d481da88d711ac2a18470a3f716640d18139039a47e628788030f1d04c60d085ab09c206d2095c12b001204c21f5c1e50072183c130820287d30fac1c183e88e9f005c00885a101b11d36001874f0e9947de32c8452a3eb025423a80ba884f01c4213477990921de2213c3f70a3618d421351f383ce0c9c12e8226a3e317cc0f851ef8c021942843c2f107414206840871d210d425e394871f212d47b68f690b721721c7486051eda3da43ec390910ca3db1ca438f9102a3d703fc0b54f45a3d63d1479f87291e5547ae8f58f390e3e3c928f5c7210e3a3c9a8f4c3f503ca011c01051e7899615a223fc60908fe105a8f2c277053920d6425883499df33c46778568a3c7478441547d7902a1f5a8f0c84d0f31477e08083a08f3f010c09647558eaa1e7a04ec1ad0139201e41d8806a34b026406c478ba34a1e2a8eec6310c720b028edc1f700411d763ca85ad0eba20828e4d1c90f1547663ac8790a3af195434b51d58c6e089a8e9c1e7045147460828164a39f03fc0b251cd896e16e23c3c5850f0d472e1dd81c2a393217440b51c7824a047401051c58236048c01051c38bbe1be28e0c2770589070e2c481c2a37f161c27a51bd8c6a46ee1fb8426a373469c2d651b787ee18e421351a3834e468a8dac1e70c7208a28d9c583096e121a8d0c1a723411fbe42e87ee8ee320ec3b84831908620c28d8c6dd0ded46be2c18486a35b21343e851ab8c72089a8d4c83110861f4a3ffc85d0ffd1fce3c088188eb31d643f951a790a220628d2c85d109d200e3ab8802a347162c8d0c3b90389467e3eb88150f3946761db916aa3371f444268804a267162c89951998f6221243c15197829e066a8cac7d1109a20aa8c9c1a9035a03628c8c6f1075e1cda8c7c7b1109221528c6c62f0d2d462e13b82c0a31317343875187a30e1c8c3928feea30f3fc4393902aa30b3fd481887292075460e2ec85df0d2d46062e685cf0d2d0bae1758300a2ff1d6c42c517d813e197c8b5517b8c5e1c3a41fc759107d45461d89150a2f321448b05177876e0f828b0c3ad22c145d61b683e0a2e70cf48b8c395059145be05881c4a2db07a40f583a0a2d709dc15151698e361c647f7516788a215a28b2c7190e2e40aa8b1c06901b145862bf86f10e6d457e8a683daa2bb1f1c3c0c8530f01077606a81dca2b7041c0ed47af90a61eba8acc3f907f615a28abc52b0986139a8aac4c30a1d454e08686eb09ed45462bf86650e71453e0d0857f0369453642887c6a29704b40e0514985da0c628a3c36b033545162bf8736904706a40a681da8d3f1e5c34ec84b0f41037e34e85d70d3d037606e800f01bd1f2e3ae87ca8e971d2c41185caa2870dac03e81510335450607f8020a27f06a40ee513d899613da428c85310a144ee03080d8a2731f1489bc85d0f151e4e40f8792a26b0e1419a5133834e02d43c3c3bb03891d6e3ad87869dcf3b943548ee6a263164c2d641c3834e04840e1512f834e070a896c1a10ae60e9c0da45b1811206722d7c44f090914fe2d8853f0b5d) (ReplayFast.packedGroup 6 0x4a0e0169282a6631b7497b532f8bf6101a996c13b083d4cae2f88844a6530abc106532787060cf2992c3b9225d41d61e781d69f37142483a4f979f2e14047cd4f7b9ef63f12991c4df2629420631492b0a0c30bbc0855053a102418411c9052a54b4a9420f532189ea157c243531f8ab216e2837c5030a0a41ba7e4c59f03b13dee7e485031ef5417e83590690e52417a98ec451013945ce1e89172a6370e5419e5319a32a4b1a911d223258d4c5696385f1006220ac8d68406a5fb186420e52dd80ae0abc30d820ca58f17c432052aba5464aba945c7a104114a0e22e9208a12f425c91a524fa62a18941579096a45b460c97b52258e7a0fa28f8c3d3230f167c89f51858c4e475a8b7c5850381425e3f187a704194206127823520ad27963198224828305dc0a041318ae604c2083d159020d217631b924e90a701449414849834e2792422c61b244921062f692fc856b187415a475180be1d4241dd0972101209e8c391848f771aa43dd481f80a24aaa40ec05f258d20561f7928a9027017c96e48118202049a407c717245920360f091f0836b06840da41cb8346072a0e8c1a303a11f362c5916e83eb07840fa41f383c207ca0dbc1a1036d06e60d081b8836306840d841b3834206ca200c3ed0801100e1f6840283a7068c0e941cf8346073a0e6c1a3039908460f182108413078c104441f87de107a106c1e30419082e0f1820a83bb0f540ee441b87de106a07ec7cd01f91e563e687948f131f343c4477d8f9a1df23dec81f0f791fae40f881c8f87207c3f5477b903e1dea001c7c300051eae3e187aa8ecb1f0c3b247e1902a1f82047c841011d1fa642087e88edb21043b647b190921ec23b7c8530edd1d4e42987528fcf214c3f347bf90ba1efa3dac85d0f69202e41d88448b97209c2e5454b9026152a404c80d0a951f06407854a8f7f20242a547bd9022152a3b7c80b0a950e063e083808ecf1efc1c047538f7a0e0207ec76f01f9023e3b3808e80071d4c00152958c0e4a5298bc5df0cfd4c56312805f0926107296bc1a725ad4b7e02c92dea627161492552af80be4aba114c1e7045149b60f2926ca48b1cbc92241f18bf207c291ac05f246947de1fc91f6a3fb166c8fe5177879a45da23fc3f508fd1e1e0d38786821706ac08546e98e5e1ba2112c1e70449088e0f3822288a70fe422941bf834e06fa0e0c1a70381071e0d381c6840b0794102420383ca080a0ffc1e503fd08060f282008443079c110441787ea105a32ec7310cb90bd60f582f483fb07940fe41d9835207620efc1a903bd075e0d481d6a28b0ed48a251d580de47528f9c06f23e546d603991b4a6230e541c78334a61f132c28e530d828a0082985c6a30d2d0a9e12d92ec85430a841c382a6a613019c8dd530780624812982c1272607005c05b522584724892980c6550cf94bfe032825b251d1e9e3e187a6a4d320a493452fd849e4b8297dc31b07414be6317929b22f54bde317870ca44b078c15886ad24494bbe9118640a57f022c00380daa3ab079c19891d4a553079c194863704454a3e0f392be8ff3214c3fc52698d4a1902902c3ed0be24a3a26bc3ef25dd041e9028569020e135a8dbc073236d040e081856889df13bc934440787da101a107c1e3041d0ad60f192df056a4aa297ac62f1e85496e03781e70662496a979c60723614bb60f392eca5e300940c0807aa5df140c20f529783c64a5a8d5c1e7065246aa976c32723554bae04a8568a5d301b48dd52e78be2185c3568640a57f18dc95f52e58c6e1c32971c6570ad14b8635986408a2f1f4403d45118a2e1442421c06d248520e642188388f770a2c2fb8465259d045e42e87bb070103ee07d817709be00c408b52ab83c608dc95547518a061d4296fc61d093610723a8c3ef047618943a892dd86164aba96dc6dd0e1d4b660f391aa89fb00dc04544f989f2153c27e52d180be4b4296bc58903814b5631486508f530e5415f47a18f521e82969c387057d212e1e58333070a0f820a0c03109be03ec20381410ee71f3c4258772a5a34a9c951923a85370a6c33f523b83c648ea967c6530cd94b362ed85dd00414b2e18e83a0a5930aa406d52c787de0c5494592af25474a8c3f04481890211dc2b445118a2215a2962c1550335213602992a6904b213441285ca844f079c11352c383c6014491dc62324754b061588690a57f0ca411352bd87da00a420351eb832247aa95dc6bb0c4e1a6a95cc6bb23ad4a4e949867ca56f1e043c6522784fe0e823e8d2270fa14ad60dd812ea56700a429252b18dba1c32957c1e30c4a083a8f9c62d23e54ab631386a0a5570abc10652a98fc24a8c10652a787de1884280841ea54b46b43ee52a3902a1e92950c55909094a7e317917b0bbe1a6294ec62f0e2a4a6e2ef86a0a533484441452978562083294ac67f2527177c37b452587da17ec26e84068a47148c2ab8524a523132c290528f89be101a946c31525014a2e3108509083d1d8e03d833b902a1d8a19cc339071a0cea944c0350e254a060f19280a50f00240028164a50b00140b3528383c608ec106922900f54a0630d805b041d49fe2c0927d8b3a16e28d5c073235549ee0a785a10a4149e6090858909ed49de25b86fa82db05b47a981811fdd05b60bf81851eb105a60b6801102d149d68278fd505fa3d8a939c1e5007e)) (q (ReplayFast.packedGroup 6 0x2202966c1ab035a4b32a65c62b087d52f6a5e879ca9930bdc56f54c7a326331aa62c1ad0352038615d80e09af706ac0d4817102fe05cc6bd8d19064e0592a3dc59528f5530e2328404a98318b411254bf8f4208323ddc7bb106652f63eb84049b5b52f415982af1b5952f62b3855d0aaa158c66a82b119dd52ee0d681a901c152e60d581ad040207942e98020a96f0f0c1ed54b5a96a10e46bbcd77045a090c63e4d779aee08dc63c54b5a96a091411c8d76a96b361c1168da6a9670914a58d38b101952be02f8844a95b04e40e640a7814e06daa55c21306d609ba33ac66f0cea17a2a54c3fb07ee147aa53c6090c0e13caa52c7310cb215a2a51c1e903ce0afaa50c589013202442b4838b0389527e2b99402a93b05640af8020a937132c27a549984fa0b12a4bc3f507f21212a4ac3d30b4205840ed5493888e10fc31591baa92315cca3b548f87a605340eb548d8b42053c0ec548b8b42053c0ed54898ae651dc3f985aaa90f12ac2c994858ae651dc3f985aca907032c25581d1239214faa40c64328ff108421e547d8abe1564290547b83a251e68e485aaa8ef0ec405081b6a8eb165455f547384260b0aa38c5770dea1cec90c946e8caf195c229546f898614b427354478af64f8ca2342c78c1e0812161c2c7071e0b0aa36c12125ad1f262b7940b0f9151ae1098338a8d3048427a5467a6220b02a32c1530335518e3028204a7d709cc9f554618e8216ea141c6f1288e213c42a81170f620a0a3d6c7b50f59088e31b8222a8bf15c48c8545d8232516e269810aa8b30f348ba5443a8862152a2bc73f07d151563058200a8a715ec39c54518dca4f5aa26c09f28991ede3a987b7062d463e8c78300a89f16049f8544d821a06faa25c2130581512629a84e6a88f19ac2bd873a86ff15ec3e4428386fe0a0c1805445889611b2a21c7fb09cd510610d8f24a87f19dc33885e8a6b70f2c9ad543d90b64feaa1dc6f1285550e61b383e0a86f1d6424f54358f7a2162a19c6f5283950c627b855f091550be3e18466a85b16143c3912f007a02a408c8020a8570bb4a0ec3af283950a63dc878ea84f18cc11154258b0a44baa11c4cf02151ff63c487fca8430a74a0fc60b0405507618187b110aa1cdaa0dc36d00fa066aa0cc65f0e71505e1db93f6a82b132c28f5413821a44baa08c44b093d503e98f848aa81b01ac01053dd8ba24f72a05c8590fd6169aa04c5772321501e03891ce9047167c41154058a5e14faa01c10f036950064289190a7ff132c27953fd8aee1bbc39b53fb8dde45129fcc7fb09c94fde1e683e6a7eb161499253f38aae13ca9f8c59d0b7506e608a81b8a7df16042dd53ed86da0fa29f5c20705814fa631682228f871f0c42c53e790aa1d5c39653e588a615a29f1c8570fd211b29f0c7810eed4f7e30386f927bb177c33e41fd808607f29edc213057d1f6e3ac849c8ecf18140ff444d8b0a46821f2c58503890c4e1e5836907c90c46028862500f61f6c20f4285831e3b5a0dec60500720802083c54f09da041a09ec03d025e069c0de8568811f07841f787610ebe478434e9211241a4abc20e841f050a0a0c1898311027a1d9c3a6844d011d45060349140a7b3189410644e98f7e1fdc27453d782020bd29b1c06b26c54f5615d80daa7a7186c2f9939ea7a300a40c285170a49481601292f10fa24812997c4e3265d4f3e35180dea79b1d643e049e580d627929e5c3b907c14f260129382a75b010c9d6536b8bfa4daa9e3c5a1227d4f1630292148dc31b8417a52b5807a4ad29e1c611008e080a9e0c043272500ae2f9802aa77f18440238416a3ef02548fb53bd8f8e0f6a9ddc02900f54bb612a92eca7730a3c1d053b38be24eca9dbc5fd27054ed62fe8405241a11541408712a767101c202857509864ec623687e90f814ebe12c937aa52f187c94b53ad84c64dea9d5c5fd08094ea6227865ca74f01a496453a589be4df29d1c63904494e86032808aa73f1adc320539d880a4654320539b80c20244964402b80560a1c906539980620bdc0f9539780b60c2c107539589ce1fec40453938c1e080a9c8c54d0a414e3e132938d80724dea9c5d1e1105619029c4c5570b714e1e01985fd27060bdc9c2c7d90eaa07ca9c1c4df080d4e0601985f326fe101c3e791ad0d3a20ac10682d10c814dfe122937d8bfa48348cfd19f080d4dee3028202a6f30edc1f09377871e0a8a9bac61104014dce031819301154dc601c81fca6df47840f9536d806617cc320882b235a4784202920d08aa0a04944536b8066101c26c812ca447186c91153698c3608fc106448f80a208fc97844898912154424753338d3a4b24957801726654d9e312805f0562124484b534180624d02964c62500be1a74964820ca6cb19e4368536385763e6e31991d293cb0aec4f24f979f2e140c7cd53618042055c06b5319a6324a0a9afc4d50dca042a9aec05d09ad4d6e1b483e0a6b316ac3b78818a6af18dc112535584fe17a29a9c4f1082d41be2eb867c9f2b41bc7ca5349a6923c029a8c3cf07cd4d3e2c086fb0aae13d29a6c4f302594d2e8c09214a69303b47e353478c4e17fc35d8650a68b162c992534388b648229a0c4df08054cfe2ff8650a67b0c740b5533b8f7e1dfa99cc63123754cde2c084f4a49f015c9275223a5ba1adc91153358b061212999c30702d5) (q (ReplayFast.packedGroup 6 0x33467e380ed19a1337e01985fd2419336633c80b88acf069c0d68299016d03862b38d61199a348c0708ccd19be33640d48ce580d6490a671c2591a31337e1cd839103520b0406e8cd981ea338a070c0e10c4e339266ac015246d331e6918ccc8acf0014a7f803f0082008c0708ce907360e442b38cd50c5a34146c582c5044a097466f805319b2331c0bf8d7b00f61d8c3af92111a71331e00294ff007a331a66cc0e919b11d8e677817f0ec61e7266fc0e919bd34160708cd50c5a339695c8d6099ab33946b080e129da0014a5d80e919a933962b3800501c233a46b0820700a23414a7094bb1b5a33943af869d252e08343128df299cb0014a7f803d004601ec0748cc703023392682c00529fe01042b38077087d332631290968acf0014a7f80e10ace10bc01e8041199234bc07a8d049a5f014401f802319d234bc3b091ad01ea3f1c9db8dfc9a5f4bc407a8dfc999303d46e8456781c210bc2b380e10c560014a7f803f007a01046748d6101ea332412e8d351c1933be2fe9398999337446828fc71b764e1c6fe456781c210bc07a8d9e8aab079401f802081c335746668d61034e06b407080f50aaa008c01480271b0e332405f842905323f1a2aac0f501c233342aa856719de34bc2b383f72a1e53140208d7a99df333407080f50aaa159c1fb8cef2a1e01046be4cef999a038407a85550ace06ac0d68d7d23d210a47e38e051b3e17cc6774d7da32635ee0748cda8acf35846c38005248d155607a80e1199a35842aa800500da348c67145558ace03d407085551a5f34bc8c98ce29a5f358467dc39b07221a6c8c982be8aab159c2f8919301d233542aa8cef80a221122b3c0f501c20fdc66680732a1e00f407494c719de0fdca87803f00e617c467480e90aaa159c30b86ad105620bc98a91e10676137c67d807b2326537a677c3f72a1e00fc01e8073298a331c6778ce381d2338a677cce91ac2069c23e80bd050203a466893a519c9331e0748cc68acf4b9c2aac5670aba15542b1919319dd33ee6bd811303e533266be860b033f0a6410240e1999a01dc0cf80e1004600a40138025199212842224cc99ac2069c0d68d87017e0a646be8cfb0c12105c2788d2f1b0503866748d61034e06b407080f50172348c05b8cc905020a643ec8d7f1f8d332622a92091b0d03866b08ce9000a00f46648d8d08aa03848d6920901ea361a664c03f007a0014674828101c247844068d3e81c303840d581a90ec21f7403d80e902e2353c30c841f09fe464c0b38cc702e63322070c1ad0352014c028804d1b36038466f4d8d834e02f26bfc7551019067e6668d610ace15742aa856301d203d46bf819f19de38146918d8b800a464a0cfc61919d235840d386ad033e361c92380bd0046010401f82811afa17cca58419f8c32014c04f8ce9033e00a4973882b105246b4908841d083e126424b93b29aff33a46b081a71be6379c23e8d232a2602f4011803f1b9a0a046bf92e723c620326c3c47d090637426acc4552411207e312881e9a8f195435e86989a73334496f8d8a8d37195431886bf0d3533d68dc873899d335841158d3919ea351c68c94ff1b4e01ac6744d4784a2090c6c34cf59a7233d41158ccd192a34641228c7899d334e412880e919d134e669c822b199a346601f8d189a7333d41158d770c5a34e469a8ca49a7333d46bb822b048618b46c98d358bfe53d2697c7231b19349e0aa81989a3b063c0454d198c160a641004cf59a32350c0328cf5045653fc6f694f29a3333d411a8d4699eb08ac68c8cf51a3a4a3c6ac4d2388fa491a68ec39b072206a43168225268e333492182c499eb346467a822b2a06021496685ff034e06b4a7794fe9a3301fc67ac22b07360e442aa85631b4652d4030806500ce018c15f8d1d1992349c11c822d055e34bc68c9347275a0fac69a843919ea34e427d849b1a46138c5d654b5845653fc708c035011537b614c94b89b47368c6ecc005006a53fa6d1cded1bb23844a5a806100ca019ca698da3045a4d22a77c651248e19e405b54b58456022a708cded1c2253bc0f394b49c230194a5a4ded8456182c10082991999376621b8133045615742aa8563011610ec21880650a3e534c27a8da3047237646858ded2a2a38426d1c5630aaa13d42ae81330a3e368c6cd8d9719fa545628184df02ee27a23e8c7d125e1544e020847b248d54461cd8389034e06b405c80bd007e0a7aa87c1ab035a079c0398020aa1b17b411f8640aa1715fc1da8738aa1344e41ed53a380e64e8aa83c57f0e7154169478520aa07357411c8d429b4f08dc1288da6aa031b0c06f431182f6140c1884ccda9fe32ac07280ef199a018463a54ff995603948c98ccca9fb1174a7dc02d050e17f4a5ed4bd24194e2e01585f3271553e60518ae2a97300e4a5c54f7850e3f1aa7ac6c70ca151c60899470a9e734fc1208d46a9e3350c1588d64a577195495d54ef835606b41fa803b004152ee1cd8391297553b631392b8a9d718b432854bb858252eaa73c62d29cd53a61c4839107c1470e8e1867ea9cf097432854e5893610bc64442c780860b1aa71c6bf1e85538635f9184a9bf013467254dd864e09c2a6dc6bd0c5e475a015c2450055536631891d6a9af014c20f54d587ea0fdc22154d38356069c09354d186521c3aa67c23b030a01eaa66c8b50142) (ReplayFast.packedGroup 6 0x324720555d8c521c3aa1ec3b5229e1e24a1e555ba50e018c0455559aab2091c11d8fc0aab339741178e5a84a7094c11e823b1cc9094e7ef82531cb9555e816902f0d4a40aaaaac5d10ca14afe03092beaaa71d6c64d416b80c605aa3fcc06924051dde3fc8776aaa30874160554f80ca4d5aaa6c2c5057e18ccaa5c065044d552600780b89f3701947cd554789c21cdaaa2c0af053945562969154aa8715ec22f8738aa83088c8da822100de148aa9fc3bf06960f6aa9bc10d2a6d54f62c3943086930d241af834b16150d264e78349135954ee1d48736aa731d0c7fc5537813e06c2a9ac14f033154ce3178714aa6319e415052b7a56e3232a97c679053d54b61d38c8caa57153c28f552980c201a40cb552787864edaa92c7430dad548e0a984230a45548656c93b718ad547e2a7855f0919547639c917f19354c36398827b0741052e0a5930ca99f02d4a67551b828a508a39ac65f0e6954661e481d0aa2f214439c55158afe0ed4a8781b4a9bf0354a6f47c386fe1f0c9d2551381920f249ba550fa2fe4512a86c4b926c953d6204949aa9e744fc048942ca9df0cdc0378224a98f531c3c651a9a35219b2a76c58727a553961e183632a1234129d5c64f2755538e2048488a74b15ec33593a4a9c3027c64d49ed872a0e1c1cd9354933727b409f899aa9bf034c01054d583b6456c0b54ab3939e304409c8ab2a9a73fe481f872920694cf62c38409267a13ca6c1c0651b05533e2c581c6a98f1e0499554c5842a035416154bd85c60b7457354bb8582520c16254b984fa0b22a5ad01f1f8e08cc7ed54b19e063c041198f0ea8e344bca3881c4a6ab45b49aa83a0a95b0b5416e8b46a94300fc79e548380d6089aa38c03d0175514e0e2912f007a1c4aa24c3f507ee10f2a16c1db227e503603480daa807010420b53db85c60b5457b5309888e4c2421e53d980ca08829e9c40909094ede065859b03a14ece20484f89b3f16246cf53ab84264ea6044826ea74b02949cfc4a728894e6613d93a8a70b1ce49c1c3bf22bd4dfe3e583daa6fb451408686eb09f14dd62cc81d0a6d70f0c0e85369877602d41515353826e072a9a4c13f0b32073a99ec55f09094cbe3319452a65715fca3b53299ba2080401c8446a2a345442bf917f28ed4c8e13b829e8d271a4c34a85e8820f157c08352f58c365432977c1a729414b762c99482a59b0144a6752b98ada5122952c24527a54a4e019937ea4db18649cf422980e608a2923c053083948de1d79470a3f31664a5651e9875a500a8dcc03326f9436601893828763041499e41a580ae4ca207ec1a501f9029e1d880a699370ed464d50c780664eaa6a3c62f1a8d425e02f93d89e87183c0ff4e0d80624cba142c0630509381611c92dc902b017440a4dfd879e461a6f9c49b0d52187415986530d2137b686c87170e3e1c7486347cd834e1f320eec1a903b9379e1dc81c2833f182c0cf4c798c1a31e26ecc3f72a1d37460239374837b09940de4dcd808e49b26ddc3cf2915029e2be80a69b5b167c2dd4da38ae60eb429d85ab0fe6527a6cfd12f038a02448e34d9b824a071a6cbc57702220ed40da4d9384263c926c6c57928ed32362be8c8c9b0f0eeca164d8380c20b0a6bfc2170d2a462a6bec5910ae616aa65bccb9196e15a2691d1f9039d34162cc8139039d33ee298853e99d3167c39e85bc99c70f449ed4cdb889615d42a54cd1829a0f4c1994ca585820b14048940c99430ea49fe4c9b8afe06da648c5011df9323605181b6833f00fc0cf4c89805217c430c8c8900f61d843af91ad2422101c29594d69913186401485f10a7214cc95284068d1f194c34742298c7246ec2d0822903b532160289368990346b49b54c79808a4d4a637c0330bfa101a2aac1ab035a15522b3c6072525135e977820c856b142460a40e181c2159c15a8c8d09ae03b463747a78082111a15ac4d701c2159c6488ccd19d235841cd81a7072211f415a82bf0f4e32241fb950f0852008c01e803f190a31c463c80bd09be0a049be47a78ace320426b8391056a528c3d38ccd083232840d581ad29aa0082640cd6109ae0e6c1c882b5058a1afc32a8ccd08fa31ce2ff867c856b1e9c26b80e10ace33346748d61056a31cc364862d19c63d0c316822504ba32046668435190a31e40f38c6f192206ac0d68c9b056653944799387004200f46384c73856a079c3d380e10ace135c6378c91199a33a464a8c7319360acc3568617194a32241fb950f085200f4642932318e132960d581ad0832126c4798021194301042214c73856a358431994e2856b1e9c070856709ae31bc6488ce91ac231f4157805718e632249ec87a50fc20ad49538c9b19421afc97a4c7398fa10a467d8c8519364cac2178c948f4f33346b080051a45135e6668d612326001469180e10ace464c0368c89192201a4639806b18fa18940258ce91ac232349b384d7103a326c3f18ca10f4e18bc9ec82a91a8e3292663c36d04d1159e66394ff0352490c66394ff1bb235842b39247090606b40d380b7050211546918ce91a0a35ec6684cc79bb23584033806500c2333466392470ace120c9a481ad034e02dc140924708aa33a466d8d7b8bfa35ea697c5fd006634ba66dcdcd1ba2365c9278cda9993017c6644d7b806652f269cc05f056934be99782fd270934166e880ed19b5)))) (q (q (ReplayFast.packedGroup 6 0x4d429b4c67926d11cee1d7873aa537176494d477b8ef60c0ab51c10d06055a863d78302a29f001c00b812c971330d45c4941718ce0b5c5e14b89a29e0ee49fb8b8917155a7e8c09300a77b07dc9de52b7a56e4edab4ec0190026528a668c21306d63342b23c3ad2c8d5a6e0fc82a0ad331bc482756978b0e10242465695853a1954b49c60b0cf95a4600c801301ad596e00b801101b559368df8f2909ed58ce2e786f8ac5f197c1505429875a043ca1491e8ac370ed4b0d5599807a049a9dec0b30539453eb1993bd167a453c61a8bf714d60eb4acc8ad90786596c8af962eab3330d45fb8a6b075a593460b83412b315936535857f186a2fdc1d68277042658bc42c82e70eb6319c64d8c8d23d2027c62589f10cf20dac668838505451b9e37384d305e9453e9de9633167a2fdc1db8a6b28b227c4b268c17068a453ab47c2f106695a361768300ad17084cb44c3d123155a1e75780f31fd95a1626f9292ad07522c388568187aa17742f186972bb159fe3789572acfb3c640748e6e85e71cbc17983a0acf717742f18696acf3005c00480b8acef005c05c564d876e595aa90c6f50aee044ca0e5439879650e29ded3bd14d654843c688512c5d54865e195932a415666b10914d2c5d4ef6acc8bc32c9a29ac5fb8c352cb60e9c9de5675875e4cbab39d62522fe5022b38c35522ba47a2b37c1e503ce09aab36c5cf0d415666acc8b3cacd7112c253849eacd307dc05982a0ab3356645fb5667825604447a95599ab3229aab0ec03501715666b1983b722ea599cacc961ca2eb0f3c8ba561d875a068460b89f10afe0bb408783452c39599eb1983cf076e50e2b32c2ef066d598e1e7963d876e0f9a8a7c9f1021e453a8ccc57f2c21453e1d6963d2332453ab30c3bf182d597e1c38ce4acbb12e432786d6acb70d5c61a5659819647e2b2bc3cd287159562be939e97830f2c1b383e297130b845c48bc0aca718ac2f456518c9e1024223564f8d16127aacec385066d4c0e1e9959ca56b00f498192b4ac9b0f0461a5599ab322f0ab24d64919c54ef68bc93bcac971a2432f86ce8f6b0f1c3da9137062e072c10380c3057d59261ca8d92ab6f56dc3c15647a2f21f1cb22c35707b54c1601e930485f70ed417d564385de364ab20c36707d158ce5358b8b2c664caab1fc03d1e791ece0a6884a8ef71dec3d951c38c0e470ab1ecc1713e20bb4378810f060558ee14e96318c1658c2196c32d057d58e613b916b2c6f0a7cb1ac03f26f558ce3c4885b2c5d58c601c8202ac5f45845fb562d8f12216c8c8562b8c0219442ec86f8ac531e2c8c854e38972538ab13c78910b64582b08d61122c10bee3c08851229e0bec8a2561da3d21dfc3c18789022e1ec442d82732c3958961d68579022a06d2a19c57f022a50cab11c7c72c430efc1ed517d876a15fc3c0885122f9587e01b8126ac3b0bfc39c81ed0cbe0a7ab0dd57b22fe4cba9a4c3c726915866378950eac2f173437c517d993645f439c54298f061ec417f4319827e166418c9429039d585630086f8ac270f341f1561190b21d6c8f4560f80120044045560d8afe5072ab9c57f076a55cc64d560b85460a7cb04c03f2725581e218851eac0b006400580b8ac070fec1fa84f2ac03305caffc70518c557f60b78196abf7490c0368061088133961628ce5058157e60078005017557de00d800d016d57d6a7582c0abdf0f54af755f38b0e12342af84faabe300ec24455efaade035403181d6abdb180437b85d90ca157ae8e7912eabd3154ca3855e788421112aeec27d01564c725b3d5dd16cd44ee16082c304fa44eaaf2c13b026e2b4aaf1c7790f1d578626595df881246faaeec2d91631576e03782c2abb307a40f382c0a9470364a5155d780c2490aaeac60b0cfd489e3989226aba70adc79255d18996161c20484f2ab9f175c33f55cd82ba055c01055cbab8e01bc15f55c9878e4edaae3c2c5057e57163198226a3cf161c8f355c39cca39741198e5aab83001406d55bf800e022aadec6dd23121bdaaddc4d30ad156e63c795b78ef206224a4c8510ed5251e4a38949004156ae4278736a95b213c9fe4e91a95a56aa3c9c5990a5a3a421c0c793070156d61d993fcab671e3c3bc8186ab6301a40b255af86ca01e40c655ad80c2022aad5cb9f059e2d9aad4d14d2289569e22d90c6ab4b0f3c89f55a38b0e1212ad0c1112879567e1b2818aab3b16840b081deab3718d43875599878a305aacbc705098614ac09f850eab2b18dc3874b8985ae0b3c5c4550faa1e4caaab9c7892ae5564e1e48ad8ab23153427a558f8ac2154c27a425384a6397c7eb823f1fe156360998188ab17134c28f515da2ba0f6a691c5991a454f869f0818cab1315e4ac455499c2200d4aa4557f8c861b421a4c3492afe2c62ac4c1110369561e0308065057d51060a89440a7b74f6c58c82d3173d5616088946eab07105c9df8041053956062ed85e10d2d55fe1a78365139d555631495550e1d55f62ac80a9013955ee1da8c8caaef55dc3c75579876a453a748c4c31a4539ee73d82391d2155de3bc818aaa3b0ed42bf951caaa7027caa955758d8610faab9c85b0e75336666c829caae3076c034913eaadf022c7088037037d55b61589048aad749840eb55699906093c64b556780c60592ab2d20324be0a8aab1c395053955860448268aabf) (ReplayFast.packedGroup 6 0x4b9c38f8e30af1738a49738ddca79f182c30793cf0c361c946d853cf90824c2e3928e2a9a8f1cc4bc597932f32351c15493cf2f1a3664bc892c70c5e4c2abc6d78d0e5e5b7c3d287e1245e13fcbcd871f25ee378abcdd2c70e521c7c351922d1c354f3ebcc87311b7236dc2f892c724da1a8c35991811b7a372c6e1873f096e19f26a3d7991a8e36dc9e792c6af33186430d8d9c9a8f1cc442097970c5e1a6435192c71bba351c6f257978e3e5e563948e1aaf271cc439781e507ea18442f4862f2f1d5e4638f8db2af1f5e3c394871d1b915e3e6df871f1c355e2ebc58db92f1b1ca46f5578baf1637143948e16af174b9cbc58db70e52375abc5d78b26ce5e3c394978caf1f10dc6de578d886e37fabc5cd950e523692664c2b119914b7e908869d1c0a36bc96f8d9caf1317c42f78de0af0f12dc9df469f8c4a08b40d2869f19bd5e1611c805f09ad5e0e144920caf03015c11c82af09ad5dfe1448ec4aefb12bc3318cf4aef70ee40df4fc18c4e18cc13644d78c36135a125d5c3049608fc7e0432d872a0cb2bbcc4712c4156de08895b72b115dce25a80c92ee55dde33c86d2aeeb0ecc3328cf4aee716542b896e0aee30edc8be576f819612acb71576d869a5882bb5c59f079e076abb4c379066d5d9e01485f7080d5d9612b8e108f330a241218798872f0e5c1c883329eef3ddc74781831c9d3dde0c2817f1eed5d8e2708afe8f431e84174522f8c4a48babb0c2651a311eee232802d0f7542fe7e390bf05fb0bf47b3575f9f863f5c1188e5e83eb00cc0fa575d8b0213cabadc3b92d955d662af855109e52dfe5bf866b18855d5ea0a84cb0a9a13ca112c06504495d563f985a8aea714ec29f5751826e0f1ca3c574f8b0a071a89ec5812279529e2bf85a7234e4512971d4a70cfa1cc4971574d8e5654eaba5c3b726b55d26238853eac8b0e94b2257478b2214bc2d55443a8121bd4a215745875a06d2ba1c06b29811ece1b487b2ab2f1664acb54698b1251a29d5c36b275532260298c88a44708e491141d3878e074ab21c36b2c85546e08d951a9b5b16046d654e78c02539aa4fc3ad293d5d061cd80e10cbe0e24151408f80be023a141c3b305054e0630d9380a66701a499953b580664ed2652d5d919494d86034936082830fb40a04cf58ae233d2b9cc3a72e710bce0d582f2ae7f0f041df8b98932714ec4c9573d87661cdab9dc5951501545e1d49516ae7345740db57378dde2252b9ac5950b222b5ab99c60d082d51ee064947aa2ff45fc1bf573187863412423c3c3108d54660649518ae5f55ec50f572d903216b2b95c00f000a02dab7cd6f90b595ca631c85e89d2b16543bf8781226e20640e880ed0b59039e0738e4101de3a52a01c48328055c9e8ea851cadef5bdc72080f51e155c961678b6aae470b5416e8b4aae43005c00480baae3f354c07a8c74ae3b119475a4a8583ca2a12ab4c097074122feab4824d04a2370245dc8bf05aa22eab8dc3fb0bca176c387851cae330e9c0db4a8583d20a7a537ca8505c629bab8bc60b0d095c5632f80e0ae274b1c8ca9208ae230a241438ee4ae1f32e40778c92ae1b29240518c1cae170f2c1e691b4ae1314bc29a8c5aae0f56846224e77ae0e39dc1168e70ae0f090c11b9054ae0b162c2425703875252da92dd25b0a395b760f296dc93ef028c4fb57018b2a1d740e656ff91de0b3c46b56fd85ba0b5446956fb8baa178c34256f781d203b473040d7800e001406b56dd83ce09a2a01c609280538f619f83da94eb5b741b0834d14e9039e07480e51c79038eb7b80e701c63ad24f4c53b13d1038e0718e6081cf039c0758e3cadf347240e756f79e163a540788e40adeb46d413654798b2a51e40e756f3814a02844fd49e98a5e14d44f449a5934a0d344d356f18c1a1bdab77d6ed1d6a03bc73056ed81e603d471e56eb829e147a537c2dd14dd3f8615982af1fc15ba62ca87beadcf14ec29a8998952f2a5c16a82e314e12a5e54b82d314ed5b9665083a922bd5b8e2ca83c32dc316b48e481d0950b29dc16c8a84adbf08e484b547b879251eab6eca77069e2abab6dc7eb0a7d511e33583b3288d5b660088005025d074e2cc813f03a51eb61e18ad886071eb418156d787960f9aa83c3b50f02214464d9507013e58bab6ac533027256e468256d38de25832b51c6eb2d455b4693981fd037d5b3e1d0831b057d55de8fc8533156704e4abb499b93362aca914cc852452123ab66c60f0df12fb63788bec8ec700a43b1479980f61e6490656cb8b120712b64c36705e95aeeb4896bb0bd15b1e0348166ad7b3734102860b09095796b5e95b0933757944cd554583ee5512b62c0af023e06fab5cc32b06e50cbe19796b8ab7f0184adf80d8ab83001cae056c3800e001406c56c1ac1e05aab5fc03901155af600b801101ad5aee66a801b01ad5ae608296b78dca0bd218cc3c7063106e61d681b89de74e7c779966a837315e40dc56af8b16047cb575643828e590a5c4cb89167a0b9463354cf8776533a3dac1370f695ad6ac3808aabc7061caf181ca9b3716241dd80af1b352fb63778becab6756cc0e74b8984562e241738c66ad670e9418156b1821a07b417f56af81620702b56c3a90e715aae0208712ad534b6c36e961685570aac18b52178c6a485ab53c11328dd59b62e6966cad4b0f1c60b53518772)) (q (ReplayFast.packedGroup 6 0x332c104869d1052123c0778d47196e1c8c690cd21198132de2b2855b0aa6158470a819f196d34860cf8e2a9a2b37843918dd699e717c495e4cf19bee1c8c6f5463b9bee1c5c6fc42098e5e5b346b58ccb04120144678882b235a5e2411592970c36083c18387170c761bbc95e4cf1af1208ac30d864105ae321231dc72f1bc645ec6ef448f8e5e5b32104c05104564a5c104848f01ea381a247c209199617d4397862f01de18ec2478d470e2e33c40cf96cd198133c639796cd1c55123e665822b0c36014410782090bea18bc247863b105248446904ce1a9e65bba31dc0f51c15123e2fa862f0c621cbc6fc87172d9a37da104c22b00a24a5c6658e050bea3214154861b0c7620a40778cf10c6218bc1048ce11bf232cc9468091281a34a2104c5f50456332c30d8e0500a24a5c31d8829105e0cec0778cf10c5e484410783070412016c2478e051c365c3c673928d01224e9c696448fa45e13fc30d935d091e213469e8d1519e601a48f54cf1a42233c465f84290122385c6fa92c926ba01a469b463b8456014494b85f519960824131872f0c7618bc70b87232d9a38ba31dc5f50c7618c4699463b8bea10a431d4d478d664bd2699c5f5190a0aa431d80df0d461b1435f92f51c593486382922e999708241318d5e903b36a4398839d07260afc67586a1249e18c46f742b58e5e1c3438784ff060e0c3a104c20900b609ba104c64703ca181491d82b51a420824398872f0bea17a440e8dcf0052332a68fc6cd1bf5332e115872f19961c3438781551bd6061443e4ccb9b3a37e496187a506764b346f5481d903a332c1cc8393066a34cc3278d2b1b69332e1ce83931b66193cac082c11a8e38c240ec22b0e5e0e2c1c9870d0e1e13fc183830f0c9e332c6da430fa55648ba15ac81d1a42016c0f28c970c0a0ad463f839d07260e643148627066a328c160830f19390ad6398872f0bd231fc3988d1f0c9e0ad294ec6cd194d48ee398872f07ee594a918c7310aca0e7c2ad85531bc6373c1fb92168a2f145c95e4dcb8e521c9470c4dc58e5e1bda6cacd2b1b95348602d826f03ca18143238d950e620e7439783930bd234841608dc51a8f0ac447d4d21ab021b046e54d1f873a0e4c34482b1058223ea40ec05b0c7a09ba322c73124610ad634b8c9c84130e641c9833300b6156c2b0826f176e207432286270c56149c1048d2b1c7508261c983990666082415a839d07260b046ce8df5061f0c346a342b5873a0e4c1608d211a3e0c3c15a4d21861a348469b8d4785622e62690c30d056908261ce839305820e641998d951a4236e46e283150a12082240ec1e507320e4c199805b04de18145db87310e5e17a413783f707320e4c199822b0c9e20746958db51c7634ce186891c9a570e2c1c98ccb87c21d0240ecd951a4236e440e8dc8976f1cbcaae483b8a3e1c42104c2b1172d016e132883b00b608246f7405b90760994115979d0d3a09846e082571b52016c698921100be189484b92af245e4a5c0d282a9060e48ec27f929d1c410826132825704c220ec21683f704565e7434e8dc11b521cc41ce8565073e156c1c9855303ca5e941608e210862187c158820b04120c3490b8e24841338846ed8e130aa61584305860f1c3e388c27984dd0d521b445db405b8e62016c9cb830b252e185410493cf1c4120eebce869d04c2095c115873107260e646a3882b235a20ec19992a70c36381496f872f0ab615846908ccb1a5a01849688d3d1a5634a428f805f0e2a4a5c3178d369a571cc42b2839f0ab6154c0f283f70c6a485c2fa860b0c1e34946998d3b080210c469552d19a5a156c2b08701061a4b44290820b1a520ac499c8d36a5bf016c9cb928d041a4a5c6e28dc905525e32953c25707320e4c130883b06665e74908839d0e5e156c68f97912f32367402e8815083e36cc27f87150c5e0b0496f8cd703b6037241dc22b04ae09846a3882b235a20ec30a861b269a5e6241dc22b2f3a1a74397883b2f2a3814107830724764a9c31a851b0e294a9e908822b0d3a4a5c1078307041a0aa4388873109fe107cbd0523b84565e7434e92972422098491d8dc91b8a5e946dc92a71b7d48ee115979d0d3a4a5c91d8cf31c625e946fc8089242248bc27f822b26655e5612b8d44af23095c1308d950456351c41591ad2f2a5e429a6c25707ee00e4398872f0aa615840f285f50bd236643078db11c1a33fc0c780ff26995e561fb87310aca0e7c2ad855303ca18d490b85f51b4a10c4305860f1b3236846d584011b6120ee41d84272f295e86bc68df4af2b095cbd0483b84ae098441d97952f22017c38f8df8af43354402f8d44af2b36e402f8d949077095c13097a12f2a20eabd2c39304c20fdc13287310e5e0e2c2ad855303ca18c434b85e90862182c36b83e10b721d0abcad7952f475e7c6e45795861a5e52bd0c25704565e7434e97a104163512bd0c2570e620aa4bd08db3056238c431886a0af430984bcfc71f0e3a36fabcec26504ae08ac13088291a8e357abcdc5cd0e195e3631786a08beb1cc439781e507ea18442f444018bea137422d8400a79f0aa43504d478e6215941cf855b0aa607946a383f7279e184490b978ea79f1cc49e78d951b6e186c97392c71b8a1a8c91853cf87ee1cc42b2872f073e156c2a981e5279e485c2f486312f1a5e4e38f8de2af1b) (q (ReplayFast.packedGroup 6 0x321c6cc8065251e1dc22fdc5fb1a991f4e02c849325f91dc66998de28bf703ec69b805b195e1dc43e98605195e17ec08680fb1a6e016c0f2881d2b1e371240ec10d0e621cbc2a9856109f638242718d3b118a198c2f4864316651f4e65785fb0062043407d8d3700b6154c2b087d30c1e13ec40e86191a0e38242718b210cc64c52683d343232a343a40ece011c46116c2718b208fa732bc07d8d3700b61f4c3b88e008fa71f4c65780fb1a6e016c40e845b0d622c9240ec619195e17ec07d872f0d6634823e9ccaf0bee17ec01880fb0e5e1a8c3e986190c824c5441584d909c646b49a18d0c8fa71a8c65785f70cbe17ec01880fb1a6e106402d8731073a1cbc1c58e0108b6230420284410f9e1f4c01c883104020a049678e2124560a8c40e939b1b5132be2fd80fb1a6e1cc43978d071c06182c33e86a3195e380430c8d21a62a13642718d0d8dee3822683cdcb01f61064683863d0879341e2fd810d2b1e03ec69b841900b6341c69084e3118a10f4686805b0e621cbc0f28d190c1632ec2f486430cf9341e02d845d1642138c7158d07268e388a687c6190d624b1a3b8c45b164d17ee02d85fb278215842a984f30bf61dc46878d2a9b871cc4657867c9a57016c9e080fb1c1207946e18605275a1cc43978e0f1a56190c2f486ef1189370e20c84409a1f1dc468785fa9a771bbc5904d0f8086016c94680fb00b64f047048dbd0e4e37fa662c02d298532be3638e0e8ee3016c2fd93c101f634dc398877108b6117465786051a1a346433e86c719893436302805b0e621cbc0f28e2b1a1a17a431686271b564d9c7144d0d918a137470a4caf88ba116c02d93c11a1a32bc02d93c11a32370c9858e1e995f32bc66087251975343602d80fb08324a742204d079c5e124458f477180b603ec69b8b268bf703ec68385fb1a6e016c59345fb80b6116c22e8d0f1a3232a215ac723255503ee15a841901f6110a108c251193103ee6e58211056a154c2b084f31a76376c71180fb0e4e370207dc5fb254e343486c87d50ee2493469886f101f5493601c805b26e534ee10885610aa613cc01c805b0c325e249268de1257a4d7469d9373249a4aac10852bd8fba46b486c8d13254e4aae3948dc6a54f016c94e524d8e4608461088e27249a1c946df524d856a357a684c053004a05fc03d44038e5e18dca68421188060ad420c805b0e5e156c2a985611c26375c70d8619091e13cc70c92a70422342445d85cd0e1a4934387421188321cbc2b0855b10ba369402f8e0d09c61f3c34e9211246a48bc27f922d0e22385c18382110d16317a953c6a31bae384c02d85530ac2110c1f592ff09e638646d2929d1a12138c11c9314a53b00e4946c1951c77583c0964403856a106471d8e130806110a71dc2b52f3e384a713ce191b97183c6e54d2d897a2cf2201c3eb080522ee0218202909b1c5c6e58e18902b12dc39f44038e2e386215ace270c0a016c2a98561056a372c27984031bae386440a8d09275a1c6c6df481589c638343e79211102a34b445d8b3488070ad438c8e27056a1c043028dcb0e4221343ee91ad1bc2371c20193ad09be344a201c0292ece100c94e84551b2922ee11b824d1b4a47cc6df42b59c4e181420c805b0aa615840f28dcb09e60ad445d8e3b208a34640778cc29c771cc41ce872f0ab60e4c2b0862910ba17a432886c90d86385471582c125190ad620c872f0ab615846f1862910ba0ad46cc48bb8ac2154c3028dcb09e6389c20c805b0e620e74397838b0ab60e4c0f28e3b0c521c3c386885d0bd21944a5486c30d9a0cac16083e311764a346d882b5846e0ad245dcda5046e22ea946c4dd118a0b4c47a4e3b8cbe15842a986051b9613cc713805b1c3638d426e8e3b0c4e4a9c354928c9c7719443668e3aa54f190c3168b33046e36ca94ece2b1c2a1c64822528d80b6377c70b8e291c6200a42fb884d0fba46b429290d91a2338bc9e08d10a477343c9e08e2aa3d7379470e92b31c71389e21d860500b64a747138c9f0ca218a464987191945389e3028dcb80b61cbc9e0958f0ded365639886c90cf934de02d85650aa6121c68c84849a671c5c2478de099131c5c717466d8ca61a943364c838e2e327a104c1e50c0a48ea02dc20900b63542104c20904aa09640f2877d0c1e21046af4c6ba35a4acc70948419b96371c3918dbe8efb1cc439783f72e51136e39895d50cfa0a6422a8c6d005a482202dc4db00b6082412c8c9704aa320c39787252d9a327a2fac6c51c4d136e104825904aa136c6e084190e5e156c2b0848f1c461c6c42e8e2489b7082426d85f50c6e5e5c10484db0bea18dc12a97a289b7082412a84db0efa123c6e3477d89b608ac3be8c89091e38623bec61910821df4a6b48418fc220bc07788411962067c6ee477d89fe08243be8d252f261c56397863706621c523bec4ff0e5e20549728de289b7082412a84db0e4a36da26dc22b0412095469980530052322467992091c1a136c69b8829105e0cec9dd861900a6484420e94d70b2e13fc69e872518d6372466d88150efa062269ec72f25c934de30c92c70e4a1a8c6ca4d338c321cbc3e7921129ae1c5c39284ff25ca3722694cda507ee1cc42b2839f0ab6154c0f2871d1b66485c30787231b6108261048d4499971cbcacd420980b60824665848f196f327c3918c928413) (ReplayFast.packedGroup 6 0x1b4470980f90c1e388c27984dd188503e601684a11a6e1a2402d839303ca1df49948da923160ac45d4402d80b203ec15a802d01f208446f740f9841210ec645402d856a03ec016805900b603e46e78def07da17dc3028143275a123c6818df71c1a1f3c2018dfb08af1b3432844038c2a189c314862d1bea37e46ce86530db6078c3a5414380b236e46f581430c521c846fc414380b236e4302802d00b61cc439781e50bd2093468f88cb0d521a5c6fa40f984120ad42018e211bb600a407d802d0bee0fdc02d839d072607943dd8cbb007e115c26293a30c724b64039877d058a32948dd83070c1e490c07c84ff02b6388c0e48d311c26013c0a18773256513166e08e211b52187c1588853030a384a22bc2b5098a08242018e211bb6123c22b8e231b52014494b8c6b0f4513161048077117e08dc22b8da888070ad410480fb0e6218c42fa8696856b03ec02c8403056a373c6ef86450d8a379215ac40301f60ad426245fb80c63472262c731098a10c464e86310d2e1b1465344c5891e016467842b5856a01dc31e8442856b100c07d802d0bda0ad424785fb1c5e1c8c70b423f847e13122fdc7310c621a8434b82a90d46115c1288d29098b014426b42b587ee100c07d87310e5e079426286150bd2183c15a8dbf0e4a389a262c63d00ee22fc01685ed098a46b441592e0898b18f403b88bf07ee00b42f687310e5e07943598641105e0cec2628e170c6217a434b860f0d8a47aa262c02925664c1c26292cd1ad6016c0f2860f278218ea262c05b1b6e36fc6e3930727823402201c0fb03f610c407d81fb0c2e00b435285ed03ca100c64382510c8220a434e84c51b321df4292c60f1a2913161588c8488af016c2ad85610c724b6403992ed065214848dd440381f607ec01685ed00b61eec22b84c518da582464f8525235a20ac97385fb0e2e100c651452580b6324c29287170002328c42291ab18fd13162f687bb0cbe016c12892e7105646b426296091ad61c8c6ad44c580b60e741c582a31e86330470681fd1951115e22b863d117e4b9c4148835105646b407d81fb0c2e00b4352805b2ece131222bc63d117e4b9c414883501f607ec30b802d0d4a016c22b84c58d1e118615482b1274631fa22bd2e7105220d441591ad07da03ec0fd8617005a1a9432985ed00b2016c014920908ae118407488cd167e1a3c346874b1a5a0aa41588593093a13149d18c69279918ee3be8cfe83f701646a8402d80b207ec6e78df10e0637bc3ef8c8b005a093c11c8db91b3a4bfc1f5863a805b016c68c8cb3005a1c0c6f7881d1bea4b9c41591ad2412115434886cb1bf5207635f8691096e1cfc6fd47df80b634640778cb28e07016c68c8cb3087603bc64541fb80b608240fd8e1f1a3232ec07782118862325a0fdc3f70e621cbc0f281fb0c6217a434b860b0d8a38b20fdc1e503f617ec3be860b086208422fdc23904a210c463f41fb8e0607ec39885fb1c52575425c841c8bf74b9c41591ad0bf6016ca2a841d00463562381c05903ca377430584db9a6648c20fdc3f70e6215941cf855b0aa607940fd978b25ce182c90b8e31091e32220fdc82b235a016c0fd8e291a3232fc0168e17260e149468841fb905646b42f881fb086217ec305869109b6115401484048bf7016c70a93070e4648ea0fdc3f70e621594397839f0ab6154c0f281fb0c6a485ca1f860f1c561c8c70a41fb90521a742fd83f700b60e74397838b0ab60e4c2b081e5274618e496c80730efa50fc0fd91bb054632940ad85208bf717ec3658dab08620ac46428c988bf736d41588c850862329a07dc0591bd20824700848f01f51076398971681f738243918dfe80b3107407d85fb00b238043818e0904a2093c11c8c8f1b7a368497f921e8e0709441278c8f07d636f202cc0fb083a34dc3028dc30c0a107402c80fb00b61cc439781e51c062074703861d0ca61f7c2f486290c5a382c6d087032c6a32d2381c1e30bee0fbc66287cf24221d2c381922e8fbf016c30287de903b107407d881d0d82383a40ec7312479107602d87310e5e079420e88390c0a207241cc0fb083210f23b8cceb0472335a20ec05b083a1dc47148d1901e632fa3b8c41d0ee203d464e47718cbe1dc407d86d10072016c9bd4771883a03ec02c8d370d2238a422d86b51899107607d8d3700b2106420e843c8d231cc4b49462181e632ea20ec4910e621cbc0f28605083a25942f4441d8c0a1244398862d0c8619f4310839d07260b0420e462188b61a9c61e441d9b561abc1588bb280b303ec69b87310ee2376c30280591bba19f43638de480b31dc46ed80fb1ba61cc402c86a30d4e48f46ef405981f6374c41c8ddf092220e46ef861d01f601643b88ddb0c0a374c69b805b0e621cbc0f286210d22117c41e8cb10fc2024491a841d1b32012c029805d0c5a520c6438d252d7e053406c483980b61dc46ed860503ca1cbc398881d8c4e17a43efc00d04051a463b88ddb0c0a03ec69b805b0e621cbc0f286210d221854313862d1bbe366432992c08d231cc439785e919aa257c3308de50d82377c30e869105520ac4a608d988c4330f449e86430bd101663b88ddb01f6374c66e849300b220743ef405980b21cbc20e841b0c2a188427f870d1bc5207639888391be6377c31386970d8237923b8c5fb00b6093c12882391b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c06c47998ee216fc35287710f32174c1fb800d07ea10f432782028f331cf41fb83f50f3210f436386c1204640148208fcf08b60a246bd82e31112248489988da8f330fdc1fa8799201a3fec7e294490bfa1a8c36390130512116cad3865323511e663cc877310991e663b98fc70bfa1cf41fb8015001a0fd400d843d0c9e1b1c81087bb1d6a1e6424d8f0b24864c4c925858301711e6649382e311851dce24889648ee312dc4a986a50ee612dc2f085d3097a19f43b8866313011dc68238d630ee11dce2f085d3001a0fd400d81a71a961dcc25b84bd0172223433e8cab08ca35823b9c1a70aba174c2f286fb2e6e1bdc6b4477187f20fec2d985b50ad11c0e0888f58814f45fc05346db87925dca35cc83f0d711a963cc88bf0db600340d7801b0ee202e43b986a5128220d405184bd1d691b6e2f287730ba61bdc36d870310df1bbc8184835ac3625b23b9c77312fa1e66352857f10da21bc41a86db0d4a0fd440c878110a21e64abc8c9b228a542c086809f0dd6197caf98489097225b48a888cb05ce24aa437c6db10de20643c0885119361194a85486f8d4a15fc436c53f0b5a163c2ca85910b260fdc1fd88a912b614ec43748358d4a15fc43686db07ea20643cc883512811b6e35283f51ffa1b6c352884d117e15fc1fb83fb19361e0440c85ad0b1e16542c885931152256cba9886fadd621ba436c5ad0b1e21b236dc09f0d4a213436d88c50146028445348c58d961cfa453c6db0d4a213445f88c5114e161c25c8749119715fc465853f0b5a14d42c9895691970ed440c885127fa23844b6977105ae23d2453c6a5109a22fc462854d0afe06bc1fa858d10da20d440c486d87ee0fec29f85ad280a14ec2ca894510da5bac45348c587f20fd424688c5021a50f4abc89410f12216c8a286eb2c0523161fa83fb118a21643f5853f0a6a13d44a048c5876a0fd41fd914527fa1bac27d8940909b213436d83f50b6616d46a68d4b22b122fe2bf85d30bca0fd4485967323221be44b5885909f21d6c0869578909b0fd47fe47a78bb617943864771896e1dc2352c6a50ee61e9c1da93fd103b21643ad80f319351e9e00681af003612843b880b907ea250405187a71d611a9625083f5103a06bc2e9801f002a00342f2801b109a25ac35289470f4e242c05c80a30de21be476e484dace6242a3b8c5830ee1117e22f9002903b12841fa88b3103a20643c08851106a213464d91452a16027c32f84890dde2502459c58f0b2a22fca5483f72e36058445948bf8b2616444ad48738a5e12c44a2483d8a5e25a240ec57f0b5620f429a881c90a714d44b9484d876a1e044289543193520f625086a5107312ac258893c895312a449e84af12bd12a625184a9129920d63c0885126fa55e2419c4a107ea0fdc21e843f002a0034045864f0a76277240ec4ab12ad1f7e29d88728f4f117422d951c8f331e04428957909c645123b9c3f507f616043b984f50efb1bac08695148ee70fd41fd975c8ee30fe41fa9497090e197c3a5c09f2a391c0e26e84df2a291b6e1fa900a8d4b0fe41fa83fb0b0e13ccad184870dd6197c04f95728d2312e4a24468d806a1e9a322c5f90f310c8619092fa8c77044c0878a108c432bfc5048111134518560278614841f1a74908932d041d187e2f986408c2b009c0bc824700f517d6aba92148acb132cac894148a4b064c0b544e19d1a091473844db87724fda26bce6301d23c32262c3b30cca15c439c448f8772367a230c8232d0510763038f38880717dc66242b5856a3e0c2829018856b140c2808f90842308447aa84dd1ebd084627084df200d0826815824f1fdd03ee2fc80fa83f73c143948f0e828709146af40fb8512090490640f99946324c2808c8a80b70ed48af950a80b3168c39f40018002016c9e1402d9a9235c438f8d5e8003000407a802c8003016402d800104124e34645400183f6000407c83f7005a128469b872f03ca372c07d87230e3a38ac71a8691083a18d4a1f40fb87ee1cc42b2839f0ab6154c0f28e151c32182c38b92171c3503e6000802d00b6387c68c8620800303e407d8d5f0002377c0f2872f0e620fdc31885250bd10006000814303ca1df43078d6a82870794000877d0c1e15842a984f3005a116c2508d3700ce050c26e8d5a8287016c31c8b212376050c391824f1b7d050e02d855b0ac24bb4a824001805a116c358865f07ee128469b805b0e621cbc0f281430c6217a430780011b621c8c6d240018472186c31886b10bda1cc4320882b235a4d0c00093cf09ad050e6d786d104722c9207dc0f907ee1cc439781e5192e327431885e90c1e32da07cc02d01f2321c22d8c970d4e1a2432f84a11a6e016c1ce839308c21b445d48b25056a0b0445f806d251e123c6418ca281f300b435386890cbe0fdc2508d3700b60e2c2a981e50072019c07c85ed0da2050c22d87bb056a084407d8cb90c1e1c8c66042b5964a1a241ce8393058a4e8c5d482b30ee1050e2f680670d4e1a241fb839d07160e4c2a9814304220b1466e93a32f023662108c0912492022c0108119225d050e32f839d07160a8c658845f05162dca07dc05903ca136c01c805b04020a042ad83f703ca154c3988565073e485c2f6802d08b619b441987d72506330c38e884c81f300b4353865f1bb6116c6ed8689005a128469b85530ac2) (ReplayFast.packedGroup 6 0x16241dc801b28e1176e1dc85db26a24fdc34245db817e0a6c25c873e8ba714ec43e43f7a05e403c7868d391fb906f68298241048a08b4841401587ee36ec00685d3037a08042ed85e50e1a005437e89771fa63f9411688d08dfb0da40a68338802b0f3c2ed8015044e0da40a6869087ef06f405f83f71256379c4b5883d001a174c100904f1fa2178436688b7048a40ea2f0d04f1fa21b2c144904287ef02fc250829b12fa1bf414d85db0ba606f432885e10bca0ee44b5867f0e7e0c4c38783e907ee162c4669045224a1c5c89443f787ee0fd4897819508851bf643f88990b2a1a9464c46858bb617842f285d32d7625941fb904b203622a478c44878a5e5222242d1910a5e502a0dec485017e4fb436681bc890b0db42e9800d0112081413843f98326148a05fc29b12fa0fd405f84852bee22cc244865f07f2121c2b592010d091216242829b12fa0fd41fd94690f3217942e986fd107a40923ccc4ab12ae20f42e985e50dfa14d48184485817e0a6c4be83f907ea12142438489240215ac2c5865f11661a1644a85350b5620644288684890b12144c083f7002a0fd421e843f0c9e384224dc49b1e1512a645985aa890b02fc35184a9090a31a46534485817e1a8c2f085d307f20fd42a6867f09091a46ace935a8d0b1ce4a8583b311091a0629d85aa8bf30ee49ad40bf801a006c05d85e10ba602fc340879912a60fd465941bd85361cfa05fc00d003620cc05f829b12fa1e6443986910c9e06f47e387bb0bc2174c34288c10bf11eee00a800d0116176c2e983f70bca0fd49b98369032a1c3c37c84f90a4620f44bb91128bf325941fa90bb1d9e42f485385f90f7523062f085d30d0a0fd446382411181231e87e90e11dca14d41208287237121ce419800d003602fcb7748339066003400d80bb2ddd20ce006801b05360ee44be879907ee0054348864f037a022c7e3935b28e21534b8d88330a5e231a419c5e10ba61a144b283f707ea437c87290fd21fe17dc3dd893d09363b8c9448f328fbf0adc1904799853620e44be469192ca17842e986850da112a614d897d0bc2174c1fb801500361f7c25486850d221e646f88e1510e623cc06c8dbb10651e6614d897d0fbe12a43cc46918bc2174c34287991c0512a614d897d0fbe12a41c583930aa60fe41fa84850d221b1c1f344a98aa617842e9867f292e12a23efc7df05360e2c1c989688fbf1f7c00d86910d4a227c1c595e88fbf32d414d873f0ab6154c2e985e50df21f7a65ac38b07261b341f348f392ca0e741c982c51c5233b424d82b311e51e66006801b017600041fa893d09563f1c6e98799196924f649e866b11bd12a62f085d30d0a154c25488cd1c0532c61ce8cb09917125480a48a9893622a406488f292cb2594493c29b12f924262bb84c30226510a3efc7df124d2306460866b116d238e1b49176918f231c48481ef11c52596ac08cc512ca1b04a2449659916254c67f84a312c933fe8148cc5ab021b142e985e5122a1be4b4c4c8b998a1154ac086a30bc2176c1fb83f907ea24ac645858b19fe5c1424386bd21c643a488786190be233547e38d1904564e740148e8b04ae1a8484982a92f0933fe25c958099e30edc8ba4cd7851235ea66ac5f1006609149ce4cc589562592661c45d08b63aea44cc6a5113132fe1b693ca997708141364cb9a26612fa65bc0e10d663572659cffd2e3a40824bbc91d0e0a25da658c001053d32be29a853e995700041ce838b053d32a6806901d0a063e12653c5e10ba60fd4afb867f0911327e0bf8f4e993b5cc489c94b699335dd444244a987f20fd425084850951323e09c8f8499170fe41fa86c30d765c12644d58902224f82238c47107b5321e25185ac90ff1a9443f4c83a8022062636d07b045a428a635d1c90b5131a60d3858b22b1224625588909887161c27d4c3d821e06225d4c5790de6455a5b9d6250ffa139a246c3f907ea19e42464b2586ae1bc41d49191283a216c1be937e94231294a2249dd84223d624b5c5d30bca1be24b4c73f07cd257e8a694b692b71c147d1446ba65e198c42b87e908d525363a38b8886330bb41a387050631251e82d82371ce525162848fb892831684b75483d8dde20f2495c6a5113d24161d4953e8f93128c3e448e78fe614fa44ac6a511291f7e3ef8d7322b120f637889048fbf0fd46f283fb053613cc70e84dd12d61f7c70e829b12d60fdc1fd88e71079249e1fc83fb1c6e38e42b44921acd61fbc3bf490baab25d7a246c58b016a123247ac81910a25022473c51f02aa5c6a46ec0d11e8d236e46d849b09223c7246dd08f09263c7a466c8cd129a19ac47348cd8cc6199446e48cb856a3e1a462c245045a4252461c59d0a3d22fe1e793c6914f0f3490e488d8b3e16142dd48898bf25e0a426c28919bd20fe1ea948a8f330a343cc48358a9a44ba3d3c2871dd91e6623288dc8ee716541e396f88ee35de429f429b8d4a17842e987710f320a6c2c185850cfa223444c866320421294448429b8ee21e64352883f0bc2176c2dc924b0d2e16743d3883505361dcc82448358bc2176c34b83f7202a213424a88351e112136357895e85370fdc1fa843f0bc2174c426895f1122256c2808509205e3e1c3538285205a070414d912e909b124c24888351e2520fe1fb901d201a16e42ce87a7204e14044bb4835802a)) (q (ReplayFast.packedGroup 6 0x39e266cc3b7001607a40f2801919b22a126e2c583281d092e12595c31fbe08c47e54dc38a02406a456d4b705ce22b26dec5e30baa44cc1dd867d150936de16e82e711c936d6a8396229b1350248a6868498ff166409c8c7e9aa3068c2cd8d509abf12dc2db4d599f2e3e548344d5188964ec26a0c3ad2ce11e8e25b85be86a7244437883530baa179c37c435386a6362400581e903d6079400c8ebd1ad23fd46b58fd1016e357c3d183a103763d7c17b8d4111a91e8e0f38fe307a60f446da435386a608ac6c485d50bce0c1c1b38d591aa21be46db949507a607947e8800b003202dc0f48d6b034e07ac1d081bb1ebe00bc05d87a32dfa5bfa3d1c1e71fc607947e884550bc617742ea81e900260b048dd9017255e1e8c8d691e11112410c241867f0d76401c904903a9b6f0d4c2ea85e70df2354400c8367002636dc1e894a29b6f079c7f18db5ad223c54b7e82af11dd35461a983671aa236826d5c5712e8d35662ea85e70df23af46ac8da18de223526acc5d50bce1be475e8d518de2350616e88fc91072354432810f11050d4e00580191b4222d41a980b71ab10d4e6c48da106a622d46a082e311ad0d4e45a8dab1aa2002c00c80b7116a36bc46b835311a9357e0d38d5e9b5f0f2c9e54dab83ce07947558ead045e3aba6d4c10f1d41369645e85d50bce1be43788ebc9b471bc47e84da185b2233a6a0c1a70baa079c00581e90026179c0f581e507960ee41b483a1011635046a28c770df208c46b58d9f8de222f26c4cd891b3b23ac16788f89b3316542cd8c569b130f44b4e83d111d6079c0f481e51ae60b04b4086bf01e653da6c3c1e703d259bc35d82c09af705f47314d7385160a1c7e64d618c9e59ba481c6ef1205357e1e583b922d9356611581e7001607a400981e5241e0b8c16982e51ab2235c46988e507a61ecc160808b0d865bba6acc2e305a6235c46983cd2d3935460f381e51f8608b47eb4d4d894a504269dc08303ee09a269bc62b25d134ce05280a3143d34c669890c50e32435a698c71b0e424472696c2c52bb224e2695c001073a32c414e86bd122934a600780050171349609f83470e0a0f1c8a44d21aa12073a68fc581081246cc2af84f49a3b095caa54d1b8afa028cb9c4d158aee1dba688cff71fde1c747f84d0f87aa461a490c92119192dce5b9877e964b04345924d0d827214c4a3c4d0781fe44ba682c3d51901340e22584a70eda1fa43ac80f708d2127403b83fd1a0310642214cff8c0246c2676c5310b5533161dc858507ca32748974cb5a27e55c448e4cad8b22255a653c09f01ed32962988d7c993b5dac4b68dfc930351bc4c08d049933167c0ee4143800232c46a0887f028532062cf9187001a076a63fc3c318e756e40e74c6986c60ea464e4be38f022144abc91530e6d2dce89b91fc96b30e9c1b1915d2b112bf637883572e9927b62bc811516e51e4e09c879293031fec3c7429185220a5c1d0497d810a01fc0104977846e4a5a4b9c06b27a925b6048803d001925ae89f8383038925a60178641262a20ac089936e915305cc4544965a04e3c5c0758e6c92af15b42d549538b3a4c3a40ac6bd102900360069140891f0034247493d801a57320a5c00d029524e600694de925700349aa4927801a27b248ec00d1b3d24560068ca491f700346c348f3801a50fa349c00d0d2523b6006949c91c300348e24675801a19d246fc00d238d23460069360919b003492048c7801a48aa2f4c00d0bd1008600680209183230479d849321d9230624884951e5d22de39f8b889167010c9d747d18fa24f22455c577288508869ab8337044122a6013804f00f51c5600084ff0a02140c6c887151a352286397855b0ac22174bc7489f81fe063c01b8c80913300f49da483b8ab61584665883a912b1cbc2a985610df21a1c30684f491231a1c79484f4910b22145a7866316b12216335866517c521fe3988c7290e717fc439487d8c5a097caa548738d8e19fa436c5931b45214e01591e3254920f630c861e9067000441e88331b1120f61448287197920e635985f700660a24a594833851632b23ddc22d048631fa3cccc55177e1a2c63247638e5e18a4386471788b62c1a352c4ab226118ee1e183a70ae63a540db462186aa32722edc00d05460a7c04891da8ba73dfc72f81731ea515562aa89a706ae268a2aac35d06c62bf2254c63b0c410fee006855529fd0fd6004928485370a6c73282371fbd0a6e12882391cb902fe284900e801b0a6c4be80bf001a0fd41fd892b0ae251a442985db234e12a2246c3a72ed9003649385d3001a24e4352889f091a21f224dd0230936403237ed1372e6112364b282e705aa0b8c16e898111f62344476968b091a24744a9890509625d22342c3a506aa0f6a2edcca112e502fe0068938803f091c3b1401b879a462a006c29b12fa15c4459800d0b5a2064428919112290036006829b12fa20e489986a511210036006829b12fa15cc00d88190f0251dc476401b853625f405f84a110d900563c088192ea5003644f85db002a1a1405f801f001a006c25c80bb025a5dea342c29b0bca176c14d897d0ae202fc25086fd102e206489b88510d0a228447093fd06f64edc46f4685853625f405f84a10bb615c437e881910a21a1237ec5ad195e16544554685898a0ecc9fe896c8bcb1cfc9a845db8bb6) (q (ReplayFast.packedGroup 6 0x484a674879895612d4596485f899e13d23a4c27726d111c623885aa86230bbc0a38f2483d723ac0f583110e91115e22b8f47055e4282188c3b7150a07a40f2829d10be02d42f185d50cfa23e40f38311079e5a4443c86bd1bbd21e67f382af1e31217e1db8a850cbe07a40f2829d013e547444d474991d6079442f8a8505420eec488809f0e92226a42fc1eb11d624d432f88790cf20b5442f88f090f30b546ed88f690ef028ca8e485f9b9e0b541d4857b05c61ce445c885b0c9e1f2c71e966e8623197c070916d03ce35146ba82b10d7a35920f5c1eb062224d23a4c57f2c5a326a188c8eb03ce006cb3d8dcb1956079c00d8cd90d7a136a0f5c8eb062207ac1b1887883d707ac3a48383077a2a1432f805a8e9307ac0d781e703d20b0442f88a30afe1d2432f950b10b21d6c48891e905ce21da3a4c1af07ae36c4005801d03ca0a8404f81271222326c3c4885b228a1bac3a49274914706bc6d883a703ca19e4150809f12f215cc0db878112c22064352485f8bc617540f29605054219f435e86bf1bc907ae2f185dd0baa079c0f485e703d6079444d81a707762a1414e80b50cfa217c160892b0d7a35d242fc89b07762a140f481e5053a02d432f83d107aa217c1d488d490bf217c45288a3120a15ec456d5170f8d0c4647582e303d60794457831111360e9ca8387c7119e0cfc6da82e7115a23246688916919f0b9c0f381e52ac22322188c94f0cf22a141c1969d119e35844888db107ae17742ea81e70026179c0f287430df2522c7ea8fe724ea46ec0c8894720363e4c7379035004e0c424a7c1e50baa079c0f485e72c0a0a8414e838305825a7448886bd0d76253c467826d032a1be493a494f8392361a457c3a903d207941dd829d016a2a142f185d50cfa07a40f283bb053a02d4542865f05c622bc0e4969d07a236a446ad4b70f8e253c4288dee915f37ac0f588cf115e33440e1891911aa25ba6f7c57b2d5937ae19f8d87919e22bc1ea8d869bbf3f846ef4de986820bb4b594dcb879a372a6efcf031bbb0ac47894ddb85ce0b5c4774dd3875a32326e7c3c111f1371e1e8833c9acf1afc1614d6583d207ac6b28d67074136de2cf81da9b63226c6d88db706ae24426dbc57f1b6e21448c889109b6f0e9c3e394b7115e208c43c9199122136c644d83a7123236a41df8883126136a61a689189b4b12f49254da1845a091484e4d9f8aee1bbc295974c9b3b15c44afc3a906ae257c8c84d8fa34e5d1a6c4c6fb0b024fca6b9cd731d760a2c1448eaa9a7f36241be952099ab0bb4a904cc1850e4a4a4abc5712a7524c6ad483da921b167429049038a6a255a47fc85128bd23962ca853b0ae216aa46bc53712ad23561df96e4916b36dc49882e111ad006600c83cd1b39218e2ca951888af0acc1588f20803300642ea85e70df223ac1c583e708ae1cfc351886311071bc4488487389724f4a431c5e303ce07946c78db1050e0a246608e2b2df621cc22a84831c46378430d8cd488af00641c583e711d6175400c85e30e7a19fc22b85d50bce1be471582e11219115e2ea85e70df20794332890d0512363a00cc5d50bce218c22b8883116a23941dc83df0df2002c0f280191206251c32f88d50cca243447f86d718db10dc27c48ff887213e2472c1e903d6239245ac88308ae07a40f588b511cb373c1d048b58baa179c1dc83df0df236844a388ff116a0db44724947801600740ca812691ff079c0f28c6c910723ac22b83e10772218c0f385e703ca251c0de83e92c2a34fc36681e503ce06f421c865f00160064335888311fe02dc244488383ca002c00c80b70de2220a69fc1e503ce06f411585dd0baa19424a3c8630772233c33285e72cde58546b0800b03ca00644868903816e220e14582891d8d115e431845712060fa41dc8883128e17540f385e703ca1be446988b5198f0a2483d494783ce07946d08d9f051239d411b905c91071754005801d0bce0794663923f0df2220c6d082891fa9220e0f2907b11063de2481c45707cd220e144888288af218c0f481eb08ae0e8422b83e103ca079c6bb81a70baa002c00e85e71a7e0a2445a8cc7247e368437c88e591063d7a22bc3b907be5b746d2800b003202dcb7796dd0bba17540f381e508ae06f246ac6f11205234e6e38946917b415411c9070910341e411c905a90cb418c1438ed490c703848b683b90016007400c80b711aa234c093886511ca533444088bd1b52218a472c8d50772002c00c80b70bc617540f381e504d209b46ed96ef0d9219fa432c01d0016049c0f381e505b2219444180791c9208b472548d38016006405b81e703d207946638ddf05ca0b6416988e511a60b04b7786c3241d331e0f381e5198d23561dc81e703ca374c46a8ddd037a377ea6688812cfe22f26eec00b003202dc2f18ddc91ab002c009808b077217542f381e507be065437c8da505b249d446a4da58016006405b94cd1b49374e1dc800b003202dc6e98ddf2cde0f7c6f2cec101e640a26efc3b90016006405b85e304ce37761f488731bb9374e1dc800b003202dc6e98ddb2cde37762f381e51d763fcc7e68d732c2a235417c90429bb70ee4005801d03ca0db491f8ebb1eba35cc4414dd38bc6175433f84b92df5373e00580130032069c05b94fe9b9707a40f583b7150a5c541d0490d8de224326e3c243045a) (ReplayFast.packedGroup 6 0x33ba107c05502833584813405d80aa39b403d8f6102fe05cc7fb91f31f21015602a8ebf01e607ca02ac02b20124e3c7e985fd00ca5304316954b07a20c1c03d8f61006a01544f282b7122a10cc0459019028e40cc7c8805d0281015678b820f00aa10cc80c40559f2201540159009271e3f4c2fe862d2a960c1c03d8f61083240cc0a0c2b50281083e9c78fd300f63d848f98ff7005640248198241270d01ee107807b1cda10cc81985fb056901ee22c820f0c5a00ac804843b1cda00a4217903320320ad402991f31fee22cc12681851fa64f4403d904d0ec218048f0869b0ca1083e10793ad1fa60b1c231843b1cd9118e0159009006647cc7c8804f08c61f643b2903302f6090c03d469b80564024364904504862132231c4630d9a4142231c02b2012539c81992b320990b1e10784591cda019401b81950115083e1078e6d0d36083c73680531fee00ac804824d058e279445990491fa6187420f80ef0fba3afc8d691e111310b1e78b820f01d239b2107c5fb00ca5304316954b07a24e3c7e980371fee079c0159009066e0bbc010843b204e03b478b80911d7e0904a7e402b80561e5c81e408f84ca207a015c2c71fa6083c7368437204e40cc23190190c3200ac047882924224d743e98f911e2e017c7f281e712da360475f408f858e3f4c107808f1cd90b1e1078e6d0056120c82684f118f20b1c9e09133011204aa231c20f085a39b2107c02b107240f41078fd308c63e440f280e91e2e25b475f843501e2409a231c02b107240f4819820f1fa64eb47fb818500ee04cc0cd84632032148c15a87511fca096412689aa88371c9c826420f907240f41078243107240f481980530832009c02f8fe5107a3e4415a817b00f61d843af91e124224d7420d861d2092222478b84930fad222615d92bb1112411241ec05f1fca00ac41c903d00ee10d4813896503ce25b471f4839805620e463c8483209920e622c847b01de3afa40fc05f1fa51f867c8896d1e2d17b612a88ba89071c8c819447980be3f920eac0db03aa55a2017d033090635d2015c797207a00bc819802b1fa611e4241c3eb053111e640f903c85331c8c826402f9cda11643cb903d005e3f9402882511ec200ac7e987e11e2e0a648248479208a1acc97a8839105d11e630884790d7e4c0214cc051008e211407785ed1d7e411424182990e2520e619d92f120652036828920b209900be3cb903d00563f4c02390330e461ca48268ff704aa4e4a015c7e11e2e1e5c81e8f61005e091463788a9208a20e441591e10056203475f82810082120c38948399cda017c7f2903d048a20e480c883d01de1ab475f9049012225ca41cc05f1fca40f412288390c720aec32a86a0915339b402f8fe5207a091401781ed0d6622243ce91e1067620ac30f88a90c2e3e4482489e529ba4d8a637d03d18de4784415808f848a17cc21b902724da023a637c245005620344448ebf0502411424192888fc31e5c81e87e11fa617cc12280e91cda10b421b9019204e1f4c94c926c9073412430b86ad0c3d1f86308804701d239b43f0825704051f860748e6d0f2e40f47f28e050f4a1f8421690190fa610dc813481f9aea40ca3cbc7970faf10d4813479788723582047c42d2031017e0478e6d00be40643cb842d20111e5e3eb8797204d1f5e3eb8f17011e39b402f9019045a10cca7e903d1d7e186c35b936c8faf023c736805f20321e5c8139223086640f23cbc08f1cda017c2189018811f023c81e805f0d3740642178458811f1e5c80485fd00a2017c80c861b1072023c42280f5208a0aa4824869b204d1e5e02f901908c710a422cc0f5204d083e2159018811f08b430d8c850d3a361a02fc08f00be39b46c281f38876409a02fc0f5204e009c047822d086a40242fe805f0f2e1f3c444920d218e411414084551af1017e312805f0d3a4a5c106904905525402047d03d03e639b407a80ef011e409a0f9d03d0be652bc312822d1ada361481381f3005631ec3cb879d0d3a48443eb8e05246a48bc21b8597201253ec637846308b2353426193cc83e740f4047cebf0be6189402f822d1ada07cc73680271b0e1a7440f8c851e2e0aa404880db00d23e44107808f00f5361e01385f30f2e20a490682e10c8107ce2f98625045a361c3cb87cf1052190435186b3208a10dc804803319be31bc0f9828109b21bcc94a904c9b0f1a749cd8e051e2d3616312822d249e3c5c6c2903d0be649b46c0882927363afa6c2c22d249e3c5c6c38ebf006a4e6c3cb87cf276a36126c3c22d29fa361621c90089b031adc63d4d798d921a0a6bac7291fed35960c0817b1ec225b47c84d6181ea39b26a8c5590aae4804a9b95de9a8b198c6a8472b8ae21bc4395919099b312dcad14cd386d21c4228bc0290a2d31ee122938a9753527c3f98ca4950b0a849e1848892f30d5c238497783764ad2439c58710e50a4600082908c430e94310496f822a2ea2336c5ed0cd90cb61c6832c92c30194bb241078aae041a4a7c05112ed17ee01b85fa928f0edcb09492b8b024ffa493c5ff1b2907d62fe81f4922f180479c48af871e22ba488c673273124160008d7891f300046c048f7800231ea478c0011b0923ae0008d9091ab0004669408f845a023a467d57129a923261e896ce917308e49c041078ac6041a457c39d124d229617886e89147)))) (q (q (ReplayFast.packedGroup 6 0x5b2a23ec04326f511e61dd81c488c70e348b8445f8d72215a22ccf9d1f4614047d0400b801625b220dc00b12f910160058d048807002c64043ff801632721a9c00b19690cee0058cc48613002c2ed400d80160032163c00b091d0a66005893c8297002c0a5425f801624e212cc00b1239093e00588f2849b002c3494231801623b2107c00b11c107ce005867483d7002c46f41e9801623ea0f2c00b11a1078e00585e88043002c010401d90e6157caef40198a9a076a009c4bd0b7d002e00981f30032168c00581e9003a07ac14088b503c60b3c47783d5124634b425580190e8617542f381e50df2083c88a8cc70d7e44a20f9c01903e6078c49641f383e6006411884bd1b7a22d2118c1f32626004a0f3c64f04d9004e0f980190bc617540098dbd0cfe1d040f290471faa0a240f5401383e600640f38012841f1bc447e41e783d60a041a94013923217742f3870f003e175437c81e7002600740f28883209e083c0f5874302de1784114c58524f9083e7f183151f1d07ce107801983e60062107c89b041e36c449a420f83ca1d0c7ea81eb050e0a24a8e420d8e0a007a0f9c28103d5078e16e81ea83ab1a2c46e414199863ac207eccb31986117a07dc581097a16da067c5710d49023e25a977480f715c4a05940880ab0bb43a9404f83f24c8a026c17d02f2398a017d2d92e4d00ae36a86550dad00a603891ba803f00bc736845900aa3f9403d802f1cda00ac8048029009a03a478b806b003e40f441591ad241211548f081e71ade35c40278403109a3afc7e98091248600fc06d83d51272492405d82b707760e84082810100bb20d40ed404f894201547f2802f1cda00ac8048029009a03a478b806b003e40f441591ad241233cc414921103ce17c46b6904500ba1afc8248617009e406481990d91ec203bc75f924312da08a202ec0551fca00bc736802b201200a402680e91e2e01ac00f903d105646b4904845503ce17c481990d91ec203bc25f8ebf0122490c01e8d0501b5013e2ba924729ae126424b84c301de4ec2026d03300f6007c81e802b20124b9c82480551fca00bc736805d208a1ca47fb808f009a013c78b8f91064e4d8a047c01f207a1c8c82687291fee01547f2802f1cda01ec0159009240a3d840478fd30c1e17b2047c0290512191402fc5392525017600f802b005e111c22186bf29b101560159009005e39b403d801f207a17c430d8051108a412402a901900ba4b1c6a386a329b2411202ec02f1cda00ac804801f207a40cc02f8fd303ca014403d8829105e1a7419d8e05277603bc78b8d651d7d0156017801f00563402017c01f207a01547f2805f005e3f4a02ac07b003e40f4015900900ba186480c8431204e40cc02a808f208a116c66b8fd304ae080c3078298811f007c81e805d2066185c824801f207a1c8c406405d803e40f402e86a30d5a1acc35b9049208a409c828865520661c8c8268607102a19f202ec02b201201ec00f903d00ba17c4320808f204e4c6475f882b235a03f47e9936d01da3c5a047c02b2012007c81e85f1105646b420384d9105248442189033203243649ae8f611f22063c44f80ff0f3e3f4a02ec01f207a00ac804803100663d847e982572782413402e923280f7007c81e8251048a093c7368fd31fee01761f5904d003e120c81e4055803e40f40159009006a00dc01c8ebf1ec23f4c26f8cc0803f007c7f2881f206601547b093ad00f5015602a8e6d03e60174313904900aa39b42199019003e3f940159009092248d43ee91ad2682116c22e90452ec23afa02ec0551cda017421990190072007c7f2802b2012023c9d683eb1ec2413470687cf242248bc9b982b4811f3fdc02a8e6d0876409c02e84332032181400f8fe50ca241443609049092208d4664407b9fee01749e0841a80bb0154736801f011e3f9202ac01f1fca08dc02e8ff70056402400f8fe52066033c7b080fb1fa6098c02a80510fa217dc03d40fb80a217f411887d0819f01747fb801f1fca4eb440f407ba68e411202ac01f1fca08dc824903300ba3fdc00f8fe500a201547e993ad1ec24bc43af869d129d017600f8fe500564024014805d0f4a0cec067405d803e3f9401590090052017407d87d880bb01547e9801f1fca08ec028802b201200a402e9019085e409c07e85c30bee083403d904481fb00ac804840508b61174822819f1d7d017600f8fe500564024014805d0fc603ee3b280cfa59a40ca046c06903aa579202ec01f1fca08ec9578309212e0aa440980551fa648bc91a805d208a4aec4a7904880bb165c028802b201200a40f18d6d0bee5d9c20284c30aea112c02e88090ec2200c966850e80f70aa400f8fe5257655b202ec44b0b2e3e440f2802b20120fb46b684c307fe15d440488030a1e43647b0805d00861d3404680cf001a3c5a02ec4c701fa336a02ac479003f01547b0801f04b23f4c12f8e6d04ba3fdc0f380ef1d7e01ec3b091e100ba050203dc0e90c2a1f8202ec02b2012007c12c8fd304be39b40778ebf005209747fb822b01f6337c822828108fa35e202ac02b2012007c12f8e6d04ba3fdc12c8fd3045609343ce833b1a1240642178140803f0b1c7e9820f00ba0154736802b201201ec7b08031048610bc80c80530c8a007c69790451fee413436494e6858f015473680ef1d7e00fc9d7424d848e) (ReplayFast.packedGroup 6 0x16240d381d9227e25ac118839325d51c1e29a88708c83320c2d545c58fb6171444e45c98016076a2e2c5c512e9171e2c987c88b8b1f443f188b10b4215c42e289370fa625c43a589128b8b244c2b885c90b8e17143788afd06ae46440a0870705ce21544058757105a1cb417186409003164c4ac47f38b26258a3f1c5950fc51fc62c9849c8fc7068c1f883f30ae24d623f0d52903ad1f761ea825f03ad1f6e3e8859107e60fc42b88d5726b11f5e2b88d8f232111be335846e8fa70ee41e7835280330f3c00c93248fa303ac4bd47cf897616f23e0c583097616e23d2d5790afe4cea3cfc59d25211e761078021082a13d2202c3bb0f0e02a489780af08091d2e1f683f328121bd490d44678de640c2075c0eb097a25fc07584b712a2119c1d4857b0e951e5e37989ec8f2b1c4410647658f0253823a5c3ed07e212cc331942f265d03ae075876526262272075c0eb11621d2c2c0924a8e97119c07588b112e23284ad0885b10f61f2c411848d1235176e20485db0dd64cf4bac865f0e9648023b7c34d2dc9129637587390cbe4cf2235c7fd2b11119e252893708ce1d942cf85bf09ca1cf4235476581d622c2233c0eb08ce22c2364c73d2c7913a62cf85850b79129607584a1096e24dc4a883ed07e222c4233857d014611a43f687892af5119e19d889c81d703ac25084b7097a1dbc4a8897f05ce119a075c0eb0b7d0fbe0d183f307e2152c3ca81ce81e312f493e40eb8ede03c40d183f30d9203ac39e83ef0b0a468404f897f12c613a44b8879d12a215ec2528d4487df1e7c44e40eb81e21e7c49b80eb0eca15ec2bb888b07de224a3b2c1a307e60fc43df87358f8a1cd21f7c3a9096e160493e94e5112d03ae0e481a3126e0fbc2f3857b01d60f0c1d487a5027205f4b8187c5226e4edc4a8879712b10fbe1e1878d0f8e073cb81817d02f20fb41f787648f2f12dc114473586c65c0a364c79f03460fcc1f8810d0f821b243cb878d10a234542f3857b0e6a0ea43d2c3c306c6348239ac88712521e9448f84b70812577c05a84f90abe236437594ed07661cd2364c10d0f3e1b223e0c3ed07de05dc0b98765a01e1d947ff47a59252347c48f479f83460fcc1f8857f0f7e1dfc8f489128f2f073c1e189368ecb10b473146b98b06357a078c0f10d7212f42df873d126d1ae607881a30d7213942ac858f0eca1e5c9fa810d0f3a25c4274c3ed07e60fc42bb86ef09d11e7689984e50ab212dc20494ed238636223cbc4b703460fcc1f8889d0afe1efc427950b0cbe53b49fd89708ecb03c435c84b724dd11ae4a883b507da25fc259846a8d731dbc35c8765094e12b44a54765927612cc4ae46b983460fcc1f88467123e24ec435879f0f2e1d9468a87f088cf068c1f683f307e215ec3df87e508ce11a4331809f126611343ce40f181e216fc1f683ef203610a4805446b814611aa078c76f01e114363df94ac89cb160c8e640f187ae13943a084bd034614344ba852b0d7215fc2bd80f08d730ea40d183f307e21efc3e2884f296e1c9ca9d450d87e60fc493f927d12e215aca1a8ca081e321ec44e895101e225c2285c3a7256d139643d850b09ca1d4428689670d72224c4aa857f0786068c1f983f10b36152c3b0c795276d1ae62c2927d094212dc3b2450d8a1621ec35c859b0a1a256235cc58109ca0fb41f786b90ec21e942bf857b0f8210242ee8dd51bae436c44b859d099653d4211856908a2083a3e0d27f12851e9635c81a307e60fc43de8859232249fc483476189ca1ae41eb926e8d73068c25b84bd0d7215ec173894a8d730ea41f983f10f7a21648c8890f265e2402272c1a307e60fbc1f884e50ede1ae425084b70f3e249448f857b0ec11e7e6f3879d8f3a15fc2bd888a8f3b068c1f983f10a961f043c487590f2e24ecabd888e8f2f0fbc1f880cb09391ae693f897489cb068c4ba84e5094212dc3b286b90edf166c4b1476583460fcc1f783f1127e25542bd859b0ec3032c3ed87c089cb13944b8475f8cc6542a272c3ed07e61bbc2bb84e50ff621548a2927d0b0a22723a8c3ed07e61bbc2bb921b19411d3637595d08a1b0fb41f7900f1ffe10a493f40f1824249dc2ab95de81d70fb41f7900f1ffe10a4216901d1cc603c40758eb710863c32285c87b0b32068c1f983ef07e21d343b788010a1a142c09981a307e20fcc3de88590a961e243b787c70d721d441d483c32a761c6c1ed47518ebe24dc3a889708ebf0fb41f7900f1ffe55e4216810d032d1d360d186b90af61d344b847519bce22723a6c3ed12a210247ff46b98aee1ae2364d3f511391ae61f683f307e21bbc9fc88088d371684a0a469380f20d640c6467f8cfe03340648acc8cff2ecc0658a9c8a2f17f428b4675918a22f232ac277070a0bbc14f916b0c2b00fc01044fb8b1207ac27d460f931a28bc5268a3f0c030d5c69f45ed93be5c1c52945e98fe6374a2f3c3f107e61dba2f1c3a5021e45740d845e1876a33d22eec4090b0e0484a34801d2642133c26681f30156106c32184468bb7161ca8a9145021a2164aa993208bab14dca0488ab10b215143f588d68b870d341a88347138d05061d493832a7503f607e81408b6f167c14c81da8aeb1bc43438ff48a1f14fc2d685950a6a2b42263cd970a6e239a24cc6792339125e28285011f39123e13e809c89070084093812d0152)) (q (ReplayFast.packedGroup 6 0x33c40c885122fa541c4ab838503f21bac3258cd12a361c446969245049922262b8888910321e04abd8c48905715c452b882b234e1a9248dc91b185d1fce4a882d5144a2eec2bf8baf0d4a206442887f292a3290c6178c210ae21a9440c885122c22f524a5c94b129f0b74619494b81d6222c5c3894387aa09dc1dd892900ba1f7412f814b2afa44fa02ec14502320172409c0eb1286253c4a5881318660b9c1718c6114ca2ce44a880cf18a525461d48819104245f43e5838519a22fcc60982fb2c41253e16e82e11861204e89984bf129a1d14409902892972d941738b849287250c5ce82e71779250e16a82d7186124fe1d681b688cf14d4233493d8ba24c5a0b7c06302dd24ee69492429273197ca8f4937a7be582a49ac38329e524ce2bb857b188124b609181988c972fd437a8c5a80fb192c03e94aa92530eecb624925970e0b3c5df49238162468a490cde718aa12ac2c98bf52e1201ec62d491f84ee1b1436594bb053e1734101491d8b16468cb579325015604640a587dc923715c46108bd51233320c35249138ae216b48d3837e921f15c456b8bf52c52218a483c3cf279524064289161155123f61d983f28ebb16543ae886291f7047c057977a91e70d447d148ef8196166c77940eb93de03ac3cc82dd170d23b625e86fa913b227456b48e185ce0b8c59c48dd877e3052456c72f210d03ae3cc80eb110e2b5c4568734917b2b5c456d137113b4edc62a488787862b5a40acc53276e2b52075c0eb102a1014533919917e910162c2840481d7221c3cc400381d6000a412c0eb1049172e07585ca87cb0eec1f2479993de1e6461988ad102a299c44e88bc91b30d9c5e083851b2523461e683b704ee4b2c8bb48bdab42316a456ca67115a46645ef48ad917a205453388ad0e7a55ec051877f0f0a1db43f488dd15ae236489b88d1076e2f0462a8b3b0196129c03c80f691bf197c07085ff076e251c13b9259003619c412e862d2906078c397832091bb55ec3c287e901460f3439e859f2c7a02f446e810f1d424fbc09548dd97ce4e945aa48ad98921cf4abd877f0f1244dc42d88dd014e2b5c5c388ad0afe0edc5e0883d0fe52376051873d0b3e0f3cbb5963d017a50b400386ff1d42043c5fa48d998aa4e945c348d1982a572462a48ad915a23442cd8baf180e0f249a948d1aa3247fc5cb40fd81fa32ca462c59b0196248245eca6718ca586c62448b58892122a44ec4b70bb51e6640a889d18661e641f780dd0e7a2b5c4568f188f331e64632913305c22e1a459c43509e51e6640a879915ae11341e6809f18ca312462a857b0cc6166c06587c3273e2e1c3f282770fde33943448d4c916305ec7c9479995ae037406f87991e2622b606480cb175d22a60798e9e913f10f431a9308913b205419d8c32913715fc8f448998cf202d4a7148978cf2538a449c25f2bb9223e05a95309117221c61948898d4a3152443c2d5177d219e4338a66902b20546314883abfe007a43dc687206121d68be8819019d21c606a825890d7164c0474869895612c461c486798aa521c5c34861813e0434375865f081257ca40ac81513dd213625085da90872efc16b8c64902712ac40948158a76205241ec2d31675205640a84ab18a920562b888150a7d20e61d7977c906b164c62a44a5894a1cda31dc63b105f039407996e2905b45845fa482ba32228d240fd17d1031205640c885123222fd2409c4b518a520368c88bf28fe746445c847e38a7615c432047e1811252aa3edc3d51a1e076c0a2825e87cb16141f2912f007a0f4c2db8091230d1f4612786548f7b0f2c1b393ca85571e343c787530f720aaa3d2c59b0d1603448fe91d91a991d46b6d88588bcf160c25d8ce88a970de419c43f3a7fa469c48143f181ba3c621f7c73d09b504c6206949281d703ac3ed8131126e1d444b840eb81d604c449b83a70fa215cc0d083f307e20fbc4a8854b0fe61f421f7c7d10fe60fba2a5c7bf0efe205c4278c9b2a8616b21f7c0eb076a1f442b981a107e60fc43df87a50efe205c427810d193616b48a28739013e1284375865f2a7904c61f78131116236ec4ba87e101d61f442b981a107e60fc4297935887df1f441f787d101d615cc1f983f103421fcc9ac41318fa21654075857303420fcc1f883b50f4a152c3de85e7021a1e2442c8819036e451439c85ad013e550c37581310cbe12844a8953d12e11f6e3ed87d08fc31f8c3e847a581d606841f983f10f491a6e1e196e487db147c371852281d703ac1f6897a8b930f3c2d085c9117d06eeb5780ab0162052c3f0407d8106590c03e8020824b06ec09281d900160964036869a901704dcaf1474b8b4208c40ef4707915a1a121f6c3ed113917161d2976c816302ac058802088df070c1c1948a87df14ec43d43ed8b8a0fb41f8857107de1c1c2c4853b10d21d2c297919125ae44bc43a8857013e0eeca7a87e910ce11bc435474b8e0e15c41f983f110d214bc8c88875109e1d2c43081a32dd11c1e29d870690131bc40a043ef87de1712400c04124a90fbe1f787db8a6a25c21f7cde7126e070c1d181210ae20fcc1f887db034616541e183ef0f7e04cc3e28e3d03311f6e0e183830fb6522c45847e38b2220023edc52f12e9177625c85dc8f930d040a0474b8b42132c08e812503b24bbc118802108461a6a0ecc5a10996) (q (ReplayFast.packedGroup 6 0x1a9440c88210f021f2ca96912d091a2a8c0868aa12bc22a9cac489971a4e0dac1718a7290d321a41d2835717062de43e291372a4e28125c1cd9d13f92de6a5b8a04946314d42384869946221a44fc4b6596aa15cc5b286a5103220843c087cb2a5a44b40868b792bc22e0ca4f85c52c8a0b8c4ef8c0507820b9c5938bab275631325c1c48d292a2f225bccb550ae62d94352881922f22d542b98b650d4a206442893fb17dd2d965aa8beb16f245843be885916ca30fa5bccc4f11cf589429a88e696cb1d6c6e94b5596aa2ca40928a3a96ab049452d477daba21df4af04b39ace6313a4bac81910a225d2594d45f234e033a53dca7b2ede2ca240ec81d2321105620a80b309112cde6168bd92c4a292258bc2e305aa2bea57ec6f117dd2b5601f924895a72b4455685d513392a16059966915092b262088442955306acadd4a9d807601140cb496d92da02b40104a8d888a10fc301841694cb0f0cb2241c787762054466811f038d298e1dd912e94af1654b704a438192032c5d649cd8cb2271604c84528b8727142e189cc938b170c4e2415b82c6056c0104a3586e63fe24e2c36306ae27124e6c9cd06ba2f1a512c6f10dde2f4a50dc351160928061dd81a707424c3413b86a093db205423c49e98a9e4e424f0c5cd0c5219ee20b84428ce719ec33981e292db25b401049aba6f64f0c221498d81da0394774497f85c60b4c5d1497d984e03345d144e78dde139a4bdc4210c8e10f24bad45f17b1143e255850e8bab044c2ea4973896a12ac62c49718d4a309a4b6c8cd2639259e13b89668dd31344374496b802e134c9f24967877655124b1c0a90a89257641087cb2c8915160a98544902b02a440a4125824a25744b183c32266259c2b789df0a764b7461f496787861654bb789670b5620843e5964517d5259ebb7853b13cd259629a853b13d5258e2b883bb038604944ae83c30b2a5dbc6278beb0a6a0e944bc495d824a16548998c1d0ade12c42d6881910a244cc60e856f23222f623b8c53b0a6a27822ebc3bb0a9e134c23c912f015e04b2287c4b1187d0496899850f024a2674562853b096215bc29f881910a20d4e8c88aac824b143c0ec8125292a44cc1a9949506e6168c1b1953886a7277c4f589d1139612c429a8341074a1dc20ecd4950b4244cc1dd81a7099616249298d9b03b20d4c977912f090600341c9806d0ad2149c182c4530bbe175c38741258a1e0eec1828c2d0b1211e4092912e860b276429d9133183a12c429f881b0eae1de440c87af292a2f644ec8bff06a20bb408986f306e656bc0c6872d060a2c7403b863d03da09c24acc2d51771255e1c795711199215e2d083d5227e076c0ac825e8a1f0eec0e1913310ae2afc5628ad1096215bc287881910a2328242bc85717b2250c4aac2d51725215e89983bb0386255441087cb29160ef4b22885692ab25542c986a5120615bc6224955987e313c2588cae90af0eec0e19133185a3074613853512651fee0a9941a88db14d4236454582920082257c0a9053911b6257856f0dde198c909885510ae21643fd87e90fd6169c2a3854508da513495c4951829204640cc494f919a0e824a5c02108365192499c593094601ea492c4230a3d036e0ed8159117e0f3cab883bb01b653cc00384832ef52486054809d0aa211e248fc34519a907666cd81d8923701b4010490f879658f2480c321115a0934160480b878e202a470cb3705b22e0a46ec011000a04b245ec1731ed1227601b8e3a911709f40f5488793d2318a43ac21d1b8d219e25b8843881210fa41ec37d286520ae48881e2902b02bc01044618b2603343458d4c81d703ac0fc8461102a20f4912836d105520f62308b8705c23192416c36d244920564a78b868c970f44a25446183f203ac23083b70c960f34a2c86c918ca0b9459d480da3060bd2325c1f901d61184421873d27da20f2230c64b186611845338887113a1e34428882c88c303ac0fc859f11160f544068461104630cc325801f0f82299c46e88671891192e44581f901d6101489991cb0c9624cc619953b109e44dc443889c901b222c0fc80eb10ea30cc1738ad5078622f453288150afe1e34428880c917b16141dd9133239644bc5f98933164921d6687859f07aa076c069814b10ea07dc4a1882318660ea41738c1314ca0d346da487591c22c5c1728c3090cf15fca968d1b0f121c6c42d953a8fe70bb41a3943283f3318c07581f90fe6249443383b928b220ae5c382d916751fce63187f303f222f41db8c5510ea20aa45ec1f901d622f4678883c917b243c5df483d907a2efa3f9c7f318c520be48f84be8fe703ac49081f983f21fcc48d882f14c62b4c62883c317e24edc3c691370f8a0bee1d482fb296d20be2b888bd07865dbc4178e951936295a45eca011592033c4808818911315fc31d47f383f21fcc61982dd151a2e0c5bc88698ae25dba409c7e727491fce44587f303f21d2461983a905c6204c59b8ad3188e0f0c5f88c510b36032c9db8791226e1d643e2966b0d125a2c608834107b5204e619888b0fe61d240fc8571110e5cd443485ad117a205a3f9c1f918660b9c6308ad50ae25dbc62941f981d6204c4a587f303f2222416e8a1b17062de4067881910a245845aa4889985e2d945219487184107e648d82e318c609dc1ea8a67111219e459d966918aa) (ReplayFast.packedGroup 6 0x1dc629d877090f315c443c47718a6a5b9c3ae89c08413009c092820901ba16841e78dbb257e338223ec1791f5d0fb621086290a4508260138125076e26544ed84ab096a12c406096f7006a292c5398679015a27741f0838d071e0a7c104841b0a8a516cb05847d104d08260928995004e276c1db80c12dee22fc25584b5149612c453989dd07c20f2c33c8e112ab6019c10486c10c9210e4321891115320fb40f14209841210f4204877093bb19e41db803513ba4dcc54a86c10c9210e4321891103c6134454c84330a3d2a662a692a0952b483c9b2966d040529ce1698ba494970b4c5d949dd80ca4f649ad808a93b73c2c45f8b54932b009c4ca84ab165d26560138125117e15c41db8f0b2dee276c9ad93d91fb60abc4ca49db932240724dfc395021623324dec57115322bea4cccf2301ca3b3a43cc87913b9265657980cb14e1264629d89908caf026432b497b879e36eca4a837507c1211601c83f90c47080c2b2c5d123110fde356902284af5cec2b885ad10322144a2f8aed0eba29ca02bcf2301d239fa013c125076e08ac01383e1071e0f3c1e580dd00b2193c02b84a10d961b1425c82a3053e07dc3118089010210dc218825707ee259440081cf2c3a159400b84829003494c40a4623824a0edc1f0826f2e16188c5ef88268c4704941db83e12e160f3c1e584430c46073c6948b908c4720044134057824a0edc1f083cf01ba5bdc32786a30796188c89986792a1a3e6c02b94ed081225ec22786a080af1a1c60a84ab00ad188e1f083cf01ba143c31145658aca15c44b28ad28c472d5478545cb89a21c3a147c6230ae2172c563828e8f5718d496d46d984f20272329c03b006e13d2322c06300ce5052311c86328be2ab22f9c53b1339172ea2f8a948947108c03a428f819626fa0f0c8cd061106ce1368fc123a5036e78a80e91cd5015e5f58b3914b5009e09283dd076e009c02c81b300ae1b2c36684b90bde036c06e95c10b95036e65584cb06ce0db41db88bf01ce544469481cf172209b40fb828f01720e8400b88112d6e1b844f484f680af06cc265812500b2009c1ee836706da0edc32780db01ba030434680570cf25434ae895df10e6499437f947c80af5bdc130825b0c9e17bc35e8057095612c45ed89db2332292a02bcf0b203e3f6c7e3902300ae17cc42241b3824a016401383dd06ce0db41db857103c2128436586cd097217bc4cc91b5084609b40fb81b301ba596c2d084a2836722fc0d945ef810e098492845cbacb61684ab884a392ae0c220f0c1250d0e1a8c1b6864f01b60374b7b825b182a12ac3b881e0839f4a1c6948c068367135c07396e7013e16543ae85ad102e206489b8781094606dc0d9837b075a073c0bb89bc83c303b478640db876e168406d41d98a4613448bd40db917e076c0ac8ce1010e09844ab823101220a72013c12507ba0d9c1b6822b076e0f5c14081a722660164351864f01b6162492981d9225e071440a80dd0096108c04084432dee135c40086cb0d8a32ac311825500de148caca86d9132a009c07482b31cca39ac72d8e6705d217bc30b81e10ca61eac2e540279c823c047888ef702f6009c32249959e2603a4734462384560a04136828f0742514400f86230e3a3f7a311c623132a52fc17449959fc2377206dc12500b20f741b3836d1842128436280db01ba2594817899505663c32610c12506da0164343864f0d4644cc1ee80db01ba5bdc12d850f182b409480f8fdb1e1617bcbc040db8b42036a569c9950eba2b4a4cac99513852b568ce8ad5053d2d5660a80c916a9305656780cd153d1d2e00b80092cb61d2a609d6370545304681582391fb9301eb3b816497e7598c0924bf1931a3cda5f3c72f0ce632aa5efc19d18f2110a5eac03b2e652f267e38bc9049208bc8464bc9a17208cc83f4b8f9eee3a145c790ca978f01ac030826e977b09dc1db9421233905b60b68e471cbe060c7314bbb85ca19fa5d7c5cd20dd2eb62b186e693bb2a043ae8afa89c7277481884e31ffd2e765cb91070d5a44425cbc6a90d6644225cac1ab23bd2e468da925d0a452e3e0c08f68970b26743ae89c28dab01e4ae1402b8daa00ac3504a99970a2a024cac53f102e44dc4ca859523fe2e3c2ea8b94932b265454c4b858b2a31ac43149a19d1e03a47a0480d879a0edc92c88a7101a460c8c09227118d20361e682772b8e4964008880c932326843ae899097070a8c305829c8baf132c2eb4b79915a19ca373c5610dce0e825b2c021102a02725aac0cb17692b1e2ca85ad102e44dc8ff8b98924309e44904995952a17544ca4ab1a31e1cea550c5732b1214dcbaa4a7b8d9652041274a298a6a30b24b6c0dd12d9288e4bf8b1c93ff10f401d84449333111422186cb277e0a840209250932f18d4314844491cf132c28e8071252121a617382d505c62be240ec3bf156d18ee17382d51789128e29a89ff10c6288a24ec2d5145112362c9844b09461272092c48d0c760494613463b96aa15cc3529179103112365ec8125824a12342558a5b0c7615cc40e463b891a17162558bea891b04945b288690ae618ec24685c511ce1a9440c87812a5a44b408695e11589239e2b9863b159d17162b9863b11ce1a9440c88210f021f2c8969625293e1714086899915620b8c693836b14f5239e4738ac6891b15cc31d83a7154a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c12882cf004e15bc3ae896508c2264c2d087d30a7614d44db446192ca0ee423085a10fa62e342368b8088c314fc40b87ef0ade1d745488461151125964b289692c3614ec4dc49698a76261a4b2c53f10321e04abd82d714390946013825116961f0c5da42b1814a27da128c5cb12d2094415885a10fa62592158c027131a164c30b8817226e47f42f942518772009c4c883cf0b4256940ed949528a60ac42a782509323009c29f881910a2205c89b898d23fa0dfc549498d8ade1d741678a8892d3009c05e89691a663ada4b4c53b0da50ac680e90351fba1b14158465b8cb6114a158c2b1205d25864c289a9022a268a4a7c35d187924c616782d71719196e32d83a0921f270c4f391fd133924264668b6491bf1b1c46f45e386aa178a30bc56f190d0fc61f8861692031ad45cb48018776200245fc529195916de1e985b6917b102466c48a98a5a242240ec3c3103921e601380ea908b0184708482f84ee338a083c561020d17c62f8896885070d5c14147d1874e24c23d0c3c31a411d2e1ea8d2c895305c425446e787820f0c54f44718ae20ea423846e18b262b3a13cc27904f6114a2a3c91306fe19ac2a393e28da70b3c4dd46ad82222f4a338c6631719185e2f78ba105c22d0a2f7c2d7059e2da22e5c0270b1b5c8c24cd7251745110616e8b7c87f30b745ad43f185ce0b5416e8b48863703bc72f403984ee00e2189c2770b1a52ea0fdc0e103f65d0217ecded22310be62ca83f285e700ec20b42e982563d7a15dc6450ca6022a149d6b7129d09468da925a824b0edca1c402b8e125a3a013c125004e505c01541dd84a208dc84f41a59afe09dc12a821523ca4c8c40a82f3049d057e3168440805706940138125076e0a4cb31802b00c2057cb18956480570494013802b034a0a4cb3182bb0cf212e436b86d303ba10cc21c80b3015a2a6448782e90a8a562c20d42e9aab64be429142bb824a009c0d296631e322eec43c429385260374013967c856722f47d241a5804e00ac09282b307ae0a0414980dd07d2037c78c81a520950ace33c965c8527009c5f9402b824a009c1db83e707960f3c1f4802b20960a4c9f680dd1e3203b40749541205239bc7f38431108a10ec80d920f1a710a4e0138125076e0f9c1e583e906ea00ac013904b024a0edc1f383cf07d20f5c14083f1034b08ac15980e91cde099c12d903f1fce1ab430b87a103490a3e794949a84af172c29141b387da1942015c125004e00acb3180dc82bf480c92f829c8057009c09283b702be00ac31392bb0d4209ec151829f07d20db4b1a402b824a009c0af81b307d20edc18980df25f200ac1fc41b3824a009c0af83b706264fb4a138dbb0365057e0af8627257604941db86a104f60a7c1519635024a0edc14f80270575057e0138125076e5b5c0af41b3adee0a6c250825682bf04940af802706ea0fa20afc027024a0edc17483e902be037c2f786bf25f200ac1478125076e009c1f485ef041216841e781dd05261b9c28e415f824a009c1f4820925360be41db85a1079e1d2c0ef96c902be06cc00081f7129d0ba6013812526a20a3a015c4310c6200aa147c50f05d214ec29f881910a2205c89b828f1e810be628782e90a762682174c57117090aee13183e883bb26344548bf080b30be417e4027824a009c13b83cd03ba36ec1748059093233940ee82e9024a009c02c8499076e09dc33c829f0b4619c46dd83cd05761b1436092432b0e0c6c366c36d04dd19c61e68277076e4964453863317ce1cfc24c86790d8a02b414f86710073086c01c83fb074119c63198d1d2ded0ba601382e9024a238c0ee42e9824a009c10481dd1b760f3413b83b70b46516417496c324422ef467287d105ea17448c1858d84061af414f42e9876e516413b83cd24b2229cae386332a96001441796f683bb049401383cd04ee0edc2d181dd0d9a467414f82e922ee52541b38ce52c724f0c39f86c52bf61632174c1dd024a009c2d186cd233a02cc13b83cd10ae339439f86c50ce212ac6a982e88ce32644567458d914e2584b7b41dd824a009c1e68277076e168c10481dd22ee52541b38059062a5b0c9108d2b177a240467286770d8a1b0414f831ba78657ea18ad259114e0c6c3e841dd824a009c10485a303ba143c39f82e98d4645dc1e6827705520edc1eb828106ea08ac2c696c3244234ac1d087712d6e007c338825500361af436283091f0a3f6c02582e9062a4a2a338c27723ca4c8c35e8ce48b1b09dc1db9259114e1af412a829e83bb009c092820900b216841e681db02b222fc069885703ba45dc13b83b70b461b9c1ba8967061207dc6bf8671049e4794229872f0b9201042b483a10b1a1b8427c499193ce303429d85712ea125ee13b83b715a91f463e886950e7d1f461e68277076e489c1d086970d7a32aa3b8c06923a11b3633c873e8413038466681fb8cbe544201cc2f1043a1f42013c125076e009c10484a1007236ec06e80590d9a4d6caa08257241e0a6c6088431108a2d540fd4623819a29e201cc027024a0edc01c897b01b900e610480590d9a049401383b7117e188c1e583e100724e8c95483270a4500e625089910536483c6088437086200e49c993730ae25d5c3b84623804e550401382090942049402c88bf13221b3414d920f0862556c01c86230a4526462b889911379) (ReplayFast.packedGroup 6 0x66a603ca9322a22812053ca93014e28125b0c56f09621d7256fcc1f11fa2d824aad35b14b9218609f8772898b13145c945c58bb2585a262c5c5004e13144aa8bd9079e0edc07583e126b6334c00f8705179917162e284c510c236ec075859115be28eca428b5a95bf2184262890706da0b4c1678ade97cf028c0508b4e90c325545ec45e18cbe2f9a263c4b9094913162628c0710f230545fc84b513965d4c40c8781002a14ec51d8591098e529c2f0957910c2326a60acc0710f2272c00a8a3b194a2064ad08bef09722fc2603c9cb22660052262cc0713962fe45ad853b0989301e6038c1196b628eca438bea980f272c4aa8bd907722efc07583cf002a468c2c587cd264a53cc2b8855911fe20644288c0710e6197c39c83b316b5301e93188dd2ad5131e51d84c717dd0ace159817f02f23d425f9ce591d0a05d47274bf18b0e1e04428957919364514a85810d013e1bac32f94308ecb15c425a85e10b5a197c40c87652a3d24e664d950b013e24e25f3c4492d2d2f8e2c8852f29122f725efc68b184d2efe12885c98b164c942e481c4974b027ca714b99869a2e9252ec711003e2e643828bbe8a6b14bc29a8a5c97bb2e1c3828b5e97b731243828c049777164c52d4ba58e0a367a3dbc4ab14b50abe01a8f3c855b033c52d42ab8a5231120e5c1a3026e0aac0e582af055a1eda3cec5870f392e5e0a396648a1b15dc2864249870a4c9a085c385021508f65cb823d049208bc84c423da0ee08f482c4b97a19a418c1199084972340b473381811eb92e167ac8f4b02f6391a5b2c07102cd04a607f812884430884199488782e2221a5a1c005024d09e613c856896830e3c1ca836b066525be2e69181297522d632c88c68fef0bbc08d9422837315e40dc896f0986027c3fb88b50f7d221e2998886952b09fc8c648838e22220c60b498d87a226323d4c7a906791ff62be8d40837306e43fe896e921f167c47644e78986139a286c4c30a191d7e2618d1485230a444f88a950ebe243c39e9416921f243c4ef4aed8e7a598a487caed076e1cf4b31963d071e263c487857d0f1a0ed43c08851036e027ca0c82a2967315eca1d4aed867603745aa89e7094e12f4785475f952a27c414889df15da0fbc3af4aed93762b4e16789c2955f0d9c9124a9593e22a5455789d915a6277a27bc58109ed2b4e2bd8ad3133a10144c7952d15ab1e2442d916113952b4e4af89ca958f0ed45f14aaf9496270a554c38704fa51c254ac9c113b129e692c8ce52d862ef23cac79501d529ce00f916520621c7481d4a4d8d5e40e2525c2d513b127de17389a693bb48a47f3498b9316274c08a89c691df532c22345558aaa0d6c938429193e2277c4ee89f305221d7c9fa810d077215ec4dd82d1138648e419f82db13621ef44e8943b13951d7e4dd80a7131d0a464ef89f305220bae16b89c285230bac4ce833b05210bae13b83cd0cc615ecb0d898f089a027c0e48ce513ce1a244774291a2ee0cfc13b83cd0cc603841db898f076a1d7ca8e8855013e1ec48ce829d139607b414886f105d501561d7805493bb27644edc2e713e5270616e89ba937b20543c3472b8e0a1caa4dcd7212bf2059a4dbc9b7145e044c52649b7821e04445ee49b3878e1c1469149a9a71e0a8200ac01517ca094400a87d718911ffe3bf87ff22a924ce09d8139155d244e37a96a680730f4c1dd81a904ee00e247fc59119d9195603c959e8b530dec646435384aa507a00ac251002a03ac29885a30e8640d201cc039115a19dc127824d2aa106365ca812c807309dc1e983bb034e45ac14f8cab015200e41d082bf01aa195200ac251002a03ac128856f031908363828b0e831b0634388820d0fae2f320c6c5310b2216ac40c885110361de40c687bd0fae2c0a0c6c07906ca06340c5813906a5005612885a91a6612c400a8a67143e16444894015802a326a2d4c56f10f214c425885910b5220643c0957b11d31f5c51d418d831a062c0868133003120de3ca8c0c906b1e5455b482597d622a462746ed8e0a2ada347c13b02722ada330c591106918761e48d0c8c2f12d4a42448d91fe2062236cb75290e30fa128c251187e033c40c885128be2f92128c25108da1f0c12889e688db009c4dd42518a1e11b412882dd004e0dfe1738b8c84a309441bf802708da1a8c24683a90c2e1102246c56f05524c0c06184410b261a9440b88190fde2144b35848d0c3a0b7447496ad2a7619a4330868f106e1bb4412446d8a1e26a41bf80270b4211b45b587d30a762e045be893316b526a601389b30b2626a24d9c56f0b5a20643c089132e5d26464e6899108a51a062c98c268c2f164c30b868110420efc1a5937e93532df40538a5a86ff26a41bf899c93530dfc01385951376268625889128a7f19ac548437f8a7e009c1bf468192262d7a1bfc56f103221441bf453f8d021654258853e932b0b7450f421f843e0b0a29fc5f30a7d264e5ca8482932309fc160498d84264c6c6714987800200e24b4c55506b249c21bfc37f23222d6a340c56f0d012596b5088188ea32aa401045f19dc23a8c7628ecb1dd63b6c31282330be1000e00187d88b97164c5be425184a2172c5d544c5896a1d4426245cb84a2009c1678b748a8f5b44907425189620944236c0a508c315bc2a3425184a2009c4d9975310322144a2f8b4084a3)) (q (ReplayFast.packedGroup 6 0x296a03dc4510b2a0dfc17c83ab1bce01ec24341bb88125d1449f810d013e22fc9d98607037501ee03d84a505f210242ca85730c2e21342d646178b0e20643c08851112501ee252857305f2161c03d83ab0efa10242ed80eb094212e42c885ad15221d9464e445187561142252c3ab06fe0be46f38a1e8757185c1d584a50b2a143ca424617894a0be430b84b90bb522fe9d995df099a1be23dbc7d701d5185e25289b3094a0eac2ca8616894b0eac1bf82f9094a379c2ca89a114a5129617c88bf09720ecc2b884a510b21fac1bf8de7075616543db85ac917f0dfc17c8de7194a0eaa047c595011d224e49c8ac68dc35c447e343ab85f2224c1bf8de700f60eac1b6864f011209c46e68447094212e4370948513fa1f0c4fd43ab875615c445f919110b21d6ca4848bf85f20dfc6f3807b05b227d2449c37f05f2379c03d889306fe0be403d86e11bce3302449ca03290e2b322d1cd312089119e4778651088d0be617c8b8105f2119c2ca8b5b11ea240a243ca1f090e168a233c45105f30dfc17c846711262fbc2ca8687117e0db42fc8c83068e15d245fc3b92da207be0f78da291270be403d8ad088cf0be44b885711466246452a41ef97de07bc59a42f980f61a1c23383b305f22ab2444c59107e51fde60f8a9e8f4f1e9c145977e8f4f1e9c83947ab83fa4dc40ce4747982a06723a2c06b193d1a06acb8bcc8a830d6c0f7863f20ca1d9c86844618a822f321bfc68116d60dfc05284b108c10dfe1bf868118391bce30386f88d031d1c34085950ade1bcc3a283c312b91bce2b7868105ba1bca3a3c68107860b741bf8b4f2c8a1f1489b93b716d91d1625885ac8de75dbc5a8468185ba1142330c155228d12660658c3e88df1644297897886ff0dfc5b5846f0932177403d837f12ea19842b886a515bd19860678ab889330dfc61b807b06fe51d4047437f88de126416e85dd06fd126616e866100f61a042ca84990f8a44dca93890316ed12662ca8a6509311a06545856d1511198616e807b102e20843e58a93226e0f0ca9382dd2c8a2d422f4c8f5117d172e1c1965e8b8f308454f45a7985a59cc5ec453587922e8a24cc90316a5051e0a387f688df11bc5248c27290e2daa237c07b132a15cc2378caf152511be4ca8889132a01eca438ace88db44dca938a5a821706b4085445180f62a4a1d5c07b1559040e09781ab020506eea8f91be8217161c2b484510f3901ee08581bb01d601ec287846f0756172c2d18a1e87571264050846108d9042e0dd80eb292a01ec0dd810b01d506ee0dd857107562d6c243848487570eac03d81bb1bce0b7460e87c3184d06ee03d83ab0bba06ea243c4b116e90eae24383ab0a1d121e1d58591090e14d42d1c57316ea2d6c2f485ac8a6b287c243c591290a121a1d5c07b090e21342438573075612162c8848487570eac5ad4487943e0eae2c8848711d106ee2c881bb075601ec6f38535011e268462645358b461d143418671208d126650f8a5b0f86294a0ddc07b0756070ca368121070a0e0ca8d81ba875712642d18c5b0756164465944998756164427f85a319660534a4787471f2640d428185052036007c220c63525d10eae27f830717c5052e7d991030a06439a0a2c7dd02360662085c5a1029e132c28f927b0f56574203dc10b00f62e041678bb8821701ec220805d1702313c3e18c4480bb5abc02e81451126052a02ec3d50fba076c08c805d0aae042a03dccc700f636ec41f849880f70eac07585290b22143c03d8b5b17d6171c5f243ab8ada11042c58cc70a6a13fc6dd948b292a3314514868116d6309c1c18bff0de60eac255912f05da0d1c2d3810d12c914d666384410b1603ac3309709098624742628535264a04344554cc787ae168c343874307f21bd4827491d923a2f6429accc7184d110629a844114632e044b8d487189d14d653084418a6a11045188781103222fc2b680eb1b7625c2662cbd91b762fd2220c5350ada28c43c088190d4a1102518d6251b1a2d6a29aca31177629246dd85349463331451883c114551a461b48690998b20fc33085358a6a3312518c4c5074a2eec2b68357146133263828a3c998f12ac03d4cc594761edc03d4c5b86d2515a395cc5b2e12303c1a3872a998722bc32e4cc18c2e2812659ccb316bd32d609f8a3c814f029c5624cb39832185c51e4cafaede2df2338c67116e906d61da878110a2551c0da4cad8112066a56fc59515bd32962ca808f14d92a263528a8885630ac4b798a8694af12ac0658a56993f4b64113862d088931be96c8c6f044d32765638818990f01a4aed4c858b2a1b82505ca0b069a28325f1c711003e1c145f18a3c9907303c47e8b5e99030f1c4e84c47988e27ba63dd2d92a9631be31b852298d716bc34b4c63a4425b1a508c663142131868828fb50a0643a2629d1dd25d1314642295f083af0f54ae581d698930b7457441dd83ba39ea5f9c2c3057e189c45742b385662fca623c4ff0e22495c00f427f84fe0b1234acfaf0a12439210fc695043d191e323864d03c518c68db86310585310676080ef1cdd30f60778eb684af095c28f4631857e460c8c08631115d30e613e931c9367521c62c45a593be176c4c74541a69204fc89b8817280a5d1c2a085a5136530c664f8e56985f193c2224c2195b60b445494c1f959e1a2c56d4c158016) (q (ReplayFast.packedGroup 6 0x9c0678a3a827f14bc48e40cf879204fc1e480ce828b094443c83b7103e35f209fc7d710f24664b0c89ba819f009c4c78bbb0fc5023e4968144804f04fc00a825108e21d240138b5b011e0b745ec408f804e023c09f801504a211c45f585930e922d6c15680eb019e0ecc298881b07e61de42588bee88e3009c09f801517f244cc5f5886b16b5023e0138aad04a204fc047802708e200543a483f888e3009c09f8bd90a7604fc1288015011e1d240138b5b0ae2165423885ab10322144b9e86eb0a0e57440754507804e04fc2b89751179a16542d5881b0ef204e432a87bd160511c60138aad011e1654128813f002a1d240138bef11fa2d6a047c027027e00545568bf9011e44cc5ad4027827e009c23887d701d615c400a8b252bc1009e013813f002a094423887490baa0bfe16e8b80804f0bfc0138471098f0b9c28342ff81d604fc23884c705fe141e16e8b8c898f0b9c23844c585ce2cfa258c3b90b164c9448387cd24a6043419f958d0fb912363d78485abc25a8cae84471827e05c423887d70f320ab409f857102e2321424685f30c8111c65948c26827f04fc29b88590fd6033c4f3446186ce5922155d68b049e339400391e51706080a09fc13f04a201ec4a182ab22662b12155c13f04a201ec4a184b1155a121448e413f92d615c4128807b123a0aac2388461179a04fc3b984b117c9118623082aa88e35dbc28796e305c6030c4178b2e88df09dc1e888ad049a093a230c3c308de2472155c2ab08c217e46134461923a13146f3847108c1131660e8bff09622182238c07b004e24742f4872a849f09dc1e888ad231608744c3824f053d0aae0d1891d14ae12ac06586a5078e5c0440b82ab089630742fc8c0485571fbc2c887bf0a0e1fc2128c25108e20aac15680eb0fae1312238c4c704a311c412882ab098a28ac4368bb4898f131c43c858c898f14a4238801504a20aac2628ba3176a0e941aa84ab19f6206441087af0f961a141be858d111e5ac4a67447188e2247412889c288e3094427f84711386094403d83b712a911c62948471098e09444e1807b04a228ac15584c50ae62ed435288190f02374c5d5893f013e225a294c251178a0b9c5d1447188e2131e12884c712e2270a263c251107111c612882ab098a2ee43cb8a2a855b36ec2d642518556131412880150baa0ebc23887d710f203ac263877d0ae20054156881910a21d3439b44c794622982238c2ab098a094400a8471055613141d782510ada14a430b8571002a131c61345298556131412885d50a5115b62b6887905aa17ba2b6c97304a20aac26285d50a520ebc2b880150b2223fc16a8817184e25f461b85ef0fde593c67a80b50bc114a616a8c2c88e311443db42cd86ce285a128c47104a20b344c782ab098a59cc4f587d70efa27ba238c2ab098a0f264b2807a859b0b344b8825122661b4a166c2ab098a09444b589eb0bd227bc2d689d9059a44cc4dd42518556131412887b685570f241558a9e87930aac1e48471140a267455680150baa2ea4568877d15ad11c6155807b10f21f5c55643c9855611c41e4899d155a00542b885d5075e2b4456784c7819e206442884c6879301ec013887905560b5455f85f910690aae15583c90a5215b42b780eb04a21df4515456f972628ac5d489c28adb0aac1e4852910c644dc40b878d0b8e161c2b680eb099615c40678ac714b515b65b085710eba187425085a48a5301ec43c856d00f621e44319137102e36aa1e4c2ab0a520f245c9848d138515b63eb8b928a5314a443c8863226e205c3c6885100f6239429bd45f139514a62948863226e205c03d87d711ca272a294c2ab0a52379c15584711132171a294d13316c20b5460e43c980f61ce46f38879090e2e4c5d58ba30ade11ba155c2ab07921e7451543c9855615c4431947b0f1a0f242b8947b10c61e343c08a6129222e04013970887932144294853710f201ec0da940913110aae1558b93177217a42ea887900f6270a155c2ab0792218c89b881712d615b40678c4e8adb16542b688d714ae279a155c25101d615c41558839972617a45dc42ab96c20aaca3d45c7802a277c5b089c288e311c456d85c708e2228c55645c790f2171c238c471178a20e42388b93178a228e25a8484907321e436dc2e1169511c61e484710db620e42b9856d14da317c39c89f30a764b7462c48398792295c62c4739914601ea238c59508e22e4c5d58839178911c65b086db18990bfe2b88591074a00541aa853111fe533c05a8471103204341be87af10a20bfc39c81ed2c5d25c68e5807a92d744cc03d425184a2009c03d49658fae21e24aec277076e4674ba08b78927309dc53c491d90f201ea242c5710909123624688e4923307cc25c848a92275724a938bfe9207332453348f585ae0b841728adc91df3cd479985011e5923a6031816683fb0eb495b41c1a4e607f40e048df8a8a51740104797898614bc3cb46ad9316224c35648bf8e0a2ffa449c10f02262902426c6f5272911be1d2846e8f3b2e4cb398bb88ecb2e8c1e28bfe8c2f0f04b22914d28bd042e085879c836b15fc0da460787a2519a273c57709cd17262bc95848b5b0ee45df45358aee244a252c6bb11bd121e1e1853488a30ee42e4401582e200520d2c3bb03490eae0d5896a86ff18d44f041438716050a17cca2b0d16) (ReplayFast.packedGroup 6 0x2fe15a80bf003d150600a8a6a8a631bc43778aa68a1f39ac81d903124523f8a273c4e709330174075859d0b0a126217ec50f05fa37b48688721224d143e375880f1bda446c39390d289cf046418944af8e8600545f68687209d0c4e29880ce86070054a5e41e9802a3a420e3c01516cd015e02b80ed01ea390a08cc30311f601740758dbb0776069c08c8277079a51642fc9417177a02a42a2893903d2071c35e917b1956143c9eb83a083d30f345d691830e7e45ec48641c78ba217641894119860623ec02e80eb1b7604640f481532836071a251c6ef0de22bfa0e3c05d01d6054c008800f2a46108c03f894b01ba139a08cc0150ada15bc18188fb226601740758dbb1bce0eec2fc95bd2a82159420b820317da0ab408c963d071a0e3c14e80a90a8a237c03f80dd09450466257833f11f644cc1dd83dd0a82071c2b9811902924d7c4df8a7b053d15ce1dd88cd102a0a72257c8fb077625449e5894b071e12ba2a0c01502a6150403f819711a604345918b0b160215eca15456d860623ec02e80eb1b7632fc3fd838d0ada237a2b8d02501ea39aa2b7c30311f601740758dbb0a1e04642b7805d2a4603aa2b7c0210adb03744904541884601fc4d5450f92520eec89781bf12c627a2273d2a900e9071e1dd854f09a6071c5d644998b7603c43a043038606161402e80eb01e20c0c2c2805d01d61674a3043c981963c52181c0150776070c3438bed0e86413a141c57b10110176287805d05060c0c89993f5021a379c5ad8bef0a56139cada43038792143c14183ef00ba0c0c1fccbf905c22d6a181c3c90a1e0a0c1dc83cd27ea046408f844d28b2379c1f784ff034e09dc2fc9177032a24544068c5323024d2c33d428380ba0a0c24c913307f10a0e02e828307f20a0c02e83028507143c14181e9239624a428784bd00fe5bdc0368a8c893301745ec43b395062a943e18aa286072f3c5e887c316990a0e02e83b283df0b8c26240b18b3e1f6a02ec05d1bce0f2428793f5021a0cec05883af0de209446078ad105da0d1c1818d2481634fd408683b928b2379c1f788e306d21a1c378825118be2cd42a08b8080bb15b405883c90a1e12642b7805d2396243c0f7405d8de213fc38886870ae2250c02e857305da1c141df8b991c662e041418c448ae70b745af4571956e2e64568456f893213fc2b680b10e220f0c1ab84ff0632257cb72801f0af6303c2ee8bda893302c445f84ff03831c4400f40b18ade143c2b688230382472c0588499158a2a4c3e18ace89330f0c1ab895f2e0615ec3e28499024344dc9ba40b18242161405841c18a1e0704411858515a20944086912f077607be16e8a9283830f0c1e4850f0d0e0d5c2c2895f2dca15d42bd836b188a1d245c081c103dd15be2b6850f0ade472c5b58c270f86177460e456f8792208c2c2856f185a2dac128810d22de44bc1c2838705b22c741b58ce32882490a058c7c10162155cb26456d8a1e1d0444685870ada15cc3828ab7183215c416f8c0f23962d7a2c3c56d117e15ce28784ff0ada1c443a085850de244ac3438121239651b46d6926f0b76155c27a847b086e5c84afc95fc8ae30f0c1ab96e48adb143c1e4856d0e821a1cb4c456f877644bc0868251185915b61e888230b0a04840e1946d0e820e1c2dd855709ea49e430686f923063392287c3f3002a13fc28788828a77005459e4537802a2b62287c5f907920e04287874900ba033c16e8015151e0d5cb8187c5226e549c5bd450f8de2033c287853185ba14be00a8b8a8a1f00541e480cf075e250c3d683570a1e15ec625450fa2be1cda255c57b0f1a1e4442887590e76592cb3543c987922e4c25583c90a1e379c19d85f9155a544c3c788030d022fba287c3c905aa2f62283c52b09cf486427343f3802a2fda1e4c3c90a1e12ac1f9850702422ee2287c2d50a1d14a65bf86650cc62dba287c3f309560cec1e48507024230b21e4c3f309560f24283c5850b3e45bc49a912e895700542558bc28987005460b44ab85aa12aa25ac2d7186d0e0600a894c83a7068c1d782ed0702074a1f9c3f30dce0d5c16a96e51772472cb9143f3896a379c1f984c315a10fce25584b507e6379c34380dd0986290c378873d1e91130e25a84ab07e603749fa9225032a14ac26b44b5896a2afa058d46d038604840a380b102a2065c0328248896b16348e58c2d095615dc2618585077644bc08691330b32068c60e852b109a112c61344ab819e005425544b1802a032c0648bb0895713fc2fc888288e30054b0043f388e20ab41f993f5021a379c1288bb888e30ab41f98de705ae317c1e493f487e70ab41f891cb185a16141dd912f0793043412842ad802a22da128c4c30a5622aa0dbc0151785051600a8c56827f00545c440cf802a30d203dc0151845009e1738a6c802b0054067802718210056156801500f6033c1f989ca802b01ec0138251019e28ec5ec89cb0ae60e9c00a8beb0b2612aca4386a515422d6c40c8bef0cf21e045d281b680f70f2403d82ad027e05121e4c2ad0ae6094403d80cf17b20e9c5f586a510321e04b8c952d013e2f9433c83c929c62fba1e4c8891239094612883c9019e009c51d8bf9139645445ad83f390f214c40a24251923a16441e4825100f60edc2b880cf004e28ec5fc917d096a5cb21e4c0cf07672fe41738bd8855b)))) (q (q (ReplayFast.packedGroup 6 0xe6c1c4829f045645dc131802508f65c7a012c45519ee31d46a18d4b1a9e32dc6ae80250c4a5c4a0fdc0e10cbe11441cd83890fa607ecba0829f108a58241fd806b2e8202cc070865f07360e2414f81ab034e158c15496392786080c093833b188617ac11f84a912c108fe0708cfd1a1608fc63847d3835a06a406c81a72e56333219dcd77067600141fd47338e7a4fda228c389079a0f84070865f035606b41cd8389034e362c010806d08a20a7c79e8ccc88a30db40d581ad083626aa19dcd7726f6369c64a823918f90ade9f3873280330cec00c85a11b76114400a87d3292a130c3b9891f07e50a66027852f0f8605120aec2d30c81041601b80352ef5006641c80eb00ba0f3c19d83b902ba41d400c81db0a9a468401e80910532213401c887104be595caf7810524e60adc3f0868711a6207c33d484d86761ef42f2c1b7058f0b4c29d4299867617920aec0eb00ba0f3c1dc81a702ba0b1cad2854d0ab64684992803d0532024c1d083b107c10b1e075805d02ae0574491801506760b1c40f483986760a2a410c4b90559207e44387e110f504161e783b9034e207cad281db020a00341d085532649207e1e783b90a9a156c5ca932486af0edca97430f8b8e0c3c1a281f685e3033c1ab83f280fb0f44109814d19a259245a082f101a6512c03e824c90370d8c067481992022e7435786b72245205e1c2956280f711bc8fe807a901f11bc03d8b732af1202612d93a090074c1c8cd853c8fe340ac28190108fdf05c40d7966685230cec24c4015802a0a423f5c01511c11f8e00a899a8fc300545f647dd802a5a923edc0152cc10d2600a83488faf00549ed47b7802a564a3d6c015168d1e7600a8a9a8f33005461d453d802a14f23cbc01517951e4e00a8c028f1700545fd477d802a30a23b9c01518b91d7600a8ac08eaf0054555474d802a2aea39dc01513a91ce600a8c1a8e5b00545ab472b802a2f82374c01513911b9e00a8bd68da700544e746bb802a27c2359c01516b91a9600a8a8e8d0b00545bd4681802a2dc233dc015135919de00a8b008cab005457b4641802a2b9a310c01514f9187600a8b0a8c2f005458c460d802a29122f9c015149d17be00a8a368bd3005459845e1802a284a2eec0151645175600a8a588b8f005460445b7802a2caa2d6c015174d16ae00a8a268b1b00545d8446f802a2e7a187c01513c50a5e00a8aca83ef00545f441e7802a319a027c015189500fe84e9079045e4342015d68b007e00ac02781f703ce5a2c109803f005616ac1db838504560a5c1308741055240fc7b1903513ba39ba14bc3d1060e3c9419a84270e8248b427f901b061e3f9a0fbd68b08de084c01f802b03ee16ac1dd83b7070a0f442c6843b0542098c79283350e8216b20f3d68b042600fc01581f70b560eec1c283d1052e163415082631e4a0cd40f386fe852f20bcb45803f005616ac10981f708de0a5c1dd87e12442049a11fc6b3047d0a5e06985b7097d07de0fb8087052d11be01f968b005611bc2d545ad83ce005414886ff171d11be1db87411bc9117e2968c88852f16b4150426581a616da0f3d18302aa4bda027d69f054100ae1e8803f2e8209dcb45804f049a22b401582970d761afc35e82131faa40fc7608fe710a640a2015c01507a200fcba082772d16013c12688ad076e35fc2c582f1140220bc10982a103ee0994007801701a6193c015836b04c20a44093845f0492059c0f386e9097a49fc34341e78e86079a22fd6b90e12117c974844488bf1b1422f402b905e5a2c01f804f049a0f441788265001e005c069821300563c949d5816684cb00fc15081f72d16013c12682f1105e084c23782651e4911be01f82a12d160984b7786c51881117e7b18f9302e639ba132c29922c5013e33b969a807f20bc048803f034e0eec13285c7009e11ba132c015007e1ef413280eb02320a441c0840508be175431085d785ce2b6a2eac82f018630dc55f8c1d2cea1e2c8fc445f97b231a455642b38e824fd439f4265807e0eec08c968b0bae595ca4a874104ca0accb4f93228567005401f8967105e02440ad83bb04ee069c000924300da2f1c79385270b3a2532132c015007e0eecb2b83d112ce20bc048815b02320a4413b81a72d161634655829f0742099413182ef056604b4a27894c852b39bc458903483cf39bc7b18181206900fe00a882f2d1600fc1db829504260c24136826903ce117c1b58291067e18f42ea82e723322fe22eac0150baa0a441c58389139a1bc41738a5114d215eca9d895f0c0221545018a5f0eae167c2c0872d0ad214cc26580ea8bab0b9c51c445f8c7a1a242ea8a47147e28b42bd86630966117c8c845d5a49200f4020836b23021d042ea86ad144a1a1c7bc45d5a40e13e2184c0912c39079e01f8295105e0244109961d03cd00fe417809104ee0c242e3829f007e02e22e3c65f0cee03842374309ad1620bc1098277012234a4b3c92492c3a0c240fb85ada60217fc13645ab84ee5a548b545a59f0e318c78645958b3a13922c9c8af058916462cc81390a5a1e4c4c0871b18e516362ff93008b171cbc39881e28b0f161c50380a5141d161e05094f886370c6c757457587064dda2b7c6792cd115b600a8c17068e2fda145c01511050a26432828905163b0a2a2c0151fde397c7bf819b02f60a4215ac06d2671) (ReplayFast.packedGroup 6 0x520bec17d1155223e14394c88217132c47392910292042a415c88f1f6e142488d40bf817e232a3a7d0f721de3eac291850501d5196e13b83b7079a0e82311cfa921d6141487a449d893a291a29fc4b70611135632d8568819303243118a70819303240658af288eb005489989bb08ea0b844f94475802a44cc4dd83ef15a50fee23a91e686770fec19d44818d06115475d82b59a6614fa0bfc1850b7101362e0927c808f10a421696ef009a011c6ec863900e61844000817f01220084491892929420ad4240874f23750ad626984d5056a20aa494c047009a05fc49180b51b99248e00a8713023249220c2c63900e616748dd417f885a10a4b7b404d88524f0c12a842d124601340c2817f00ad061602684292786095421688ab01ea24a20bfc00b02d901364918429085a24b40be96f7009a002c0c2817f1ed924b6214842d2dee03d4026c04d124710a421696ee809b4f0c12a842d02da01344914929a78609542168e5e9247002c72846818e720b74340453f8a7e2dd21afcbe706bd23964708e52912f0b8c17282d317411ade38882fc8c4b018c0b591f102cd174e0ce816d002905d62e981750c490d660cb835887ef0fdc472447d87da51fa0bec897030a11f20afc63902bd05d60ba817d02f239321fbc6b707ed246e78280ed1fd92396526901e912f3a1c0be8e5490af46dc97482be90630b841728640905346641f947ff8a66253a356c1710d591dce3778afc8e871d0c3b9479ba67255fc8dd46e990c60b745ee46d39db203cc8604361a7860a821a1c6d306ca0d841a146d3912e2692336c99901da03cc74b43418da60d04374465980e24ce203ec36b00f9117622e8ecd08b63b3a292c099123514663ff95888a27124c80a446581465952229d6792b31104e1e392b686bf34cc51741f188ca07c21acc17300290d5674c8e930a063a72153c2a706be0d6437342a78c2e0d5433b428d8a06405a118c28d0462052415391f300de104c229802088270a9cb7780912ded08c6153828d23e60c9c037852523a6111c118858b0c12102c2098cab10ae0594910972101c508c619391f3054e1114336828d0a261464223806f0a4a474c32c840d09021e6c0ac823104be30e23cdc32700de059491080e28cdb06a49438dd88cb30a9c193806f0f3619649438165002e19b232cc2a723e60a34292832700de19648e9479ba3e60a9c1468447064e01bc292822723a61e6c32cc85708a71a34b77427f88a6196413f479b84aa0c9c03781652442038cb9083bb1002500c991466d81725bba292c2a7051a47ccaf342a783260a9c8f989ff10110a368db91f3088a0c9c0c9825b2c1e14920f8c23303e20a343cd88310cd91fce08c974b03f119561db9639268e17fc47245a1803619520fcc1f9091b1bc41f941f9891a1d0c3b981f90e860a2c257904f0b42053cb5492908ee70bc451a448d83f21504246861f87e6466435d448d9b760a2a0fcc5410a6e130c30f83f30fe61dcc18c81f905da0eb42b687dd1b3205140e892b70f1a1234027461f81960512105c3070d460aa4115864f04263ae4756861b04161a74414861f258e3aac6e68eb092431cf4009491f8de22fe248ec5e105a616aa2f7c3a50dce0e9c2f743a5874a0eb43064907819e12c616a81b6819b12c43ce80cd052d1a9635282cf0f39240625c80892ca11e2e37382dd0e59026e04d83a086071e2c16e86b2838f0c0c0e348939a66224c34048ff8d4a006450f40a59126029400c875c8ea71e343c787b9062e4fac3a94117878e068c08b82730f6923f61ca95d291f7374c37348f78896129c23448b5876a3234b1386e6813b09f4a4c809d057e46048c188b491cb53ac00d463198a618c2470c68f24ad237e21c82fc84d7081413546ed8dda2b5a2e8c5d12f35235e2e292b0919b0afc54a82c2917b1b0439f466b920a08dc47b46658cd619943318ae28cd731343358ae88f530f443d44693822614b43494893814a02842f9453f850214fa356c6ad112628b245bc92b008a44f2436cbf9021e21b2197c953065e50521a5c34b06aa1e5a1e0c0cf078206da458cb9305aa1b9a457c73905aa16b20aec2cf02b9200e26f88028d631b9c30696730ef91aae93386ab21aa1ac486746aba4ce22bc35590cc915f1a9c93348ab9f3e39fc0bd90b687370e6c61b48a3a05e39a40bd8f8c9133153c9c4489786c6286a1a1c343138d125e24b90b4911f14042818fbc91131c4400f8887841a2cea22ed0a92176117476a4177830a3e1a0b9cb8502ee05cc0c08f8682ef398c0bb8e50910710ac038949287372f7c5d14279873609e22a8c551263d21ee4f4927c90f30d74b6a486d97f2044c52f486b8996134c09648658786591a431c8bf186520964128c54860b1454182856890a714b442945778dde15dcba648618292046ca2d485386aa044c63f47cf8b3a1cf42c187ce909b15fc55848399ea6397cb07961e83073a9476a81831dd91f4e45e855924ed1b5e2e695ce8ce319943318b448c4b1894618818503063912312ce531f4206047a64563a3ae31aa29fcd330142294a22ac6710cca19ac62644518cca28621fdc6630cca2a1a19dc53f158508fe50e866b14a100960128ccc83f704e409d8ab4804b11440fd8d8b0356069c0d680212e56049c694806b00c201b401240e189761b5a012c0e10cbe)) (q (ReplayFast.packedGroup 6 0x83e024820f12621b6c5e2434791ea0d1c5a482d915f10d1e16782d315d1083e0248cf1041e2bec1728bc4841f0b4c16b8b3e811f297400f82d30419016e024805b036e0b543f980ce80b7012429782cf036d01260e4805b0092079c17083810fe623fc418872d06da51641c28cd10d660bb41a396d3021a16c2024c3d52916023c0248cf11046016c0758711003e218c17380b18e0a3062047c0b10092343c2cf829100b6023c1b6808309ca1d1c240408f87aa522c411808e837706ec17182e505b22da20ddc1bb05c20b9c57041bb98922c6a024c3d52916208c20e83d50162002468780d30b3e076ca458c9910460a4402d84e5083606ec05e96ef009218c48dd85c5041d01263b38435009206441f0838712de4d2cafa463195921a1c107c71114e506ee13b83b70caa18c44b784431592560a02dc3d500b6208ca4581bb041e48945768cd301d6007c10682d917b9083e0dd805b07aa522c411841c8377016c1ea859f2916208c38888ed029b1a1c3278a72811f1c44374801e80fb1b9c30686b10afe458445a88590e721d6c0dd405b907e016c03e828a80b720fc145814d291e0354069805b095e023c1078027032d016e0a6883f0fe60da434887b30fd6023c46b91b70fc2016a33ec2e105ca2baa31fc2e514ed15ae5e982e315fd141e28382e705c62cca283cc2b05ca2c52271c089004d125e3c9834d077e0ea439586f107b6591c3e487c70be615ac3d783bb282637a20d5c1110355116622c84972156142486444978a06125a247ce5f1fde05ec7bf4485ab7e553223ec17518f2111a146c6871ebd06ce8fe86848357141c9fe407b80f61d320c9c5752381009e4a68027124201fc042819503260da40d5828d12d231bc48f868707be159459f81b3040622021efc523086221ea146c193129a009c0ca81ab19a60a342368319817e03aa15bc5bf27de10dc2ab9336851b24840c980eb123e1a1c146874f086629ca146c95f128a447a0d5c2e5032a253401393f5142e064c4a680272ed62a040d5802706d20cfc1d68b0f22c20bb442a94330632586c3d88b3501d6121459341ab929a009c4908bf9035618fc58141ab804e25344908bf9032a4fd451d8027032625341b486a3091e0a342bc82b709c606ac66985650b2a258c23e870f0bbe460c33e88188357334c21884b706d2064c41d81ab00fe02140ca93f50b3a15dc461825707ba0f7c2698bad175e106c149809306be221477844e3891e064c4a684e30862188c2918bf489c721ec07586870a561bbc88c42b7867e10cc21d8899118603ac343852b0dde0adc35a9100891f009c4a68193032a25a4669846d01d6188c21c843b269d11b6218842d269d0a361728afe83df1bac89e84a2836b0e3cb1d8574804f0a3404b8027129a065425e8899036a4cdc0f7441d8e22222400f82e310c507be34381ef15a106d64a68097097a2264042828d004e064c0ca842d12c603ac05f85d10b82224427b81b4851b025c4a68193032a167c41181db07aa3694476854f042249ec4b195bd03de256461642118e22297400f82d510c507c64f493f083df08442714097812e25340c987410aed025e4a6819301d6025c05f843124dd025e4a6809710461c4204bc46d012e1c420d5c1ad0356106a04bc0eb004e25340c981f103de025c9f7828c812f0c940c992ff004e06542ab809683e30c9497f8027129a064c0ca84371132025e4b0841b245a211c06e8097058107be192819303de03ac3f892ff00fe009c4a68195087a16d4916848f18da217c1f5841d08363dec4239243113e07c42818fdd2aae08cc53f41f19f1a3a9c7be8f8103e23e2a44fcffb1d663f6480981f12029211ea5c8a96891f03ac0138193051b14c4343805a83df25340c984330876226446180eb017e174496a41b58a62016e818828d1f1d009e4ae894d0326065419f8077036a03ac2cc8027097a22644b0841b03de0b541e197030f8a1f1c89b87812a4e4dac0618a5b0aa2346c02d8c9b0cbe027c6e2848f175507be25e8a49163a309c2d482d9183a2dac05686791b89009e4ae81ef1492257401381ef83de0cfc42387c5226e549c1738c5883df07bc61b446d886210b4219889e83df06d40758193163a07bc05f801f086618fc81585051f1107be58e81b5010a4bfc2e8820325aa483a0dac95d129a064c0ca833f12d206d423681ef149111b62ca807708da307461385a98146032c25380f70ed21dac89b87810b4f16a49db45778b3a16fc2dd84312a5511b61e18595108e346c3e291372a4e30fa0dac595067e03c44f4870108da169c1e188471a361f1c62281b50aed11b6524846d0f8a5c0a4b4c5812936258e2ce8437085a258a4b2cedf1dc6140c75449639132147a4b0d06106e1257e28185011f7d257624c894c92ab255444b82d715e1255644b8b1a92a32e6c1698b14929b25341b4894f929e033a3f8c7f11f11253e171853a91033684440494d86e220ae29d87f305b214ba311c82b0c45215e8ee88569287006429b48fbaa5a23ea13cc39d04f1074e1e381d2927f0f344ae493584ee2aa2496c6ad13150cbe2ce832e925315ec508476582e225a2132c2651a1d0f16b9f8764837306840dc41cb878a072a2a3c22b0a8d1a461e8869082630014098492381322642465c8992bbd0d2e0088b4286830d2c1a048aba266) (q (ReplayFast.packedGroup 6 0x4c085807f2486009c78687271e090a46013901d0e4e3fb2085c013028e020c24c83fb021611ec1b08a6f05222c4c5068ae1298e244a23dc3a308f60b9c5868a1514fe2cb4ae4878d0f022144abc810d1a3e3284283447b9626283453b8b052b9215fc1da878d10a21cdc5f8820e82170fec00981470106126417182e508f6042c55e8bfd2b921e345238781028e55e40868d1f0a0e58945fc447b85b20b8c1fd814701062dac1b0c67906c2452a1fdc013028e020c24c83fb05c62074239ca8108270b8c50b829385c62c9c1d382e305250fee0a380130106126455f8223028e020c24c8a49028e004c04184990746307461380a30196129c2d48077046e3a6c3a28ec8874712dc25e81bb08360e4417182e502162af45238bfd189a0f1cae492b70f1a0e8c3f3916b0cbe11921c8cb1d05ce31345868a1514fe2cb41df850a87133cb42818efa85274adc59742239626283453b8b0516220ed4209421182460b8c1728c368247131458e408f82460b9c171808e8247042c065811b8c7e2af2085cb1305ca3092047cb2d019629fa041c1470106023c009810b06da046c08fc211003d046e1b694e907d21c442ce87fb24ba046c5db80890b62066cab080ff0a2a037402180212dee039c2da92ea82370db438887fb24ba4ea2085c10b2d52007a085c147011e20b404187010236042c1b6868712a646d49d4411b81d6297416b80b082171a1c4a9842f24fd023e041811b003e023c085811f036657b4108411f8026009c343856d0525042e041808f068e051c8e58581076e046c342859d0f3e132c0a4812307c20e3c1c883930ad2042c08f4123828e046c047868524fe254c265879f0b02064421484f4811f051c08d801f0106004c912873d004e037426b8123289e023c07541238d0e1c6406d411b828e24840418223028e0d1c2b2929f2aaa048c08d91b10712209c1ee856d209d0e261a383b700260f842b680270527037406d411b8e2216742c0927f0996046c65584b725c5048ea789503196e2be208dc711099649fca2791cb0b0216742b4811b071a0e3c1ee8861023e0fec2398574823f0edc9719379053e0254694861482371c442ce8565076e0f8479c913d116e064408d941508460a4a041c147079a048c91283e1070e0e241c580830b02047c342859d099615a423d85652aaa3ce4413447b899616744a9810b0a424b6449195ca823f020c0a38123023e16044138211003e1c4493e8435125508468b48ff50e4240c208fc083028e048c8bb9225023e17148e192db003e1f4c04480bd06361c8429241b3803e3444390871f2055020e09181b30b620f341f09177002625dc23d8083042111ee08f812f01fe32b2120d221025d06ce0a383cd0d0e048c1f0838722ee489408f87ab0d0a15b47fa8fd1048206cc4bb8ebd0b2a161a0d9cff50f563f441208199033a572c1578f5f111e3af2091c11f028e0f34154836d004e06cc1db82770d921954342859d175a048c343847b032e00bc14d84a30a1e3d7a23dc3b704ee0f345d6836d03225b6429095c728a220ec012865a824706cc1db8277028e0f341b686c90d0a2eb4013811f24fe11ec0c88691024511ee13b8197266e572c9e1847b053906ce1b68147096a06cc31d85c525b61ac493f84cb12a610a499b46b1828e0db449086848c77160489e84f70d0a155c39e85ba836712d41b680270d0e06cc0098e6b01b603bca9492431d7912d61b68027023e064434881230d0e39ac06d80ef2c7e3af2091c19106da009c0a3811b024618ec342859d0f3e159441d8f391ad212d406d469186da051c37581b30c761a142ce927f125610a4a0a468581d61c4400f80b105ca083231dc3cd0e7a1ccca27838701d61c4442b80be83670db40a384a305ca248448f411f828e0f346f383b927ea113402e83ef023e4f2c08c868728b2167401381b30adb128c237c2e5123d06ce06d84e50e25051e03e882b00fa0db40a381b3036e0f349e581f8836701f43f985f90a821234a87852e82bb287c16c85e0828f01f43f9815d06da004c15486a5059e06cc3c68147143e379c2fc856c828f0b3c03e88510fe64584396407d802601f427381e911621f5c31d810d0d0a183408a877d03f211bc273860d0e9a450c1b581471a4e067407580832a261e343c088fb12da1ce2342c07d096118ee009807d0962139c3a6880f0c1901f61c084e703f24eac273801300fa0b8c2f0862110ca19da03ec4e700f915b634387e10ada3fd202ec05d01d5143606e80e688f7010423d924885230b745754211ad86039a107c4a305c6289202dc27d04ee02da024c6e50e19004e107805b1242004c044805b041e167c10880eb1046012414882d505c62bbc25e86fb173218ea148c0491746016c14882d3141a167c10787c116220ed40d0821101d62c4c2cb844b097a016c2cf821101d6012437d850d0c77254416a82e315e908460d4805b0b3e053ca4680492cb6522c1c995c1096a004c148812f09c654d2009c05b0b3e0a4402481a90026522c0a7948d0726065cae0965b096a04ba009c01300b6083c4168210802718ec107805b1046004c39e83708027016c009820e8c77016c1079225232e084641180490421149661e8e62896b160426594150a4a15a2107c049041e18ec25a4631948e0b5c51044b5896a2e8a20dc86912a9) (ReplayFast.packedGroup 6 0x3ac34987770a69008e06a82e30046000c26c80b900261014062812b145a24b437a84d90519031600195a1011f008c00180b90026023c4d382dd133e10144c296731345023e01180b900260e4400a84bb00d60b8c16c89b50cf22a1413240238026008c33d82e30e75008e0e3800309b202e4009806b054e008c30b82e703ce00e42f083790fdd008e171807907021b9c01c83a50c1a525422f80ea800702e4009806b01aa0b8c00181c70e760e0401c82a70dce01e4306810f06f220e2001c0d505c602e4009811b080a000c4e98a410afe58442b5400381aa0b8c00989d900d6525403580b90236035403c858104ee167c17282e307a6004c0d480eb10ae05f42cb80fb125e023c0d0857f0006008c2ed8c4d014655ec22588770efe1e143c487bf0cbe1fa442d84c1195623dc8a2856907fa1bacbac40238afe0684202859f07a6128425b8c4d014655ec225877f0f0a1efc3b687e9098203dc47b80c307fa077c37f9336800715fc0d08597004606ec25084b7189a028cabd844b0efe1e143df876d0fd2132407b846511ee031c06286690006101a0ddc411000a16044ff843f09fa194c27c86df2c2903ee20282770b3e0f4c07d84bd06f21d940dd81d7082210544ff843f2a9226a20ebd6b510865a1c924805683771b1c35e844513fe4e848c5417d85c6309a08dc0d505b20b8c0dd890f16c5035600980d51361042e2c0828f2279035658e801301aa206c1bc953881ab0b7405c8aeb080a285c8cc8b0281732c5c511408f8376101405c406b8236012c25e841b037609dc035808f0b3e11ea047c10b06ee046c025810b097a01ac04783431e0901ae08583770236012c085834300d65b0c91095b12b5a12dc2a2406b82160d0c08d804b097a06ec140841b080a0354069806a817328341728a4680d712dc00a806b1fde02e403b843b086e5afc41c8ff1041a3fa205cc31b007a05b2035d5ad01720c6a025c3710096042c1a487d702fa56b472f81d700d601a406a8fd71efe08dc33d861d026e18820ebc04b02160d240be95ad0636024472f81c70236075c00a80b900f2200430e867719aa17a20ebc4b9070105f602581c70502042c1a4811b000a05f40eb8eaf063603bc21d84372d7e20e47f88fe91fde0836b428fc283af2114059803d0ba505f600283bb015e55bc18d404b86e21f5c0e3827702160d2408d82a903ae3c1407480e51cbe3abc218843b2ab600d47088feb1fe23fbc7bf93a1009618642818fd7083e4a8cb6f411b8216046c1a4817d06e2246a0bec371021605f4422829082fb042c08d834906e25a1a08dc10b02fa046c1068e110421083608583770419095e1c48f32846b087c076814b82961a5428285011f4d087e25a821f0a0a1424797421f99223be2106c17d00c2046c075810b0686083208dc17d0216167411a821f257e0d0c3368e1100c6191403385230236095cade83ed2215087e1a782350b3a05f40858343043e022c70896bf09fa0a2401d838704ee5204ba7954b0236429c7e390b720fe3d9c767822d09be161c1438d1f15c9087e0308063043e019c12b4289869e05f4085808b00765204aa5828905860b041ea96c28513042c0be8e11046a0d0c14482bd0cd90a260be834f0216022c01d94812a9608d4b5f83a3086606f470883432a9a12149898289078b1af42df42898076314414482a10b0e117457143a380765204aa5859d13fe095caad83d505821b042df434f8b3a05f408581bb083609dc1d1834f01163844b5f89ff053a21f49a5838305810d3e0dd841b04ee018423d808f069d0e8e13b92d90846108470896bf053a0a841c191d7231508d6085837682fb042c11a83772dee0f640be816d00165bba11ac2350b3a042c00a87c1072108d6085837704690e461c882e305ca275a11ac3d901d6042c1a18234872327dc4d7434f82160ddc1a1811b1e450a461a183d91fd90836388820d1e5603b486042358e220834860421182160d0c1bb80eb0e220834369411b82160d0c1bb834f07b1042e08d810b0422051c388859d046a0a42149c2f71ee10a46009850a846b1c44030806900da265c12b411b8216051c24c8013096e24ec1d1410b8422051c24c80130216027c11a84b7097a0e4408d808f05c60b946128a4717fa141c2cd95c90afa1e44aaa8d02846b08d40a38013152e084424c83c50e221654209897f044508d610881470e22165410896f700fe051c388829105860214085849900b6571c1de8013046a11cc1114291a3aa31ba11ad6f70422009c148807f0c5e571496d82931fda08d48484211828e10741fd84bd04210fee0a385950b3a0fecb7b8899004e1474149843323d90fee1fd801300d2142e921810a896b3cc479f85031dfd0fee0a383fb097a12d443d80ea896b13fc20e420d841a0b8c45f43d9adda0f6425087472ded0f6607a83431cbd0d3e076834f0a161284b43434f821603b4782807f0026490a149c4b5002a1284149834f028e12640768f0506125a1a1a7d6f70e8e5a1a149c4b5002a0a4c171834f17fd0a4e0098147093229d450581470932004c11183d9052512d60b88343096a05c4250968701da142e4228f048a0f31341728b10898b3fb425ac0f51cbd11ee1ea95cb03bd046e08d82e705c629fa1fdc3fb05c60b940418c3687f7020c091436180ee5bda148c29101da))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c540813900ee14cc7c3800b0a66135a0bcc53301d505de03b848f02f205da106c05d06d24b12105c03d0d0e4f7c276820b23ea19946b18568841709e449b41e78096079c0258cb883cf20c40f3420786ea1c4405f8431085e5bd20fcc967042a00820a9d1a3268a1f3405580ff24c600840a9805c8133026404891b283ef182417941f189a6230a0eec1550096077419c86d103db4bcc41341dd82aa0ce438583971046077435085cf236203745aa8eee83bb16742658581294a1a8209fc13f03ba077c3a0815503360f7c044954f1095077e1b4874083bb1cfc09fc13f0b7e04fc0aa81dd085e230c2a793f083bb037c09f882301ba16740aa93ef0aee07c40cd86610652077422b868709462bcc1e48a7083af42b421c90a483a73eb428290f880ab015426141d1a76e47fc2e34039828e00e400c80cf8c3e150201cc313019e12c40e883f3070200e48cc854083a3051c063409b813613520e5cb55043d071e02584be83770064001418d80f214ea0bec58507260e2c201912e81f703ec2a041679a5259e40b3415d892a12447844145884e46dc19a41418b3a4b6401788c28137026c2b44129888e04a42e940b18162319208dc23f143e199c22841178222044c4fc41098ef21ffa07dc10f07e503863dd866a81ab09dc1e8818c81a30f3413b83b724b2006c67296c322d60d4c14e40c781a61aec068899d018e276400a82e705ba000c16a89f31376270c2b7826481a7272c069898f018e27644e883bf2c8d034e00a80c713b244cc4e040d1818e27644ed80c701a226ec4ec83c3002a034c4e18749131e591c4e540d3818e292a068c0c705ba2762063c0d31386031c4dd86bb01aa27cc06889d1155e0382068c6bb01aa27cc06989c313ce03ec4ce80d1018e26ec13a80150f9e27bc0e989ca81c30b2c4d840d581a6270c06382d11375034e06389bb13ce1aec23a898f0afe04244ce859b05c251dc06589f30efe1cf489b81d1039a320409988d905b226c2063c0d5018e034a06ac9e701f626742cd89c3018e005435d83b708ea263ca8c878d0f02326c04f82a304f6035425d873d2eee4ab407040c7802a19e44f982eb0cbe04244ce80150d7611d44c7950b109e44dc13b83b5076e279c2cd80cb03a254740e6837d1902027c09980c7127e087414e89cb003607b4317884d067e0ce2084c6bb002a167c27240fb8d7600542f380d585d627ca069c6bb08ea263c8ce809f15aa326a063c6f1139502961c192d2809f5decbad812c8097012c06384b9097a051c00a804f014a034c1e880d5038e000c15382772316470467296c327420de418d40d5897a12e4063804b009e0294069968b017a224c10540d3828e005445888af078215043fe80ce814b0294a1c83b7053102961e580a501a6057449c891c81a7051c06940a5828e082405280d382fa0fca052c15d123a0edc92c80d3049d013e06384b9097a029414c801901aa06dc06685370f6e36640e8878d10a20fcc8c8857b009d029625e84b90096031c1048147014a241c07d81c70c9651cc1c3827d126a5b0c06c87130b1223740df40fb87a20eec13b82aa814b12f425c80c70096051c0018907292a00543259473070e21c440f404b897a029416a81b7097a02941eb84b90096125c340404b814a03ec25e83d70096193c1d481470682046c06384b9041215ec08b878b03ee0eec13b8967028a1b2cb108141195645ac3e287c70dd6027c05491370fce23dca9383fd0eae0f54a62874b0742042427d87e0828b0ea4367865f2709045e25e8147014a0d0414180fb897a02941eb81470682046c25c80150f260c0c3cb857b077603ec99181ed0de20ea439b885510b61ec43e5830106fa0f6a07dc7970cbe1f6c38340a5897a130c25e80a507e5035600c83cd022e24e2052c1d70236051400c81af097a031c25c8147002a12841d782ed068a035407d81bb079a072c3ae88ff08960294a2341cb834604dcae483c70ea506ee0a380150d4a57240e5878d0b5a204c3d640fb897a12e4063811b035e051400c81d701aa03ec25c84bd028e00541a282ed075e12f408d8019018e045c25c8147002a06dc0e58536822f0ee400c83cd003609dc67281a5233a1b2cb0940fb828e00541a282ed075e06ec09b95c9078e072c3c6878f0f5e1f9c3dc968d01f60c5c103822d0b42190206ac4b9097a051c00a834505da0ebc0eb811b028a00643cc829701aa16342bd83cd022e56aa0ebc6f1097a0fca0ddc1bb03ae0f3449c41d78c420b6447f4145897a033a08dc4bd03f103562e381f7061e0bb41d781ca818f031c36286c3097212f406a811b0bca14dcb20814507e506ee3ce82d30c41046e06386c5097a136c08d4145809e1bc46cc87dd028a032c25593b682370fa4a0b852f05b214ec1b381f881ab031c36286bf097212f408d801903f200640e48147041203541f9817d0baa17cc3e188fe82fb466400a411b818e006436284b9097a051c00a81f902fa0fcc8cc811a82fb0edc4148bc11239046e00c81c90b560b3c47f40fb85b216dc9d285dc81ab0edc655894704ee25ec46440c7897212f40638907129e00ac18940c7897a130c25e84b9028e00541f9834506e654e2062c0e901da3a22047c3d104ee561a011c02305ba0b8c5754023963a0b645b5400380d6000c04780d505c60b640118b4d292a) (ReplayFast.packedGroup 6 0x1ac03d80b52b2a1cbc2ef859d0e9216141d540c380721cbc2ef859d0e920eec2c2974f0756205205ac03900f6003410a821312ce04641dd84050b0a44bc01c859d239e036a03dc039001a01ac2028213023205a43a4801512ce01842c280b506e601ea05ac0390426202425e817f019902be08c80b500f60052035c039001a0854109896700c204641dd8277080a069c2e1837300d6035c057855f0ac20e8415c890909a602aa057c039001a0eec109840500c2085406b80af0e22167408c8585018657ac28f40c380720034109871100c2035c08c83730b86146c9378431091d02be01c811906e6170c1dd85852bd600e448680aa80d70464006821512ce0eec13b838d0732264c061400d823222ac057800d00c201aa057c119001a01841b980af04de193c07d82b3171d03ee01c8119001a01841b980af04de19344b385c3080a03ec217848f086a05a4931859d10d6147479c892a81f700e408c800d00c20dcc057826f0c9e49ba06dc86b0a41035e08c88aa815f00e40578405077616140e295d70586033c06b9133001a018408c80db2646098406640db80725a7c6b383c481af00e41dd80af001a018408c840506de55bc03380cc819f019c99c40cd8b8601f2057c039001a02bc08c85850b3a030c01b886b0a3e10c493e40c380720eeca1240af807204641dd84050b0a341cab340ab81d61c440b480ab1f4624cc17381fa8157218c17380b080fb03ac0b4871108b1003601c83bb0b0a0034897407b82ee0592006c0d700720034057878680d3219c01c400d823201841bc8039077616140e280a9034e09dc1e888ad02320b0415f800d06720ccc1cc82ef01aa120c036832f25ed018601c83bb04ee4fd41f7913300c21ef4034968923024c0445d829e80d300e41f783bb226609dc03087bd126e1134054917727ea069c10d832103d635ac0a184a280c300e4202913327ea04348bb833f00c22ab45628b39156d018601c800b22ee04641ba833f079a113404f93f5021a44cc23a83ef04ee01a445380c300c2202c5e6406180c2301460c84b32cea252407b40698072113405780a922ee0f349fa8119077609dc40481f918ee2e52030c13705da061c3da877480ab0f2c89a935a809f4fa48da93d9088900e60a380cf0072006402780cd01ba024c0db87b700aa01ec6cc80690d0e13646f385890d7602ac992955f00c204342788f0507d6099c12d95b31e0e3c047878f03026a22e2034c04f0072006406680dd091a3c52030c17101560dd4782405580721ef4163404f8072006402a92212d86051c027924300c201b4034807d0072024c1f986f11cd501f603e80db051501f601c86870b124c9427887bd03ce10fa02ac147055a00e426d83cd077248e40d38055062a229c0d2837480ab1aec156803909b60f341dc923900f6068c6cc804b2dee041440482c3057e1b0413985470a761ef41f987dd03a201543c6407b928600e607d80390102253a01cc94f01f6063412d807d06e601ec01c84af033e200492181e9036316240528ce3111644ba0cfc2ad095e00e403d804b0b1211e406091a524020a6207dc07d05e20ab407d83790096131207dc0fb00fa0ab4025864f2dde06c40cf9525055906c6138826d06e6084c10c926081f70ab407ac04b2ded01ee03e81c7055a1aec01c80fb031a0de407a812724420ab403e86bb007203ec0c6837901ea012c1b983f30bde1504060809f260a06c4417877f078244dc2f1807a81eb012c7ab80f51c8e020407980ed1d42490c77a41c780fa06341bc86bb01f60ab40e3804b010e3d5c07a8e46838f012c01b803d2ddd06361789538807300e403e874280872e540938043007a205a0b2ce511af6123a048c05d007a02445d68163831e581a074c5331f0d035e899802a8127035c3de800b012601740c680c681af002c00c809300ba03d40b487e3055a1c44238804b1f6502ae1ae83510f2d024e03b83b90032024c05580e902e20594b2b836701ae05b40bb816303ca09648a7416581d201e4005853a82a709a4137804328c503a60498077041a031a055c093001601dc3de81e72ded024e00580190126051c03b81c7015603a406e941722ee0344b779243084622f422240e9838e0d82055c1c7002a01dcb7797212bf2059492180aa81270ee4049820b268a00640a991cf00e2002c03b8409104210fa049c20b07721f349a291a30016006404940ab80ee135c0bd80e8812702ac049868703d6108c06dd6a90a45024e03b809301b64884ae8812c812757443f040918d0e47d40d394710d06024c048400b801611d4105c077041a020a048cbad0ad20e64000821d0a3a10bc21084290c26162a005c58501221654078859d041605c422693f5007a00640d3800b043e498c0bb400b82e201dc265800b25c6135c0bd80e9239e003c47395f919560c1210fc0910b0a16742dd83dd0b2a082c0b8844d27ea00f41dc81a7042108762b2837f0b161c3c371809a8423498c096886b0202148441d809a8123082c00c80eb089a05c40b48711003e2384074809101b201b405f40e981d23bda105cdaf06ce161403c8171089a4fd401e8077077200640d3821d042249f42ce80f110d6082c00580db094613cc21494150656254a005c09101b2002c492421da7ea113400c84b701565bdc06c88dd00da210a108c0eb00f2)) (q (ReplayFast.packedGroup 6 0x57e06180e10996058c10f402f805e10dc070402f807600bc308815f009900be061842d087200bc8359069036e2f54391906c805f030c21683fd004e00bc85581d7036e2f5411fc723216500be138826f0872030c2168437036e08fc0f48bd5031e055401790f31ed6099c84542718e5209be061842d087243ac0db8bd504db1c94877426785ee08bcbb1425b816e02f404a820a8447088c58381ed164103f615080fd1ae62dd2127c4ad189906b602881ad22cd07de23287e50fda44dc3c485a683db0efc3b741958996087a0c8c26f008e09c20a4c09103ee0644048814300a2065413280e103ee096c36385ff08ce1a0c2a981e903ce066c0f6814922ee04620a4c43f033605248cb866103ce46d406e86d91a76252a0f6c149018604f20cac14301c207dc12d8447032a063c0f681ee83ef093c0a18051012207dc132c6c7175e022499f41f782860384343824f09c6066402881f7087a146c17e424f849e0384a0196ee849f0674048814300a2111c3638baf049d06460a180e109c606440f7899704b6093c223425b808a11fa127cd350d8e0db408c42478ace1ada04cc0fd16e900e604c803883bb077401c4141828200e2121c577007108fe4b18038847711b401c4237856e00e2116c3df007108a64908038844f230c01c421fa66e00e2085c10b007108761f28038830b061401c4219919600e210bc5950071085623a80388423189401c420da35e00e2105d3350071081e27b803883f71ae401c41f9916e00e20f8c229007107be43d8038809b013401c41e9913200e20f3c551007107969f7803883bf36dc01c41d191da00e2078c0f10071071e3e08038838b13a401c41c38f3e00e20dbc4e5007106966e28038833f362401c418d92a600e20c3c3ff007106063d1803882ff223401c417d925600e20bbd3f500710596bb5803882bf5e1c01c41479bfa00e20a1d27d007104d62268038823349bc01c4105904600e2080cfc9007103ee912803881f345bc01c40e1a4fe00e206dd2770071035e2e0803881ab492c01c40cd8df600e2064d1b30071030e2ce8038816b160401c40af8b3e00e2055c73d007102a625b8038812316fc01c407b8b7a00e2037c5b9007101ae2da803880bf16cc01c40538b0a00e2028c583007100b697491b70585003601c85830c4e158a005c0390aa60e4c25b804b001a0714897803d00a200b4a298683230e014c06f83f100be002c63b8ccf1ac620247f086710cfd017e01c855b0aa616ec25b804b005a003489781c500a20e4c1ce81c303be0242029c39300961cc41ce872f057e0b148c088c6805b00e40288553001a44bc0e2803d009612dc054817d00a600b4655969f01a1014e01c85530ab616ec02587410072154c2ad839f0ac2003489781c5007a02a40be804b0232014425b8001073a0e4c14f887f25c6500c02987bd24c6084410380ea80a7037408c80150502050c0648ce711aa337402f8cea80a30e4c00693cb005b00e42ad85530b76012c3a0400d8072156c2b085530b76012c25b80010e620e74397800d02e200b421d8647086a249c21780510336067407f805302aa585403d80eb0ec6168c09780f900d600f403782a50cc9014e2ad85612aaa147407580f900d601bc4438e1b11d637e46f1852b00a6145a037c247047623e44788715120901ae6df8db90a023722028c0390ab6158421784b7124e1cbc39886470876012c2a981df00de555403d80bd0a3a20cc0758bdd00d603e412188ea805b00e4016855b0aa616ec025874100a202bc70980af1b821cbc2ad83930732158439387211c46389442e80aa815f0e4c1cc88412f1e2284055d6a90666055446b405183be020a016c0390ab6154c2dd804b086210a401681df00a2332c6498c970e3a328a016c19b084e00b2028c0390e8205c42ad856103be0db466592d901c2014427f8521032222540f78d131bc238644018e2280a3221c0358de31c4a23ac6d984d900a222e203dd6151165003601c839f0ac2156c2a984b7002a012c000839d001a01ec67c845302564b8c152848080f7356c0c08c7680df00e425b8731073a1cbc32389271825003601c84b7002a012c000839d086210dc037958f00f632c414e80390ac2156c25b804b2d3e10ec218801500020e741c996790a7e00d4aa48915230e02ac0758625001a2b443fb852d1c2d02ae28e851f24d6073a03dc6831ac6221408d810f19f101be01c80150ab6154c000839d073e0e4c2b084530256587c01b92e3002e03fc0f882a5080603ac00682b1067632f2035c6870946221c71a400d8272345a004c0390b0a0eec897803900f601bc1dd827700120f445ca89bc801300e4035811900c20de4202800900de0eecab7800d04ee089c1a180390b9a04641dd85852266071440080152b0602ac025815e80f700e4035811900c20de4202800900de3b5c0068399072634f419b83431a9101be01c811900c201ac006821b06860dbc0398009080a01f2004c039077616148978039001a0464004800500e601bc43588c2801300e44de806b001a018408c83bb00120044b0784d30202047407f807b044e0f4406a80012ed20ca405791e480f700e42ce86370c72149a035c039001a08541098405023201ac03d80b52b2a030c8e784d1042e4b6c4b388c3019a15cc09680471255033601c800d0426) (q (ReplayFast.packedGroup 6 0x65e1ac84e30331064600f8dc3206906260548218821b0644627819714b6379c00c821502ee2b3c299810d17d604e41ae86f1075e21e40c4837d0ef5065e0cb81a313ce053c62c91512e962df20d1d19917d5065e27f883683232fac128810d022a05dc52d414f83ae053c055801d0322053c00e80c7104a012c05780cc829f065c025801d01c2031c627836303da053ca4a8c0c832f02ac613419198aa309c4f38c69159d053e627869b159d002e1c5800a817747041629499070e02ec0df4149a26e1cd2090c01d018d03ce00e81c7002903b65338a61246e28ea072c185237601c419e40c581c610b4062896501da0d52062c0e501e6095a01fc1f304cd00c62fe919f03e9007600e8031045200fc273970d19361e2442d916117b100fe018822909ce292200ec229007e00c40628487078e2ffc9d5814f0b320df4011822927562c740a784e714920144025867917b21bc40dc835b185a5834086801c818b004c1148abe807f00c40098229157e00fc3bf9137006208a49db8c26807f00c411484e7007e4cac524403f802608a455f80510452053c273804b034616645248c2716d64edc33c878d1936027ca71848b185a11243af4031802608a427382e300622a0409081e88063012c018833f032e022432780c5029100c61718229007e04841e1803109ce083c3e88a168243012c044864f02920dac062c191088d00fe0188229029e0f0c2cc84e707521dcc3d087d1196900c60098229029e139c025803f032e022432781491202111c0c8833f06d607a438883a9103a00c41ed80c502421f120f4c81d140a591c556419785c6004c540822909ce0b8c50b83c32c8e2c0a0a7c03f01d505260258089185d04f69bd82a0807f012c01f814f033a066c07f81e9032e050c2a981e701c207c4061813d047d00fe02581e9042e03840a481f101860224042803f0832089c28e815523aa56f42b282f3040603f418480bd05021dcc8038f151fa21a7c7f14197a32e250420c803e829f085c02580e109c6053c0f78197020a08f42b28447153a105a0cbc04b01c2138c0a7819703d2030c0a18553042e079c0f8823f2cf204f211fc0e32d8609020a7c217009603842718155047a111c222851b029e1a34b998a72829f138c025821701c2055411e8447088a146c0a78a732e665b0c071423d8452193c1b8403197b6240c01888be84671c44317870d0dca0cca117c05301e108b6253824e8447088c25384b318b1088e62684ad187d03e653180bb01f1077608b8ad083b304444fc405980b242fa0ebc04b012106d617c8a6c80c303740da83b7079a09dc6728061268e58e2030c025079a06d413b8ce50c4e19342c5865b24425b0c030924922ee098cb648357230506d61db80dd233a09dcb6184a5053a4ebc8c2801a831f037c91687a881fb122407e417f87a223320b1c3a70f41057e05580908283298c08e89ec82070e0c0da40fb8e8205fa03fc08900fe08a40a08085007e106406181e90a3e05540b1407f886e057c271808500fe00fc20c80c30486089c0cc806b0abe158407d8c6f0bf2040a07dc4e3033210dc0af808501f617e411f40fb807e10641e68dbb01f644ea0b1c0c300de07a421e80d70aca14720a0c089007e1064061843b03d2147c28e81552aa903ee0ec8226807f02240174031903a346a017c02f006218f40af80270d0e209a018c02f006240049c684330186058c0f4802f02be009c28e851f214a419c8ea8cff2112437411784a28063030c0b1802f03d2057c01884330a3a33fc3b99016806300c421e8085004e00fc0cc851b27260bf201fc0312782009c4134031810a05240f8815f004e03ec01881051a4e04fc08c88e304b604bc91080c0806305240ee80fb087a079c10581e902be009c27f8171028200c428d81d7007e063c26e853d100a46b42038401006641da0c7c1e7041607a40a081d7218641c484a822f031d075e88390b9179242347d8830b161a198c583403f83ae063c01f823d20ae3e6422d830b189a12b460041d7a19a434422d92650d56313201fc18f045e08f401f845b24ca3134353909a831f088c62684ad163d00c60f4814102920774061806f004e13fc0b889e9031e075c1168f5b09be00c2116d0c320e2425488d9117045e0c3438b40318062101c3ea87d9100e1d5429e90c320e242541178cee83bb17f42fb907683af42e487d8bc9211a44347b7830d09be2c2207dd01f004e03ec21e8421010a079c0a4820b03d207c40af81d7031e08b4119870903ba553c13386870c25099e0f1824d198507760ee823f862204ba119c02702be56f441341d7804e349ca9a814103ae088e22d903683af06f4111405980b20a4a0b1c4310876058c808817109fe009c017818f03ae1ca480741d7a14a42ac85688031ec9058e21d8431004e06640eb93c102c642ac11f90ac82c7058c13390ea83af10ec218802720be00bc0eb82710b9a10c4291804b02be009c136826f215641f4119872321664bcc85792db20fa186c7ce85eb060e4a048c0869d24d242c2138c4310486148c02580c3036e10ec0af8c7b2a9e1a1c309868311c61d02137c431005e057c343816284db10c421d901083af10c411384d1005e10ec0af802703ae43ac85686f704cf1c9c87941d78862089c268802f02be009c37b8163047e42aa0b1c72904d9) (ReplayFast.packedGroup 6 0xfe2cc81390a6604442bc859106f600fcadb871b0a3103261e891bb237a215c1ca88748167053c62c40b181be460c1e88bf2815b1f7cba140ab8042031a03fc5112379018e28485011f75015e55991f8809f030c0fd403f88d6172201cc0711dad00d6267821e805f044c08a8982801b08ac03f8039001a0de401a400d801a00bc02584450c8610fc30180ad08ee00fc0f181f3081a00e403f80510456050c048870d0d8219740588395071e0de4115890b29de013a01cc0390156060201cc00d005e02a421f840d007201a421f96f1087e180c11594eb1356025a01cc00d005e00e201ac05700fe00d202bc07f00ae0d940634057801a00bc0548e7f1cfa015c74084910d5e0b8c61240578456018c4f2805680c708ac12993c5121500d603c80c6801b014403f822b015200d4b07800d257e050c1088100808f08ac33a954f00c500d6115807f0152003410b8035008e4afc075960f11d2053c01780b300764e840e592f72a1a374406740b3806a08ac0548047005e10f2023c0a9087202ca01ac035008e02a41fb800d01bd00d6115807f001a4afc02380a9005e19fc06080352742037c78782d304722ecc46d8f1a808f10e405480c9008e0034115807f042e00bc42292d52c1e03ac47481ca808f10e402340b38c86192405940cfa96a52c42498c8a80c735641228622801b003401d822b005e01fc05493a1011656b420582c300c6093406782c301d608d40bf9532801b08ac017807f001a02a421e400d815210e400680d501b20b0c43e862d07a2164a06cc845019100362ff8489108a384403282c30c92003206ac24d001901fe054807f012100e60548444805f00e4216802f01a9033e02881428193079c06440ad80a2078c2278918807300bc06480a903cd00be01780390456008a01cc22b004200e40338e10807302b401c8021036e061436a80c68167014405940ad885618ac0548051045602b4059c1e30b5e19bc32840ad8856011e05485ff016500be023802f0c5619cc05480b2805f00e420c822b015a019c70884e3005e46dc0de40b3953206da056c0470152111a023c42d007210ac02880a9016602b42058477008e46dc12540b7804214cc06340478186579c211858b0ea100e61158039019e10b4023829a807308ac0678039015202dc212844709c65afa06ac0a92ddd02de11580a9016e01440f1860b153201ba05bc051016d033e05480510c5610ac30281e3016f113c2d78d19041900e605b80a90832014411580ff00ce10b4b5f801d005e03548db80cf112e0b0c01c80d881ff02a4223804704a5035e4728e82816f008411581b7030a094c03396be8163078c488820081331664065965923f61e442a49436812f11bc4694025804a09dc1db865b06425b24a4140898112008404280148113002459382d317550216529919917c9020e0548118808b011403fc01d00421d0202cc0eb206a406c2818f9280ab074c878404581120244010801d012e10eca694029844601440374027a7ba4f7c5d78058804300a40db81a30042009c1f4805f015e011406e80c100fe0174b9580550e220f2c9ad83850106022411040838042009c1f4807f00aa1c441988029008a017c05780dd018200d402885592d7a0074ab0834680ab008401383e900be02bc02280dd018200d403f805d016e005c041816f00aa02140448224810b18b408340838042009c1f4805f015e011406e80c1006a01fc02e80b7002e5cac0758199017e04bc21691bb0b8a067a02cc70d05f9011603f83cd0052008401383e122ee0fa402f80af00a2017400e8045055e172c052922d0c6646048c185630df2237a022c07f00520084013917707d2017c2ac801d041a06948e1893d0dae1c3446f402980fe008401383e9003a011401480af00be088c06080dd22ee1a0c02c8439271e1b8404c4059a3da235c885404580fe01740d180bc80530084042802900fe008402e8027003a022402280cd0876016404185871a660b946264083876e040c1f0405980fe00840138ed311ae06ca022c0210112011402c80830042009c00e86871da64b54a75805480b301fc010802707d2017400e82b5076e4de49ad8265048d0116041807f0042009c2e8808900ba00741e5935b172e0edc343812f26e21a0c3098223230210ec7e3805917f20d7c773402980fe0084013803b087200a403780cd01ae5ccc2e882fc805310dc010c083005201fc1b4819b07d2008402f8445084e46dc02a402181620da40ce85f9008a066c07f812f09d60544010935b076e0e2ca748105079600740d684ef017a469404e850c816300a4221807f236e02c41b4884b084e0152058c07f0052110c8db86cd0382007444382e50161047e2ef9632820f171417e402983d200a403f819b033a041c09f811e805301fc00e8029027e020c1e5810506d22e5c0ce819b00ba05449ad83e929d20e2c1db8131017a5bbc035805f0ad214348d2809d04fd04c60548069026204ba09fc07f0e2218a403f801d06d24d6c0ce819b076e0cc40a985d10ca100a6014807f00b900a6315807f027e00a40cd413f885e01fc441842b003a10bc1b6962b033e079c048862b1a6a082c03f81972db246ea03fc1bf003a020c09f815500fd009e1b68026837f06fc0f4c369010506fe0cd8155010506e65308c5f2c3631120d1d74b0105)))) (q (q (ReplayFast.packedGroup 6 0x318c00883d10072084c1194017818603ac0638015029e14cc00b80750196012c09c8005007e3bf47a28f33084e230201fc03f002a053c00b80c30196001494d92f700ea3d1201fc015009a001401f404d802e031c06180eb027200140578054802b005c06380c301d604e400280af002a013402ac1690e2201541b18f7e80ab2ffc45f88f2802b031c00280af01ba037c5aa801507363c4a00ac3630029013602680c706c60134063835d17b10136061805700aa0134916968b098e30dc1708b6a80af031c061817880ab0f4400280c3015e0134109946b26220cd41fa8c6305920bbc417918111d20814134404d818603ac00b80c70272048c03c80570316032c3ba86fd184d005e00280c301d602bc55f80c706c6005400b85d7007f0f4406180af0046004410980390ba208cc1fa8c63105e01d413540398046084c1e880c3015e51ac19a8c630659005e06380af018605a43888ab70276256a00ac0af01ba2d5478240118046030c05794730c96318c47e4005800a02bc00a8ad10022030c0758a05157e031c1d381aa802b0044002833f018603ac063801514c229244298a3a802b030c07581390b1e00fc0b18c2c8023001400880150a9a030c05783f51092498c531818100b500560028011018602bc0b4832b00be04640a680228023031c00280c301d6004409c80e880231a1c0578ad10a5a14c48184005818603ac2ac854d0aae0014329880900220054011814f0c9e0204130801710e61e6c3688039009a05041b98055251235cc65484a716e9015606180af03624a6c97b81ca8073005400880050046193c00b80c301021e6c21e86d10ab221cc2a685570ca603ac0578039017e4cc4103812708a648840624039818602bc63181670181005e0028015029e004406180af0aae005c6318285043e10b404886bd0115005e0028015004602040a780110a9a155c3298809018603ac05780910d7a005c05f808b0e220c9489d80dc802f030c2a68557085a46ec27985d90de5005608c8011800a030c057805f086208dc14280c300b1001602a80050072005c06180af088a111c0c284090822103c1ac84f106e6092400880dd00da4ba443a82591021004600f80c301d602bc0088b551e1a141477b4011830a155c8b988a5049a0462002c039002e030c2ae855b0ab215342ab87110ba20ca4192831f00aa1114223807f0c6a1104008800508124ac400a820700d2049c011855b00c6280465d4063829e228c03184951dee3c340bd8e4080d300541118063a03a3e140bd8e6080ab017c00b80a9052a005201cc017018615342ab8039085e015484088b280ab017c061805501d500e606180391a6e10fc00b8075018603ac20482230e82318201cc017018603ac057854d0aae00e43889081065213cc03a842b245a0b0c204822316aa095a01cc373018e030c075801700ea15342ab80390c5610ac27991ef131a020c11180710a663cca01cc14b087e10241114017818602bc0b48c6306460c74193832b002e00e4031806900be10fc301807300eb193c01140738072030c075822311de01c405882c280e302bc5aa4069818602bc00b816906460c741958039018606440754063815e030c0b48323063a0cac00b80690073030c31580e4802f005c2048038802f02bc0618c6307ea1534031805f088a01c45b28ed7002e03e40b380e280c7018c01cc0c3015e15342ab84f50072110a031c0af018605a419580eb032210a404840559f26015428180632241016e06180af1371013606180af0a9a0fd414288e9002e03e2022c4f309f2133c020c0452c3d00be01781d8804708a4011402dac1e23a2011c023005a012c00e8075009a0104061821701c203cc094847d104d010602680750006008c025805b0082111202dc04d003a000c06a8c46809b01d400e8003009656fc2aa891a8047075c05c804d07aa1b04011807d25b2462c00e834306ee016c69b821700e501360eb86c70046016c036842b0c925b0c921813d0402013203ec02300b6525469b405b804610cc07a404d80961b1c07e4023805a00740018649029e02e402580910d82008c04595bf2d86488421f804d00b624541e8807c8117126c0ae85131e25008e001804b01221b1c36080b90116064c011408b80960074adf96ee80e700b405e804b2d0d01268d28568808302e41e8801d236e0104631865908c60512020d1b7017200742a58f250c6a0122016c053005a03c4047402d8172014c020802d00ea03c48db91bd2672181a016c075008202e400e8071084a01cc211802d011e0f44119854a80eb00741bc404183ae08bc075801d01b200540dd80b90096022c03e843f088a0f4436080a5008202ec10d80752d125aac0674041ad86010406240bb817206ec06c822f00fa0f44025808b088a1b04052801d002a2a3405d837902e902ee00e80d9002a02e40f5811d04fa245406740a5803a318c1fa8c871dae02ea047c0eb003a036400a81bb06ee0d0c0b4868f1efd022e0dd801d2b7e08bc05c807d07a2022c36082c51b060e1cab7408b837608bc03e801d2b7e036402980b9009627fc9d0808b001e0294047947080fb007403e40d981721d2401140d581d6007406a888880fb0ddc1a1807c8173012c0af80b881af02d426582ba81ab0ddc1a1871102d201e406b40cf809600741bc87652d0d) (q (ReplayFast.packedGroup 6 0xf82011c0b3095a0024065859b093e150c8c88a3a803b002405980cb0392037403780d91e250036004800d05ae28aa006c00905ce292400e8137147a008c09980f1079607241db8277001a11841b3968b277a4884030946b178e536c0f0400d8012072450b800d1271008e00480b314a61e943e18a2b143e00ac1728a16803b002405982e71492008c0e4804f14a61e94515801d0f86287a011c0eb02e214cc09c80b3019607242d240098052008c063803900ae026417380ef013e00245b5409f813e02ca077c0b30392037403781d51745027e3e181811839026605980a50292549a01cc0230166032c0e48093026a00e404f80f70ed21dac89b87e723fa0164019809912522eaa059c0b301de0b845be40f185c2287a077c0ef0166002416b8bb481df296c02c80ee803b082413b83b7128e034407c8cab12f60a7c46488a704aa0072077c0b32c3630fa057c20900ed025e04b80f0801b02bc00640d797ca28ecb0d807a812f0b9c077401f8afa028c0d0957b0efe1e143c487bf0fd2216c2608469228a0ff4375801e800b001406b4017802e025a013c017004d040600b81b881ff005c9ee40fd802e063a07dc017045903e600b969e81eb005c29440f3800a581a078c0170c6103be00b849c8137001404d409d802e0272074c017123d039600b886c81c7005c08d40df802e0cea06dc0050609036600b81b481ab005c1fc40d3802e1fda067c01708a9033600b8bae819300144ab40c5802e2212061c0052ae1030600288ce81770014a7940b9802e159a05bc01727bd02c6002915a815f005c8c140ad802e4602052c017186d026600b8bc48123005c62f408f802e1a5a045c0170d31020e00b86828103005c60c407f802e297a03ec01715b501ee00b8bf880ef00142b44075802e291a039c01714d901c600b8a0280df005c06f406d802e3132034c00500f5018e002806e809300148c980488053005c00284a1005100ce00b800500a624d40d38177026a0ee41e683e119ca00f45ca83a1230646048fb812d00121be4b6482f509de57e40be956f00660c74064405f800a079202ec0050199016e00b80fa80b300140db4057802e1d0202ac00501b5013612e80ac809702a42ed40338bea110a018c0330061010e0a78c0a807f008460e403980163552011c02109cd007e05a84f2803b008c4064017800a012c0668121002e08a400e80eb185a22a45ec401d809607c400b8229003a276400b82291492005c114801f0d5a007cabc878910b6005c11493fb1859007e00281d0802f00140e8800501e6012c00b81430096007c34383d7003a014c02887730c1e4094253814e802f03ac00f8017007231a45688a61043a0bfa01cc00501d614cc1b1804b19421bbc3008c692dca21541de8779155a076c099818b00ee1a1c2b8401f800a03cc0e8801f01d614cc34387732061007e00281c7002e03cc1b181d1035e525400f853915a20f0c68d8c44803f00140e3804b03a203cc00e901d0256053c7ac84a7136d005e00b801f147a001407981d1002e5684607401f800a012c0668017003a274400b822f01d6303c4548bcc802f012c0af83070f2a08bc002804b01c2005c1a683bf003a071c2f68d1b0ede298200bc307003a034c002801f002e0744616401f80960c1c43180e1185a1bbc070814300a61ab4a8a8a48802f14e426c8307003e56f44374015800a02d408f84ed27c900468cc8a610dea044c343802105d1001606180eb002e004400280ab015e2b6c09c80390166032c00a4017802e057c0024039816e001200bc0110166001405580af00962b6c09c80cb0a6600560028021018602bc2d2401181860014008810d18a9004602b82e5000a00e41db80110196005401f8005018607041e58059002e024c166403f81860014008801505ca00e41db803f038100e60088015095a030c00280ab038200e41c380eb0a660264344868b05c219f43258b4a80730014061801503820f2c00b83670cf9004600a84ad0186070401c80af00222a4c00286a3009a0f3400b836705b62a02008c0050d4601341e68021015e15742ad865b04ee2ab400480430021013605780dd01be1fdc5aa8f12802b001400a805500ae02acb2c878d0f0201340778c9a807f001405583cb002e0d9c01f8b0280af030c075404d80aa013400a80c305ae03ac00283b7019602acb2c878d0f02226c02b8017079a2e4a02bc00500ae02aa02cc00501560f2c00b8057867e55da02ac005009a0edc00a80cb095a030c05580eb2cb21e443b682e500aa04d40498ca680ab00140618903142e0f2c1b38016809b013417282e1000a030c50f8bdd0f7a2baa026c0150186001405582e1170e2d6c01fd659027204243c74015802a00e600280af076e0ee46034015815e030c0028ad70e0a2adc1e58015002f0f840024011800a02ac1ae83cb015e05dc502810f002200561b382e51501004600283e300be3d9a002c0150022001400e80af15b5005617380af157e0046061800500ba00740088c59186e29b4a9391370f8a1e3417d8bf8802300441e18c270196001400e8741015e030c002805d01223c64b6180a92e1a49247604011802a0b9c061800500ba309c9db878d0f022f6459b83ad03fa004460e40158186001402e82e7149100460548d50800b001406180af002a008c026801701ba) (ReplayFast.packedGroup 6 0x6a4003800102ee02f405d96790cb625ec07f82f4801f000c1e78147000a001c0b9816d02ee5bbc11880bd0176462c07c897a801b000c0a381a9000e02d402e800b001a081c0118076801b02d400183cf000205c42af84cb01810006003800500060f2c00080b5001e0edc031816d02e6002c18e800d0352051c0ab8018801b000402a8005000e0004007800302da05cc18e80b500c6002c1db83cb04120e843fc84d70a660034075400f8002001c00281890106033c5c84001800e00140b680010006003c343949501d614cc1e580c302ca001c0bb800506ce0c9c00a8005278607fc3b385cd2376110a000c003001e525407585330796030c0b28157028e06a40b883b7024a0f8419383b1002e000400cc3a111a2570406440178d0e000c0038177000a005600b84a909463dd2007c00915a2003c29c80071eb1003e0048003000e05dc08b400782e2003c0018015026a00f443581a700a6001c00282170286002c03b8033012a007c0ad80db24c6501c0c6401582e204ac007805501c2002c26580b5015e003c0b8812b01c2002c26580b50696001c001800500aa114c024850d079a027413f400f801203ac2998003000e00e4002800f024a2a0403c8e62801f03ac299800502e2003c9828524801f0024001800700720f2c0758533000a069c04983b900625b441f08a811cee1384649804d09ad001e001800502e206a400c8165030e04ac37f805d00aa001c005801503f203ac2998524800b00a4013800f000a021c0b89263025621ac02980f3028500a6007802e804f0024014800f006a009c2988f5f0012000c01480050062003c0ee4027801e0014014800302e200c4095400f80ba002421d8035000a000c014843702fa00e41b380eb0a6602a4092802701be0ecc1ae90c4800b00240018035005205c4b07802b016a0014075802d0a6600e41e5803b007e00dc27e81272b5a003c03381a7077204d49e5805d00aa2a0407e8d83017e0c7c21d800b28e24ee4023403f805600d4636805c807701949d084fd007613e2015c00900522b44001803f02ee00ac172800900522a02017c009000605dc0148ad10a7200d40b88531005e3dd201fc171113900d6001803f006a1a1c0b880050dba171438787bd001205c401f80350d0e00142e286dd0996021c794821f122e047c04786f300521bfc079881900e2466403d403f91ae00d63438043006a01742188318806b00a40b888e9050a00fc01a40438d0e0634218805c8073070400486ec806300243de883501d500ae00480292b4201c2014c0590086000c0b28019006205c401c80870dfe051c008805d005210dc21d8c6d01d600ac01a80b70b8a14cc12f808b2aad010e0018165003200c40b88039010e1bfc1ae814700b20c24008806d00ba00a421b80eb006a14cc0b5812506ce34cc76840398006059400c85fb0072010c02a868701ca03a47af4043800600640188171028e2114ad6803b00724afc1e780c32d7e05942fd835d03520044036805d047600a4ac7843b01d65b0429988d11a6617c41938ed0807305c400181472b5a00ecb0781650bf600c400c8059002200e402e802909f202b421d80eb016e14ccaab403180b200c40018165028e06a40b88043000a0174b60800b257e234406a40438062000c0a38019061205940b8805d010e10dc37f84f9032a00d405b816b024a0d9c062835f030500c601880870062000c0a3801906120f3c03d8041076e0f84042961b04c2000c1db816500320a8414e865f0192056407640418006006404180c506be3aea018c003028e0064184817102ca17ecad683cf01865afc01d804100620076001801901c6007407a40318106010c81690031f9a3aec29c80a10061010e00180830032287c53085390f4d0106001801900f60224b0d82e5141100fe21b805c807302d402280410df2133410f402b8dfe047c27c4029832a042c216818c8047047c4e2400d899602d400681c306460c7404d400d864a0c7c04d40038006015c02f40038012000c006802185ce01f2006c0210007000c0068083019e015c823400d801a02a402b81c4801b000c0068a1f00520b7c0114029801a0b7403a400380060144054805700d1000e006805b0052000c173807e800707b41738003012e00ac0404029801a016c0b88a410a7204ac3568a410dde01d451f86631eea02e47b94023801a2922010c009157d007e004806f01a6228a00ec5390e05003600682e7001a586c60e95a1009630b2006c0a5001a0d8c03d8091107a2d62006c0a506c6136402a806d1a3615f4051952d06fa0efc16e87850fd20b8c006804311ee46e4a14807a801b02941b1805500da346c1de952d001a077c09987830ef2058407587ff00f5003603e800981660074010806d089603ec0068009035e166cad0801f0201008600e800d0012012cad08090803b02cc256800d02e2032c0e4801d0152085c78580eb18c6323a00ec009001a06bc8cc80d6801b003417380ab00ae0024059800d07860e9c95b818100d9003600680ab014900360558057018e00340c0803e801b002405981f70d52002405980cb0b362314b35837b0ec21fd2004c01d001a0024063802114910076173800900e500360048073001203c4059800905ce2924065859b001a07343c688510f221d6400e80230d1207241e683b701a2))) (q (ReplayFast.packedGroup 2 0x5dc0068011001e0edc05e8040801f003c0058007001a00140b98015002e006400e8b908033000c0a381a90002001c0bb8171054625ec1ca808c802f000c00783cf07ce01ac005814703520014003817302da00040b8808301fe033407c86570162005c17a808c802f009400d4015801e002c00183cf028e) (q (ReplayFast.packedGroup 1 0x2ac000c003000e05dc0008171001a00140b98059039e0824b77800b001e039caf287710cb5003e0048003000e05dc0068059014d003602c8003000e) (ReplayFast.packedGroup 0 0x80130006002455f80090041000600080c68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34486 : (runProg 6 (evenMask 217) (s34486,get4 s34486 0) p34486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h62 h63 h64 h80 h88 h90 h100 h103 h108 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R (R Z7447 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z932,Z5067,Z932,Z932⟩,⟨(R Z1733 u36 36),(R Z5672 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2550 113),Z6608,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4126,(R Z7581 u108 108),(R u100 Z177 100)⟩,⟨Z1095,(R (R Z5207 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1968,Z5986,Z1968,Z1968⟩,⟨Z2783,Z6835,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),(R Z4435 u90 90),(R Z7800 u108 108),(R u65 Z440 65)⟩,⟨Z1329,(R Z5347 u90 90),Z1329,Z1329⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨Z2999,(R (R Z7068 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z580,(R (R Z4720 u63 63) u127 127),Z580,Z580⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5493 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),Z6368,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,(R (R Z7297 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R (R Z7463 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z983,Z5104,Z983,Z983⟩,⟨(R u100 Z1799 100),(R Z5726 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z261 8),Z4196,(R Z7629 u64 64),(R u8 Z261 8)⟩,⟨(R Z1144 u88 88),(R Z5235 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6902 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z498,Z4520,(R (R Z7832 u64 64) u108 108),Z498⟩,⟨Z1391,Z5383,Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z6252,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3062 60),(R Z7106 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4938,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z5538,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6420,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R Z7346 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7479 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u24 Z1000 24),Z5141,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u100 Z1867 100),Z5796,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2651 u36 36),(R (R Z6733 u16 16) u80 80),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R Z299 u72 72),Z4280,Z7710,(R Z299 u72 72)⟩,⟨(R Z1196 u88 88),Z5280,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨Z2871,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z536,Z4596,Z536,Z536⟩,⟨Z1414,(R Z5418 u90 90),Z1414,Z1414⟩,⟨(R u45 Z2298 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7157 u64 64) u108 108),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4972,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5577,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6512,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3595,(R (R Z7398 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4055,Z7516,(R u65 Z115 65)⟩,⟨Z1029,(R (R Z5177 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1941,Z5853,Z1941,Z1941⟩,⟨(R u62 Z2742 62),(R (R Z6785 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4344,Z7743,(R Z352 u103 103)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5316,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2152,Z6136,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z7002 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R (R Z4646 u63 63) u103 103) u127 127),Z557,Z557⟩,⟨(R u60 Z1431 60),(R Z5456 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2323 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,(R (R Z7200 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5029 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5620 u90 90),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6560,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R (R Z7419 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R (R Z7451 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z957,(R Z5075 u90 90),Z957,Z957⟩,⟨(R u100 Z1749 100),(R Z5682 u103 103),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),Z6620,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4148,Z7588,(R u100 Z187 100)⟩,⟨(R u24 Z1108 24),(R Z5214 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1973,Z5994,Z1973,Z1973⟩,⟨Z2787,Z6861,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),(R Z4448 u90 90),Z7804,(R u65 Z452 65)⟩,⟨Z1362,Z5356,Z1362,Z1362⟩,⟨Z2209,(R Z6208 u108 108),Z2209,Z2209⟩,⟨Z3041,(R (R Z7073 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),(R Z4908 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1487 93),Z5499,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6384,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,(R (R Z7301 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z988,Z5111,Z988,Z988⟩,⟨(R u100 Z1845 100),Z5733,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2603 113),Z6676,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R Z4224 u103 103),Z7692,Z281⟩,⟨Z1148,(R Z5241 u90 90),Z1148,Z1148⟩,⟨Z2038,Z6036,Z2038,Z2038⟩,⟨(R u24 Z2844 24),Z6924,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z507,Z4527,(R Z7847 u64 64),Z507⟩,⟨Z1395,(R Z5390 u103 103),Z1395,Z1395⟩,⟨Z2243,Z6260,Z2243,Z2243⟩,⟨(R u60 Z3072 60),Z7125,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4945,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5555,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2457 u16 16),Z6428,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,Z7364,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R (R Z7484 u16 16) u80 80),Z87⟩,⟨Z1004,(R (R Z5147 u63 63) u127 127),Z1004,Z1004⟩,⟨Z1871,(R (R Z5806 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u100 Z2666 100),Z6750,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u8 Z308 8),Z4298,(R Z7716 u108 108),(R u8 Z308 8)⟩,⟨Z1200,(R Z5286 u103 103),Z1200,Z1200⟩,⟨(R u45 Z2096 45),Z6106,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2878,Z6963,Z2878,Z2878⟩⟩,⟨⟨Z542,Z4604,Z542,Z542⟩,⟨Z1418,Z5427,Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7171 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z724,(R Z4986 u90 90),Z724,Z724⟩,⟨(R u29 Z1567 29),(R Z5589 u90 90),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),Z6528,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3618,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4071 u90 90),(R Z7532 u108 108),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),Z5183,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1946,Z5902,Z1946,Z1946⟩,⟨(R u62 Z2751 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4365 u63 63) u127 127),(R Z7775 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u24 Z1223 24),Z5323,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2161,Z6146,Z2161,Z2161⟩,⟨Z2942,(R Z7015 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z561,Z4652,Z561,Z561⟩,⟨Z1445,Z5460,Z1445,Z1445⟩,⟨(R u109 Z2328 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3392,(R Z7247 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5036,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5627 u90 90) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6572,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R (R Z7434 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R (R Z7455 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z962,Z5081,Z962,Z962⟩,⟨(R u100 Z1753 100),Z5693,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2558 113),(R Z6630 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4160 u103 103),Z7609,(R u65 Z221 65)⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨Z1983,(R Z6002 u108 108),Z1983,Z1983⟩,⟨Z2810,(R Z6873 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z472,(R (R (R Z4466 u63 63) u90 90) u127 127),Z7808,Z472⟩,⟨Z1374,Z5364,Z1374,Z1374⟩,⟨Z2229,Z6220,Z2229,Z2229⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7077 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4921,Z594,Z594⟩,⟨(R u93 Z1491 93),(R Z5515 u90 90),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6396,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R Z7305 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u1 Z44 1)⟩,⟨Z992,(R (R Z5119 u90 90) u103 103),Z992,Z992⟩,⟨(R u100 Z1851 100),Z5739,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2613 113),Z6696,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,(R (R Z4251 u63 63) u127 127),Z7701,Z291⟩,⟨(R u24 Z1155 24),Z5251,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2045 8),Z6064,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2852,(R (R Z6936 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z511 u90 90),Z4538,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1406,Z5398,Z1406,Z1406⟩,⟨Z2249,Z6272,Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7143,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4951 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5561 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6440,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3566,Z7371,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z1008 24),Z5161,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),(R Z5823 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2676 u124 124),(R (R Z6764 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z320,(R (R Z4312 u63 63) u127 127),Z7720,Z320⟩,⟨(R u24 Z1205 24),(R (R Z5297 u63 63) u127 127),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2889 u88 88),(R Z6985 u108 108),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z546,(R (R Z4619 u63 63) u127 127),Z546,Z546⟩,⟨(R u60 Z1423 60),(R (R Z5435 u90 90) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2315 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,(R Z7187 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5001 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5600 u90 90) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R Z7408 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R Z7546 u108 108),(R u65 Z129 65)⟩,⟨(R Z1041 u88 88),Z5194,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1950,Z5962,Z1950,Z1950⟩,⟨Z2764,(R Z6799 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z366 8),Z4386,(R (R Z7781 u64 64) u108 108),(R u8 Z366 8)⟩,⟨(R u93 Z1293 93),Z5329,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6156,Z2182,Z2182⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7022,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z565,(R (R Z4671 u63 63) u127 127),Z565,Z565⟩,⟨(R (R Z1461 u90 90) u124 124),Z5476,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6344 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3417,Z7269,Z3417,Z3417⟩⟩,⟨⟨Z906,(R (R Z5050 u63 63) u127 127),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5638 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,(R (R Z7438 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7459 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z970,Z5093,Z970,Z970⟩,⟨Z1765,(R (R Z5704 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6644 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4176,Z7618,(R u65 Z233 65)⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨Z1994,Z6012,Z1994,Z1994⟩,⟨(R Z2835 u127 127),Z6892,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z486,(R (R Z4510 u63 63) u127 127),(R Z7820 u108 108),Z486⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨Z2233,Z6238,Z2233,Z2233⟩,⟨(R u60 Z3055 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4930,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z7314,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R (R Z7475 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u24 Z996 24),(R Z5123 u90 90),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u100 Z1860 100),(R Z5790 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2617 113),(R Z6708 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4258,Z7706,(R Z295 u72 72)⟩,⟨Z1191,(R Z5260 u103 103),Z1191,Z1191⟩,⟨(R u100 Z2068 100),(R Z6076 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2861 u64 64),(R (R Z6940 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4552 u63 63) u127 127),Z519,Z519⟩,⟨Z1410,Z5404,Z1410,Z1410⟩,⟨(R u60 Z2258 60),Z6282,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7152 u108 108),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z696,Z4962,Z696,Z696⟩,⟨(R u93 Z1529 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6500,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3575,(R Z7380 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7496,(R u1 Z101 1)⟩,⟨Z1019,(R Z5167 u103 103),Z1019,Z1019⟩,⟨Z1931,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z6778 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4327,Z7730,(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5306 u63 63) u127 127),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨Z2893,Z6990,Z2893,Z2893⟩⟩,⟨⟨Z551,(R Z4627 u103 103),Z551,Z551⟩,⟨Z1427,(R Z5439 u90 90),Z1427,Z1427⟩,⟨(R u109 Z2319 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5011 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u24 Z1611 24),(R (R (R Z5607 u63 63) u90 90) u127 127),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R (R Z7414 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4118 u63 63) u127 127),Z7554,(R u8 Z158 8)⟩,⟨(R u93 Z1076 93),(R Z5200 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,Z5974,Z1962,Z1962⟩,⟨Z2776,Z6815,Z2776,Z2776⟩⟩,⟨⟨Z406,(R (R Z4418 u63 63) u127 127),(R Z7796 u64 64),Z406⟩,⟨Z1322,Z5336,Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R (R Z6176 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7059,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z573,(R (R Z4706 u63 63) u127 127),Z573,Z573⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5482 u103 103),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,(R Z7291 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z922,(R Z5060 u90 90),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5649 u63 63) u90 90) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3708,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R (R Z7448 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),Z5069,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1734 u36 36),Z5675,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2551 113),Z6612,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z181,Z4130,Z7582,Z181⟩,⟨(R u24 Z1096 24),(R Z5209 u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R Z2784 u126 126),Z6837,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4442 u90 90),(R Z7801 u108 108),(R u65 Z441 65)⟩,⟨Z1330,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1330,Z1330⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨(R u60 Z3002 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z581,Z4904,Z581,Z581⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z6374 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,(R (R Z7298 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R (R Z7464 u16 16) u80 80),Z35⟩,⟨Z984,Z5108,Z984,Z984⟩,⟨(R u100 Z1800 100),(R Z5727 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2590 49),Z6664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4206,(R Z7631 u64 64),(R u8 Z262 8)⟩,⟨(R Z1145 u88 88),(R Z5238 u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,Z6024,Z2032,Z2032⟩,⟨Z2840,(R Z6910 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z500,(R Z4522 u103 103),Z7833,Z500⟩,⟨Z1392,Z5385,Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z6254,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3066 60),Z7120,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4939 u90 90),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R (R Z5541 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2435,(R Z6422 u108 108),Z2435,Z2435⟩,⟨Z3500,Z7351,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R Z7480 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u24 Z1001 24),Z5142,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5798,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2660 100),Z6737,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z300,(R Z4284 u103 103),(R Z7712 u108 108),Z300⟩,⟨(R Z1197 u88 88),Z5281,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6096,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,Z6948,Z2872,Z2872⟩⟩,⟨⟨Z538,Z4599,Z538,Z538⟩,⟨Z1415,Z5420,Z1415,Z1415⟩,⟨(R u45 Z2299 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7160,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4978 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z6516,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R Z7400 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,Z7517,(R u65 Z116 65)⟩,⟨Z1030,Z5178,Z1030,Z1030⟩,⟨Z1942,(R (R Z5856 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u62 Z2748 62),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z354 8),Z4348,(R Z7747 u64 64),(R u8 Z354 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5318,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z7009 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R (R Z4647 u63 63) u103 103) u127 127),Z558,Z558⟩,⟨(R u60 Z1432 60),Z5457,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2324 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5031 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5621 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R (R Z7420 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z958,Z5076,Z958,Z958⟩,⟨(R u100 Z1750 100),(R Z5683 u103 103),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),Z6624,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4155,Z7599,(R Z188 u72 72)⟩,⟨(R u24 Z1111 24),Z5215,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨Z2797,(R Z6862 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z455,(R Z4452 u90 90),Z7805,Z455⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨Z2210,Z6210,Z2210,Z2210⟩,⟨Z3045,(R (R Z7074 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z590 u16 16),Z4910,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R (R Z7302 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z41 1)⟩,⟨Z989,(R (R Z5114 u63 63) u127 127),Z989,Z989⟩,⟨(R u100 Z1847 100),Z5734,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2604 113),Z6680,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z4228,(R Z7698 u108 108),Z282⟩,⟨(R u24 Z1149 24),(R Z5242 u90 90),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u8 Z2039 8),(R (R Z6042 u16 16) u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2846,(R (R Z6932 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z508 u90 90),Z4528,(R Z7852 u64 64),(R Z508 u90 90)⟩,⟨Z1396,(R Z5392 u103 103),Z1396,Z1396⟩,⟨(R u60 Z2245 60),Z6264,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7126,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4946,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6432,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3551,Z7367,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R (R Z7485 u16 16) u64 64) u80 80),Z88⟩,⟨Z1005,(R Z5157 u103 103),Z1005,Z1005⟩,⟨(R u45 Z1873 45),(R (R Z5810 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2667,Z6751,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z309 8),Z4300,(R (R Z7717 u64 64) u108 108),(R u8 Z309 8)⟩,⟨(R u24 Z1202 24),(R Z5287 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z6108,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2880,(R Z6964 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z543,Z4607,Z543,Z543⟩,⟨Z1419,(R (R Z5430 u63 63) u127 127),Z1419,Z1419⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6310 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,(R (R Z7173 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4990 u63 63) u90 90) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5593 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R Z6532 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R Z7405 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,Z7533,(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1947,Z5910,Z1947,Z1947⟩,⟨(R u62 Z2754 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4366 u63 63) u127 127),(R Z7776 u108 108),(R u8 Z360 8)⟩,⟨Z1254,(R (R Z5326 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2171,Z6148,Z2171,Z2171⟩,⟨Z2946,(R Z7016 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z562,Z4656,Z562,Z562⟩,⟨Z1447,(R (R Z5463 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2329,(R (R Z6340 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3393,Z7259,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5041 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R (R Z5631 u63 63) u90 90) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,(R Z6576 u108 108),Z2522,Z2522⟩,⟨Z3677,(R (R Z7435 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R Z7456 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z967,Z5083,Z967,Z967⟩,⟨(R u100 Z1754 100),Z5694,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2574,(R Z6632 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z4163,(R Z7611 u64 64),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5221 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1984,(R Z6004 u108 108),Z1984,Z1984⟩,⟨Z2817,Z6885,Z2817,Z2817⟩⟩,⟨⟨Z475,(R (R (R Z4467 u63 63) u90 90) u127 127),Z7815,Z475⟩,⟨Z1377,(R Z5365 u103 103),Z1377,Z1377⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4922,Z599,Z599⟩,⟨(R u93 Z1492 93),(R (R (R Z5520 u63 63) u90 90) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),(R Z6398 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3465,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u1 Z45 1)⟩,⟨Z993,(R Z5120 u90 90),Z993,Z993⟩,⟨(R u100 Z1854 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2614 113),Z6701,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,(R (R Z4252 u63 63) u127 127),Z7702,Z292⟩,⟨(R u24 Z1158 24),Z5253,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2046 8),Z6068,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u24 Z2853 24),(R (R Z6937 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z512,Z4539,Z512,Z512⟩,⟨Z1407,Z5399,Z1407,Z1407⟩,⟨(R u60 Z2252 60),Z6276,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7145 u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4952,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5562 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2469,Z6444,Z2469,Z2469⟩,⟨Z3569,Z7375,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,Z7490,(R u1 Z92 1)⟩,⟨Z1009,(R (R Z5164 u63 63) u127 127),Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R Z5824 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6768,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4314,Z7721,Z340⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5298,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2122 109),Z6116,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2890 u88 88),Z6986,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z547,(R (R Z4620 u63 63) u127 127),Z547,Z547⟩,⟨Z1424,(R Z5436 u90 90),Z1424,Z1424⟩,⟨(R u109 Z2316 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,(R (R Z7191 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z750,Z5005,Z750,Z750⟩,⟨(R u93 Z1591 93),(R Z5601 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R (R Z7409 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R Z7547 u108 108),(R u65 Z130 65)⟩,⟨Z1042,(R Z5195 u90 90),Z1042,Z1042⟩,⟨Z1953,Z5966,Z1953,Z1953⟩,⟨Z2770,Z6803,Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4392 u103 103),Z7784,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1299 93),(R Z5332 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),Z6164,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z2962 60),Z7024,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z567,(R (R Z4672 u63 63) u127 127),Z567,Z567⟩,⟨(R (R Z1462 u90 90) u124 124),Z5477,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2333 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,(R Z7273 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z907,(R (R Z5053 u63 63) u127 127),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5639 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3684,(R (R Z7439 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z979,Z5096,Z979,Z979⟩,⟨(R Z1787 u36 36),Z5720,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2579 49),(R Z6648 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4186 u63 63) u127 127),Z7619,(R u65 Z239 65)⟩,⟨Z1141,Z5230,Z1141,Z1141⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨(R Z2836 u103 103),Z6893,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z489,(R (R Z4511 u63 63) u127 127),(R Z7821 u108 108),Z489⟩,⟨Z1388,Z5369,Z1388,Z1388⟩,⟨Z2235,Z6240,Z2235,Z2235⟩,⟨(R u60 Z3056 60),Z7098,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4932,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5535,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z6414,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,Z7318,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z7476 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z997,(R (R (R Z5126 u63 63) u90 90) u127 127),Z997,Z997⟩,⟨(R u100 Z1863 100),(R Z5791 u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2626,(R Z6712 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z296 u72 72),Z4260,Z7707,(R Z296 u72 72)⟩,⟨Z1193,Z5263,Z1193,Z1193⟩,⟨Z2070,Z6080,Z2070,Z2070⟩,⟨Z2867,(R (R Z6941 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z522,(R Z4591 u103 103),Z522,Z522⟩,⟨Z1411,(R (R Z5407 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u60 Z2261 60),Z6284,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7154 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z714,(R (R Z4965 u63 63) u127 127),Z714,Z714⟩,⟨(R u93 Z1534 93),Z5572,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6502,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3589,(R (R Z7382 u64 64) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,Z7498,(R u1 Z102 1)⟩,⟨Z1023,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1023,Z1023⟩,⟨Z1936,(R (R Z5842 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2726 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4328,(R Z7734 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1214 24),(R (R Z5309 u63 63) u127 127),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨(R u49 Z2895 49),(R Z6994 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z4628 u103 103),Z554,Z554⟩,⟨(R u60 Z1428 60),(R (R (R Z5442 u63 63) u90 90) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2320 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R (R Z7196 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z773 u80 80),(R Z5021 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5617 u90 90) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R (R Z7415 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4119 u63 63) u127 127),(R Z7565 u64 64),(R Z165 u36 36)⟩,⟨(R u93 Z1077 93),Z5201,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨Z2779,(R Z6817 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4420 u63 63) u127 127),(R Z7797 u108 108),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z5339 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7060,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z574,(R (R Z4707 u63 63) u127 127),Z574,Z574⟩,⟨(R u29 Z1468 29),(R Z5483 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6358,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3437,(R (R Z7293 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z928,Z5064,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3710,(R (R Z7444 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R (R Z7449 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),(R (R Z5072 u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1735 u36 36),(R (R Z5679 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2552 113),Z6614,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4132,Z7583,(R u100 Z182 100)⟩,⟨(R u24 Z1106 24),Z5211,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨(R Z2785 u126 126),(R Z6838 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u90 90),(R (R Z7802 u64 64) u108 108),(R u65 Z446 65)⟩,⟨Z1331,Z5352,Z1331,Z1331⟩,⟨Z2199,Z6202,Z2199,Z2199⟩,⟨(R u60 Z3009 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z585,Z4905,Z585,Z585⟩,⟨(R u93 Z1485 93),Z5495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R Z6376 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3455,(R (R Z7299 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R (R Z7465 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z985,Z5109,Z985,Z985⟩,⟨(R u100 Z1801 100),(R Z5728 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2591 49),Z6668,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4218,Z7688,(R u8 Z263 8)⟩,⟨Z1146,(R (R Z5239 u90 90) u103 103),Z1146,Z1146⟩,⟨Z2033,(R Z6026 u64 64),Z2033,Z2033⟩,⟨Z2841,Z6912,Z2841,Z2841⟩⟩,⟨⟨Z503,(R Z4523 u103 103),(R Z7836 u64 64),Z503⟩,⟨Z1393,Z5386,Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z6256,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7121 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4940,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5551 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2446,(R Z6424 u108 108),Z2446,Z2446⟩,⟨Z3505,(R Z7352 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R (R Z7481 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z1002 24),Z5143,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z5801 u63 63) u127 127),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2661,Z6748,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z304 8),Z4288,(R Z7713 u108 108),(R u8 Z304 8)⟩,⟨(R Z1198 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6100 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2874,(R Z6952 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z539,Z4600,Z539,Z539⟩,⟨Z1416,Z5422,Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7161,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4979 u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2493 49),Z6520,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3614,(R (R Z7402 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,Z7519,(R u65 Z117 65)⟩,⟨Z1031,Z5179,Z1031,Z1031⟩,⟨Z1943,(R (R Z5859 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u62 Z2749 62),(R (R Z6787 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4354,(R Z7769 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5320,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2157,(R Z6142 u108 108),Z2157,Z2157⟩,⟨(R u113 Z2934 113),Z7011,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R (R (R Z4648 u63 63) u103 103) u127 127),Z559,Z559⟩,⟨(R u60 Z1433 60),Z5458,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2325 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5032 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R (R (R Z5624 u63 63) u90 90) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6568 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,(R (R Z7421 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R (R Z7453 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z959,Z5077,Z959,Z959⟩,⟨(R u100 Z1751 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2556 113),(R Z6626 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z4156,Z7606,Z194⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨(R Z2808 u63 63),(R Z6863 u108 108),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z459,(R Z4454 u90 90),Z7806,Z459⟩,⟨Z1369,Z5359,Z1369,Z1369⟩,⟨Z2211,Z6212,Z2211,Z2211⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7075 u16 16) u80 80) u108 108),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),Z4912,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),Z6390,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3462,(R (R Z7303 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z990 24),(R Z5116 u90 90),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u100 Z1848 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2605 113),(R Z6688 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z4238,Z7699,Z283⟩,⟨(R u24 Z1151 24),(R (R (R Z5246 u63 63) u90 90) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u8 Z2040 8),Z6048,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u24 Z2847 24),(R (R Z6933 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z509 u90 90),Z4534,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1400,(R Z5393 u103 103),Z1400,Z1400⟩,⟨Z2246,(R Z6268 u108 108),Z2246,Z2246⟩,⟨(R (R u60 Z3078 60) u64 64),Z7137,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4947,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5559 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6434,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3563,(R Z7369 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R (R Z7486 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u24 Z1006 24),Z5158,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1886 45),(R (R Z5813 u63 63) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u100 Z2670 100),(R Z6757 u108 108),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4309 u63 63) u127 127),Z7718,(R u8 Z310 8)⟩,⟨(R u24 Z1203 24),(R Z5288 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2883,Z6982,Z2883,Z2883⟩⟩,⟨⟨Z544,Z4608,Z544,Z544⟩,⟨(R u60 Z1420 60),(R Z5432 u90 90),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),Z4991,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5597 u63 63) u90 90) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R Z7406 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,Z7536,(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R (R Z5189 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z5956,Z1948,Z1948⟩,⟨Z2757,(R (R Z6791 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4368 u63 63) u127 127),(R Z7778 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1255 29),(R Z5327 u90 90),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2172,Z6152,Z2172,Z2172⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7017 u108 108),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z563,Z4660,Z563,Z563⟩,⟨Z1456,(R Z5473 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2330 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R Z7265 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z883,Z5042,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5633 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,(R (R Z7436 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7457 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z968,Z5084,Z968,Z968⟩,⟨Z1756,(R (R Z5697 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2575,(R Z6636 u108 108),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z4164,(R Z7612 u108 108),(R u65 Z227 65)⟩,⟨Z1138,(R Z5222 u90 90),Z1138,Z1138⟩,⟨Z1987,Z6006,Z1987,Z1987⟩,⟨Z2820,(R (R Z6886 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z478,(R (R (R Z4468 u63 63) u90 90) u127 127),(R Z7816 u64 64),Z478⟩,⟨Z1380,Z5366,Z1380,Z1380⟩,⟨Z2231,Z6228,Z2231,Z2231⟩,⟨(R Z3051 u127 127),(R (R Z7079 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z605,Z4923,Z605,Z605⟩,⟨(R u93 Z1493 93),Z5525,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z7311,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z62 65)⟩,⟨(R u24 Z994 24),(R Z5121 u90 90),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1856 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2615 113),Z6704,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z293,Z4254,Z7703,Z293⟩,⟨Z1167,Z5254,Z1167,Z1167⟩,⟨(R u8 Z2050 8),Z6072,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2856 24),(R (R Z6938 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z517,(R (R Z4550 u63 63) u127 127),Z517,Z517⟩,⟨Z1408,(R (R Z5402 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 Z2254 60),Z6278,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7150,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4955,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2475,(R Z6448 u64 64),Z2475,Z2475⟩,⟨Z3572,(R Z7376 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R Z7494 u108 108),(R u1 Z99 1)⟩,⟨Z1017,(R Z5165 u103 103),Z1017,Z1017⟩,⟨Z1924,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6771,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R Z4318 u90 90),Z7723,Z343⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5299,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2128 109),Z6118,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2891 u88 88),Z6987,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z548,(R Z4623 u103 103),Z548,Z548⟩,⟨Z1425,(R Z5437 u90 90),Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R (R Z7192 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z767,Z5007,Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z5602 u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z6542 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z4099,(R Z7550 u108 108),Z139⟩,⟨(R u29 Z1044 29),Z5196,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1954,(R (R Z5970 u16 16) u80 80),Z1954,Z1954⟩,⟨Z2772,(R Z6805 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4396,Z7785,(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1304 u90 90),Z5333,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2184 u108 108),Z6170,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u62 Z2965 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,(R (R Z4691 u63 63) u127 127),Z568,Z568⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5480 u63 63) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2334 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,(R Z7275 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z908,Z5057,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5642 u63 63) u90 90) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3688,(R (R Z7441 u16 16) u80 80),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z31 65)⟩,⟨Z980,Z5098,Z980,Z980⟩,⟨(R Z1788 u36 36),(R (R Z5724 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2587 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,(R (R Z4187 u63 63) u127 127),Z7620,Z244⟩,⟨(R Z1142 u88 88),Z5231,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1999,Z6016,Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6894 u108 108),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z492,(R (R Z4512 u63 63) u127 127),(R Z7824 u108 108),Z492⟩,⟨Z1389,(R (R Z5372 u63 63) u127 127),Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z6242,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3060 60),Z7099,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4936 u63 63) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5536,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6416,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z7344,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R (R Z7477 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z998,(R (R Z5137 u63 63) u127 127),Z998,Z998⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5792 u103 103),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2628,(R (R Z6716 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),(R Z4262 u90 90),Z7708,(R Z297 u72 72)⟩,⟨Z1194,Z5264,Z1194,Z1194⟩,⟨(R u100 Z2073 100),Z6084,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2868,(R (R Z6943 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z528,(R Z4592 u103 103),Z528,Z528⟩,⟨Z1412,(R (R Z5411 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2264 u36 36),Z6288,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3310,(R Z7155 u108 108),Z3310,Z3310⟩⟩,⟨⟨Z715,(R Z4966 u90 90),Z715,Z715⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨(R Z2485 u80 80),Z6504,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3591,Z7386,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R Z7500 u64 64),(R u1 Z103 1)⟩,⟨Z1024,Z5172,Z1024,Z1024⟩,⟨Z1937,(R (R Z5846 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2731,(R (R Z6780 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4336,Z7738,(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5313,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2150,Z6132,Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z6998,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R Z4635 u103 103),Z555,Z555⟩,⟨(R u60 Z1429 60),Z5449,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2321 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R (R Z7197 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),Z5025,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1639,(R Z5618 u90 90),Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4120 u63 63) u127 127),Z7579,Z175⟩,⟨(R u93 Z1082 93),Z5203,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z5978,Z1966,Z1966⟩,⟨(R Z2781 u126 126),Z6830,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z429,(R Z4426 u90 90),(R Z7798 u108 108),Z429⟩,⟨Z1327,(R Z5341 u90 90),Z1327,Z1327⟩,⟨(R Z2188 u108 108),Z6182,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7061 u108 108),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z575,(R (R Z4708 u63 63) u127 127),Z575,Z575⟩,⟨(R u29 Z1473 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2338 45),Z6362,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3439,(R (R Z7294 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z930 u90 90),(R Z5065 u103 103),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6602 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3715,(R (R Z7445 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R Z7450 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z936,Z5073,Z936,Z936⟩,⟨(R Z1736 u36 36),(R Z5681 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),Z6616,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4147,Z7586,(R u100 Z183 100)⟩,⟨(R u24 Z1107 24),Z5213,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨(R Z2786 u126 126),(R Z6856 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4447 u90 90),Z7803,(R u65 Z447 65)⟩,⟨Z1360,Z5354,Z1360,Z1360⟩,⟨Z2204,Z6204,Z2204,Z2204⟩,⟨(R Z3025 u63 63),(R (R Z7072 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),Z4906,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6378,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R (R Z7466 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z986,Z5110,Z986,Z986⟩,⟨(R Z1817 u103 103),(R (R (R Z5731 u63 63) u103 103) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6672 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z267,Z4220,Z7689,Z267⟩,⟨(R Z1147 u88 88),(R Z5240 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u8 Z2034 8),(R Z6028 u64 64),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2843,(R (R Z6917 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z506 u90 90),(R Z4524 u103 103),Z7840,(R Z506 u90 90)⟩,⟨Z1394,(R (R Z5389 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u60 Z3068 60),Z7122,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4941,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5554,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2456 u64 64),Z6426,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3506,Z7362,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1003,Z5144,Z1003,Z1003⟩,⟨(R (R u100 Z1870 100) u108 108),Z5802,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u100 Z2664 100),(R (R Z6749 u16 16) u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u8 Z307 8),Z4292,(R Z7715 u108 108),(R u8 Z307 8)⟩,⟨(R Z1199 u88 88),(R Z5285 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2090 45),Z6102,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2877,Z6956,Z2877,Z2877⟩⟩,⟨⟨Z541,Z4602,Z541,Z541⟩,⟨(R u60 Z1417 60),Z5426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R Z4980 u90 90),Z722,Z722⟩,⟨(R u29 Z1565 29),(R Z5587 u90 90),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6524,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3615,(R (R Z7403 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,Z7522,(R u65 Z118 65)⟩,⟨Z1035,(R (R Z5182 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1945,(R (R Z5865 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2750,(R (R Z6788 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z357 8),Z4356,Z7774,(R u8 Z357 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5322,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2159,(R Z6144 u108 108),Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z7012,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4651,Z560,Z560⟩,⟨Z1444,Z5459,Z1444,Z1444⟩,⟨(R u109 Z2326 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3366,Z7240,Z3366,Z3366⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5035 u63 63) u103 103) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5626 u90 90) u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6570,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z24 65)⟩,⟨Z960,Z5079,Z960,Z960⟩,⟨(R u100 Z1752 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2557 113),(R Z6628 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z218,(R Z4159 u103 103),Z7608,Z218⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨(R Z2809 u63 63),(R (R Z6868 u64 64) u108 108),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z471,(R Z4455 u90 90),(R Z7807 u64 64),Z471⟩,⟨Z1370,(R (R Z5362 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7076 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4920 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1490 93),(R Z5509 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6392,Z2382,Z2382⟩,⟨Z3463,(R (R Z7304 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z43 1)⟩,⟨Z991,(R Z5118 u90 90),Z991,Z991⟩,⟨(R u100 Z1850 100),Z5738,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,(R (R Z4250 u63 63) u127 127),Z7700,Z290⟩,⟨(R u24 Z1154 24),Z5247,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2044,Z6060,Z2044,Z2044⟩,⟨(R u24 Z2850 24),(R (R Z6935 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z510 u90 90),Z4537,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1402,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1402,Z1402⟩,⟨(R u60 Z2248 60),Z6270,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7138 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z671,Z4948,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5560 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6436,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3564,(R Z7370 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z1007 24),Z5160,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u100 Z2673 100),(R Z6763 u64 64),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z316,(R (R Z4310 u63 63) u127 127),Z7719,Z316⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2116 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2888 u88 88),Z6984,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z545,(R (R Z4618 u63 63) u127 127),Z545,Z545⟩,⟨(R u60 Z1422 60),(R Z5434 u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2314 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z7181 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4997,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5599 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R (R Z7407 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u103 103),Z7537,(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),Z5193,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,Z5958,Z1949,Z1949⟩,⟨Z2763,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4378,(R Z7779 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1292 93),Z5328,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7019 u108 108),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z564,(R (R Z4670 u63 63) u127 127),Z564,Z564⟩,⟨(R Z1460 u90 90),Z5474,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2331 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3410,Z7266,Z3410,Z3410⟩⟩,⟨⟨Z894,(R (R Z5046 u63 63) u127 127),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5637 u63 63) u90 90) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7458 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5087 u63 63) u127 127),Z969,Z969⟩,⟨Z1763,(R (R Z5701 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z6640 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4167,(R Z7616 u108 108),(R u65 Z232 65)⟩,⟨Z1139,Z5224,Z1139,Z1139⟩,⟨Z1989,Z6008,Z1989,Z1989⟩,⟨(R (R Z2834 u103 103) u127 127),Z6890,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z483,Z4498,(R Z7818 u108 108),Z483⟩,⟨Z1381,Z5367,Z1381,Z1381⟩,⟨Z2232,(R (R Z6236 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u60 Z3054 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4924 u90 90),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5526,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),Z6410,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3488,(R Z7313 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R (R Z7474 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u24 Z995 24),(R Z5122 u90 90),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u100 Z1857 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2616 113),(R Z6706 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4256,(R Z7705 u108 108),(R Z294 u72 72)⟩,⟨Z1186,(R (R Z5257 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u100 Z2067 100),(R Z6074 u108 108),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u24 Z2859 24),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z518,(R (R Z4551 u63 63) u127 127),Z518,Z518⟩,⟨Z1409,Z5403,Z1409,Z1409⟩,⟨Z2255,Z6280,Z2255,Z2255⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7151 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4959,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5568,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u108 108),Z6496,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3574,(R Z7377 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,Z7495,(R u1 Z100 1)⟩,⟨Z1018,(R Z5166 u103 103),Z1018,Z1018⟩,⟨Z1930,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z6772 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4326,Z7724,(R Z347 u72 72)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5302 u63 63) u127 127),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2133,Z6120,Z2133,Z2133⟩,⟨(R Z2892 u88 88),Z6989,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z550,(R Z4624 u103 103),Z550,Z550⟩,⟨(R u60 Z1426 60),(R Z5438 u90 90),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R (R Z7194 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z771 u80 80),Z5008,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R Z5603 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6544 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R (R Z7412 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4106,Z7552,Z141⟩,⟨(R u93 Z1070 93),Z5197,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R (R Z5972 u16 16) u80 80),Z1957,Z1957⟩,⟨Z2773,(R Z6811 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4406,Z7794,(R (R u8 Z375 8) u16 16)⟩,⟨Z1321,Z5335,Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7053 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z569,(R (R Z4692 u63 63) u127 127),Z569,Z569⟩,⟨(R Z1464 u124 124),(R Z5481 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6350,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3433,(R (R Z7277 u64 64) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z921,Z5058,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5646 u63 63) u90 90) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3707,(R (R Z7442 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7462 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z981,(R (R Z5101 u63 63) u127 127),Z981,Z981⟩,⟨(R Z1789 u36 36),(R Z5725 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2588 49),Z6656,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,(R (R Z4188 u63 63) u127 127),(R Z7622 u64 64),Z247⟩,⟨(R Z1143 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2001,Z6020,Z2001,Z2001⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6900 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z496,Z4519,(R Z7830 u108 108),Z496⟩,⟨Z1390,(R Z5382 u103 103),Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z6244,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3061 60),Z7103,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z618,Z4937,Z618,Z618⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z6418,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z7345,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z999,Z5139,Z999,Z999⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R (R Z5795 u63 63) u103 103) u127 127),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u60 Z2646 60),Z6729,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z298,Z4272,Z7709,Z298⟩,⟨(R Z1195 u88 88),(R (R Z5267 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6088,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2869,(R (R Z6944 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z531,Z4595,Z531,Z531⟩,⟨Z1413,(R (R Z5414 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7156 u108 108),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4971 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6508 u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3594,Z7395,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4054,Z7513,(R u1 Z104 1)⟩,⟨Z1025,Z5174,Z1025,Z1025⟩,⟨Z1940,(R (R Z5849 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2734,(R (R Z6782 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4340 u103 103),(R Z7741 u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨(R u24 Z1216 24),(R Z5314 u90 90),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7001,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R Z4636 u103 103),Z556,Z556⟩,⟨Z1430,(R (R Z5453 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R (R Z7199 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z776,(R (R Z5028 u63 63) u127 127),Z776,Z776⟩,⟨Z1645,(R Z5619 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2515 113),Z6556,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R (R Z7417 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4124,Z7580,(R u100 Z176 100)⟩,⟨(R u93 Z1083 93),Z5204,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5980,Z1967,Z1967⟩,⟨(R Z2782 u126 126),Z6831,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4434 u90 90),(R Z7799 u108 108),(R u65 Z434 65)⟩,⟨Z1328,(R Z5345 u90 90),Z1328,Z1328⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7066,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z579,(R (R Z4719 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1477 29),Z5490,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6366,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3451,(R (R Z7296 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z931 u90 90),Z5066,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1729,(R (R Z5662 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z6604 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3716,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34486 ok34486)
