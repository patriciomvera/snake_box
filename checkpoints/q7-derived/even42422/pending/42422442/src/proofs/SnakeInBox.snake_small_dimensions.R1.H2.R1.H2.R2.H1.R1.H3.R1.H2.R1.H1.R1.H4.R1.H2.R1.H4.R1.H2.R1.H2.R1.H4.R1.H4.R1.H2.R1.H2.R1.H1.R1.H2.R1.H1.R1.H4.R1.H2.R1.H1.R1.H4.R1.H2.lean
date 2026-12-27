import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s34064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 9076680867865308987406) (lf 57349)) (node (lf 57727112241189) (lf 1135024766928781398) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 8265096202707324796972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 1130512368053829652) (lf 16577781959) (lf 16577781959))) (node (node (lf 1122313) (lf 3408249) (lf 8560118003799113007142) (lf 1122313)) (node (lf 16174817455) (lf 9298023790048298139676) (lf 16174817455) (lf 16174817455)) (node (lf 8117504253868195217548) (lf 109963242962996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 140754334187576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 13087522846) (lf 8560226107782356140102) (lf 1220629)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 8265096213702441074752) (lf 1843415) (lf 1843415)) (node (lf 7986896983) (lf 8707493781512778776584) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127663780156267462668) (lf 963877534721294388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 918844280247222312) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 747672307484549128) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 1153056753664835592) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3391821) (lf 8560226080294565445652) (lf 1597579)) (node (lf 11611234443) (lf 774704900767809564) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 1130534358420930582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 1153051258119880742) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 8265096193911231774748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 7896161325630509187124) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194321) (lf 1130517868967493702) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295670933) (lf 107213926793256) (lf 9003056057440805912656) (lf 14295670933)) (node (lf 3825655861) (lf 7896125284738862252062) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 8855392028460266979400) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 206716105818168) (lf 7674584199774221926408) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 253981) (lf 954868679756505152) (lf 253981) (lf 253981)) (node (lf 4228309039) (lf 16912449576) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130534357481406472) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 1153011673955860492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 9076861016248450646038) (lf 10000343173)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 7822338317239982850094) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 1130534359360454692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 8707908139066776682552) (lf 918828892453707908)) (node (lf 103916265447589) (lf 1008893184392364062) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 9298023804341949300790) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1130538760359821392) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224791) (lf 131952334995496) (lf 1153052362060709992) (lf 12282224791)) (node (lf 499755) (lf 9298167906335885885470) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 8265105227498765598796) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131196) (lf 8707691939896383438856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 8264952087519248678956) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 882790748511567884) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1153035863212032012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 7674737337554715590692) (lf 2617368583)) (node (lf 11142328842320922066958) (lf 7822230220953321111580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827885064449117683724) (lf 7084369478396991160372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368015970476) (lf 1071947981182058534) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435940873) (lf 1135014318951071772) (lf 1153030369411907652) (lf 5435940873)) (node (lf 65424767508503) (lf 7527055295275178770462) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 8265105215404137693238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664461525) (lf 1130538762238869612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 810743601377476654) (lf 1515671) (lf 1515671)) (node (lf 1466539) (lf 954862082686615592) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 9298167936022699835476) (lf 16980353237) (lf 16980353237)) (node (lf 141304157438144) (lf 8560226073697495678984) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 1130504671069667342) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 7674584203072756809742) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9076734911060837531662) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 6346391615862070296604) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 8855401020266358947884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841))) (node (node (lf 4899282953) (lf 3539321) (lf 9076626837863919976486) (lf 4899282953)) (node (lf 131954281660588) (lf 9298059818845317169180) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898083468) (lf 8855337974269622157364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662171752) (lf 1130517868833275972) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182836931262867980292) (lf 963859941058854942) (lf 1153035867104346182) (lf 10182836931262867980292)) (node (lf 135801968418967) (lf 8264961087021922041886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1745097) (lf 9298239982621621616704) (lf 1745097) (lf 1745097)) (node (lf 135805928259798) (lf 6789041405042750504968) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 990895282651873428) (lf 1135014320561684532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980123837) (lf 1008916274136809512) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 1130504670667014152) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 7674485122781442850828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3244369) (lf 9076861015148939018260) (lf 1089541)) (node (lf 8633859947400709554314) (lf 900805692213231644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 7379562416274619760686) (lf 14027399367) (lf 14027399367)) (node (lf 7449960491) (lf 1130494776941264932) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167751181) (lf 3539327) (lf 1153056755678101542) (lf 5167751181)) (node (lf 31339638464533) (lf 9298167905236374257692) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734856) (lf 8265105214304626065460) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303419347153) (lf 1130533262130511942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1237015) (lf 107214597963816) (lf 9076861048134287851600) (lf 1237015)) (node (lf 35737953542185) (lf 116558836432926) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 8855446071655795523656) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1153011673687425032) (lf 2056435) (lf 2056435))) (node (node (lf 794655) (lf 1008911876090257472) (lf 794655) (lf 794655)) (node (lf 516143) (lf 1135023662652096552) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1130538755527983112) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 9076545758776975998988) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 7674593222366639472676) (lf 11074117765)) (node (lf 15906218149) (lf 9297933718055750565916) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 117659421818926) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 140748495478820) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 10940022812) (lf 1153049060304551992) (lf 96217938911371)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 8265042165009354391606) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 810742501865848876) (lf 9076870070726705397868) (lf 14429905047)) (node (lf 516123) (lf 900814488306286632) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 117661971955796) (lf 6510321693) (lf 6510321693)) (node (lf 7986864191) (lf 7305793433487435923464) (lf 7986864191) (lf 7986864191))) (node (node (lf 29140078370853) (lf 954875276826345507) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7527091331768779194412) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130517865075179532) (lf 15906709733) (lf 15906709733)) (node (lf 3457321) (lf 8781713105571002810380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 9002947946860493013028) (lf 4765048839)) (node (lf 11745452175) (lf 9297969746852769595420) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 7822239241346715402292) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 140748629696550) (lf 7584211047) (lf 7584211047))) (node (node (lf 663565) (lf 783715955963707422) (lf 9002947964452679057476) (lf 663565)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 109964048269376) (lf 14430134423) (lf 14430134423)) (node (lf 1135041812513980596) (lf 140754334629998) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515657) (lf 13087653934) (lf 1515657) (lf 1515657)) (node (lf 2056363) (lf 918834384642424872) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 9298240000213807661152) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 1153035862943596552) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 16107044931) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 8855337969871575646252) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 1130517865209397262) (lf 7449927751) (lf 7449927751)) (node (lf 3522869) (lf 9076536752677232869390) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1153051256509267982) (lf 1335429)) (node (lf 10920724715757726105608) (lf 7084261378811794538524) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161833) (lf 140754333892628) (lf 7584161833) (lf 7584161833))) (node (node (lf 109960357789828) (lf 3391869) (lf 8560226090190170095654) (lf 109960357789828)) (node (lf 3691421747) (lf 8265060165114212745244) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 8265060178308352278580) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 1130533261996294212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 1008913529518686238) (lf 1153049061244076102) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 7822284265248361283614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 9298077857433082495048) (lf 761939) (lf 761939)) (node (lf 135805122822326) (lf 1152999579059339272) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 2080563215) (lf 1008913531129298998) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 954875276826345512) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 1130512367248523272) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277077) (lf 6789068428839538032652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 6789140491931134230550) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 963856087935942684) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399365) (lf 8265006131814288850990) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 1130512369127571492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 89620666974236) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 810734797835272222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080987069898653896) (lf 9298239976024551850036) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17248952553) (lf 140750777180230) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256632915856606773254) (lf 112155286634531) (lf 1153052360450097232) (lf 10256632915856606773254)) (node (lf 11511056563710617616424) (lf 138549069316126) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056415) (lf 117661435084876) (lf 2056415) (lf 2056415)) (node (lf 1711436585663037500) (lf 8560036922513145774088) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 6510092317) (lf 1135014321366990912) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 1135030259721961512) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1130481581190922252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 1153022669072302092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 1153012775078117412) (lf 13221798021)) (node (lf 103915460010125) (lf 95667980976156) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 7896161322331974303790) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 1130511269750145062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95667109314694) (lf 963856087936163868) (lf 1153052358839484472) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 7822194193255813709854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416787) (lf 8265060179407863906358) (lf 16443416787) (lf 16443416787)) (node (lf 68727329415253) (lf 1108013062084804712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782210711) (lf 918841537910636588) (lf 1153055660998295662) (lf 118209782210711)) (node (lf 1548467) (lf 819750793317302312) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 131955757547606) (lf 8389369933) (lf 8389369933)) (node (lf 210014103650366) (lf 9076680864566774104072) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097859) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8264961094718503436332) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130533258238197772) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 1153056753933271052) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 12819226767) (lf 100066027552796) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 9297978767246163886132) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 1130517868027969592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 819741998096760862) (lf 9003056050843736145988) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 7379508364282998194206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430036119) (lf 8265060184905422045248) (lf 14430036119) (lf 14430036119)) (node (lf 1135041811574325428) (lf 140753864188020) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286299) (lf 864790095440904244) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 1008906378532012072) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 698136016694919176) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 9076842994153359736840) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 16913031292) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 7896125292435443646508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 1130533258372415502) (lf 6912794663) (lf 6912794663)) (node (lf 3473719) (lf 1153012773601722382) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1153056754067488782) (lf 1335431)) (node (lf 3154485291) (lf 7895918118056491204636) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 1130512368188047382) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3506557) (lf 9003056034351061729318) (lf 11476770955)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 117659824472116) (lf 6510223433) (lf 6510223433)) (node (lf 132507192074449) (lf 1130538759554515012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147990677) (lf 1134996726899245086) (lf 1153055658313941062) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 131954818023496) (lf 778315) (lf 778315)) (node (lf 7986815033) (lf 8707538817509052563464) (lf 7986815033) (lf 7986815033))) (node (node (lf 999886538786652302) (lf 12886237248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 1135019264605519912) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1130531058946473992) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 6789140486433576091660) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 8560117995003019984918) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 6420241642551826022428) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13490495625) (lf 7896107279136445759534) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478765) (lf 1130531060825522212) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 8781587028970692018232) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 918821190502776862) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 1062963871671484496) (lf 1990771) (lf 1990771))) (node (node (lf 10671546515) (lf 116553870016547) (lf 9076861061328427384936) (lf 10671546515)) (node (lf 12953526453) (lf 9298113863140357341214) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 7896161338824648720460) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 7231952413996934955016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 747682759690207244) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 8707800028486463782924) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 9002839860469435924516) (lf 1543577607)) (node (lf 61026049810471) (lf 9297942725255005323292) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 1044926383417786406) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739465) (lf 1080953531236483100) (lf 7674737355146901635140) (lf 1006739465)) (node (lf 9002857885867424645268) (lf 9297933719155262193694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 131953610063926) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1130534364192292972) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416376981) (lf 1080958479508570156) (lf 12416376981) (lf 12416376981)) (node (lf 1564851) (lf 819754091852234792) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 138554572243056) (lf 15101305037) (lf 15101305037)) (node (lf 141304224555201) (lf 8707754990291166740488) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1026919682631049378) (lf 14228676692) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140754333827084) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 6125057700878335901710) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 9076897052742051069988) (lf 11208417415)) (node (lf 131403384938639) (lf 7527136358968959959068) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 7822284277342989189172) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436268718) (lf 1071957876786708536) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013707411) (lf 918821190502998046) (lf 1153051260133146692) (lf 12013707411)) (node (lf 135802102669491) (lf 7896017198347805163550) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 117660629778496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896951) (lf 5239505895649074839560) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 12885426216) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 698140414741495816) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 1153051256106614792) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981061849222) (lf 1135023665269669972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 123156845821996) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 140754333843470) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 7305793436785970806798) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 7674737325460087685134) (lf 155653)) (node (lf 31338833174537) (lf 1080987063388209219) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575462789314) (lf 8855392013067104190508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781927) (lf 936833944576983060) (lf 16577781927) (lf 16577781927))) (node (node (lf 2751537159) (lf 3424633) (lf 8707691956389057855526) (lf 2751537159)) (node (lf 16174817453) (lf 109961632350236) (lf 16174817453) (lf 16174817453)) (node (lf 8707800064226900869260) (lf 7822320306140008218676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 891820488761327684) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 8707800060372300988486) (lf 29139004465171)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761481) (lf 8855392024062220468288) (lf 1761481) (lf 1761481)) (node (lf 7986896951) (lf 9076428662987640897544) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386137229) (lf 1008905279020490804) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 13422362664) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 747682759421771784) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 6051171644292049518604) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3440973) (lf 9076734914359372414996) (lf 1335443)) (node (lf 15772000427) (lf 783712100156768284) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8264961095818015064110) (lf 114912455614661) (lf 114912455614661)) (node (lf 131957033582792) (lf 140754333909014) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1155085) (lf 3441023) (lf 9076870032243798425638) (lf 1155085)) (node (lf 1482805) (lf 9298113862040845713436) (lf 1482805) (lf 1482805)) (node (lf 132505178579145) (lf 8265096207105371308084) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1044943975603830854) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 95668450738216) (lf 9076843033735778336848) (lf 99516339626117)) (node (lf 35737953558569) (lf 8265060166213724373022) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827037) (lf 9298113886230101524552) (lf 1827037) (lf 1827037)) (node (lf 206716105719864) (lf 8560027915313891016712) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 4362330141) (lf 954870336271843392) (lf 4362330141) (lf 4362330141)) (node (lf 4228309023) (lf 963886874261880872) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1098963530357309448) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 6789149493632830849036) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 9076897045045469675542) (lf 11074084997)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 8265060175009817395246) (lf 15638012041) (lf 15638012041)) (node (lf 110016824881924623630630988) (lf 1098968476816801819) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 900827138327379996) (lf 8781695115361749106744) (lf 1171471)) (node (lf 134702859493557) (lf 1080950779504033822) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 109963377180726) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 140751448268880) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429708439) (lf 131954482479144) (lf 9076897090125446414440) (lf 14429708439)) (node (lf 499739) (lf 9298239963929923944478) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 8855401037858544992332) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 9002839845076273135624) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1400995) (lf 13690830883) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 8855247897879028072492) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 8707908114877520871436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 8560226089090658467876) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 7896017197248293535772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 7379517383576880857140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1130534359494672422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 663567) (lf 89620801191966) (lf 8560226106682844512324) (lf 663567)) (node (lf 65424633258023) (lf 95668115193886) (lf 65424633258023) (lf 65424633258023)) (node (lf 12617996332616565440534) (lf 8855401025763917086774) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 140754334613612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416360585) (lf 819750800632234030) (lf 12416360585) (lf 12416360585)) (node (lf 1466523) (lf 1008905279020367912) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 9298239993616737894484) (lf 14832803997) (lf 14832803997)) (node (lf 1157563658807279808) (lf 8707800026287440527368) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1130511268139532302) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 8560027918612425900046) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153035863346249742) (lf 1106053)) (node (lf 57728185999397) (lf 6420178592157042720796) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274537) (lf 1130537656821645332) (lf 7047274537) (lf 7047274537))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 1153022670817132582) (lf 9740205152082650513412)) (node (lf 16107700398) (lf 112160655638556) (lf 16107700398) (lf 16107700398)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 1044942876092203076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 8707908146763358076998) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 9297978755151535980574) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 112163608428616) (lf 1843401) (lf 1843401)) (node (lf 135805928259766) (lf 8559928836122088685576) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 990895282651873420) (lf 864791194952532022) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 1080973869248479272) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 882790748243132424) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 8559928838321111941132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3375445) (lf 1153052356423565332) (lf 872488965)) (node (lf 1417261) (lf 918820090991149084) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 7527136368864564609070) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 7305793459875714990136) (lf 42334217805837)) (node (lf 64325255864357) (lf 9298239962830412316700) (lf 64325255864357) (lf 64325255864357)) (node (lf 131955422757064) (lf 8855401024664405458996) (lf 131955422757064) (lf 131955422757064)) (node (lf 17248952557) (lf 1130534361642156102) (lf 17248952557) (lf 17248952557))) (node (node (lf 47830836371475) (lf 105564055535656) (lf 1153051260938453072) (lf 47830836371475)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 9298167929425630068808) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 6789149491433807593480) (lf 2056427) (lf 2056427))) (node (node (lf 6510092319) (lf 1008913531800387648) (lf 6510092319) (lf 6510092319)) (node (lf 516127) (lf 1008923970718318632) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 140747891343368) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 7674674273965792755724) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 8560036937906308562980) (lf 13221601413)) (node (lf 12684992653) (lf 6715398554930970476572) (lf 12684992653) (lf 12684992653)) (node (lf 1053954476615417994) (lf 123156980039726) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 140754334023716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 10469531676) (lf 9076861034940148318264) (lf 96217938911367)) (node (lf 134702859460773) (lf 7084324430306089467934) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308434414017740820) (lf 9298059833138968330294) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566579) (lf 1130534363923857512) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615985488019) (lf 864785697394393132) (lf 9076897092324469669996) (lf 100615985488019)) (node (lf 417835) (lf 918828887084204072) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 131955623329876) (lf 6241820749) (lf 6241820749)) (node (lf 210014640652382) (lf 7674728314962298044424) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 55528357437477) (lf 954875276826345539) (lf 55528357437477) (lf 55528357437477)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1044920335097200652) (lf 16443580645) (lf 16443580645)) (node (lf 3375405) (lf 9076861010750892507148) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9076734923155465437220) (lf 9597689991)) (node (lf 12819226791) (lf 7084369465202851627036) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 7896026217641687826484) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584210991) (lf 140754334040102) (lf 7584210991) (lf 7584210991))) (node (node (lf 663561) (lf 810737553727979550) (lf 9076734940747651481668) (lf 663561)) (node (lf 93694038668630720082395158) (lf 9297942726354516951070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038151) (lf 8265042170506912530496) (lf 14967038151) (lf 14967038151)) (node (lf 1135041812513849524) (lf 1108019659154571380) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165137297544) (lf 954858784151855150) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056347) (lf 12214255656) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 137997836312584) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8707908112678497615880) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 16107724912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 9298059827641410191404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1044920335231418382) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 1153011674090078222) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9003083042754686468110) (lf 1597573)) (node (lf 10920940896786378440740) (lf 7526983236581629083676) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 98967723868206) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 1130494776001740822) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3416479) (lf 8781587019075087368230) (lf 1138699)) (node (lf 7717953587) (lf 8855355975473992138780) (lf 7717953587) (lf 7717953587)) (node (lf 6510223437) (lf 8855355988668131672116) (lf 6510223437) (lf 6510223437)) (node (lf 141303419363565) (lf 1130534361507938372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295408787) (lf 1080953531370700830) (lf 9076861042636729712710) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 7896071241543333707806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 116561655005256) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 9002677715489687502856) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 963882476215304232) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 936833943771676680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7674512144379207122956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 7674584207470803320854) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 1008892084880736284) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035269) (lf 8855301942174068244526) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 936838892849070116) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 107212853018652) (lf 9076689898154307928120) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 819741997224230942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 140754334302278) (lf 16175145169) (lf 16175145169))) (node (node (lf 10256777031044682629126) (lf 112163272884264) (lf 9076897076931306881104) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 7896161313535881281566) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 123158993305676) (lf 1826971) (lf 1826971)) (node (lf 1711436585662906428) (lf 8707610875103090622472) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 794689) (lf 918844280247222307) (lf 794689) (lf 794689)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7674728317161321299980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7674674287159932289060) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 7822203199355556839452) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 8265096203806836424750) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1130512369261789222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95668115988618) (lf 963877533110681628) (lf 9076897063737167347768) (lf 95668115988618)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 116560447045686) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 1130538761970434152) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145159) (lf 11544059948) (lf 1153056760509939822) (lf 118209782145159)) (node (lf 1548459) (lf 900815587817930792) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 138552827412566) (lf 6241755165) (lf 6241755165)) (node (lf 1720439936224313406) (lf 1153029265873731592) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 7379562415175108132908) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1071941932861472780) (lf 15906676933) (lf 15906676933)) (node (lf 3506477) (lf 6051198666989325418510) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 1153049058962374692) (lf 10134610055)) (node (lf 16040452239) (lf 7896026204447548293148) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 7379562419573154644020) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 1044936279022436408) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3422740499) (lf 864780749256523806) (lf 9076843027138708570180) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 7527082316872943042590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 8855355995265201438784) (lf 16577650839) (lf 16577650839)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 864790088998453300) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 1080963973643681832) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 1130481580922486792) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 1153049057083326472) (lf 3318163) (lf 3318163))) (node (node (lf 819750800901554310) (lf 963886879429279828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 8265060173910305767468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1071941932995690510) (lf 16040927463) (lf 16040927463)) (node (lf 3522871) (lf 8560117990604973473806) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 7674584206371291693076) (lf 1597575)) (node (lf 3154468875) (lf 8264852999531353325596) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 7379517380278345973806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1130517865746268182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3539325) (lf 9076843010646034153510) (lf 13624254603)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 7583965257) (lf 123157382692916) (lf 7583965257) (lf 7583965257)) (node (lf 16175194345) (lf 140750642962500) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474325) (lf 1134993975838007326) (lf 1153056757825585222) (lf 14295474325)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 138551887888456) (lf 778267) (lf 778267)) (node (lf 7852597305) (lf 9002686722688942260232) (lf 7852597305) (lf 7852597305))) (node (node (lf 999903581552459926) (lf 12885450816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 14227767336) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 1062934733338279944) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7674584201973245181964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 8560226081394077073430) (lf 4630683653)) (node (lf 11611234469) (lf 6641602571436743295004) (lf 11611234469) (lf 11611234469)) (node (lf 128106595131529) (lf 8265042160611307880494) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1062939682415673380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 878297595318222876) (lf 9002947957855609290808) (lf 918828891447050372)) (node (lf 101716973740197) (lf 10603528222) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 7896071254737473241142) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 1130533262801600592) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 116559171977256) (lf 1153051262549065832) (lf 12282159251)) (node (lf 105565532897460) (lf 8265105202209998159902) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 8265096220299510841420) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 7305739390291907379208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130494775330652172) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 8781587004781436207116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9076626836764408348708) (lf 2617319431)) (node (lf 61026049777679) (lf 7084360458003596869660) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 1130531060959739942) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 122893) (lf 1080949679992627228) (lf 8560181070686570725444) (lf 122893)) (node (lf 1499191) (lf 6641611579735509680158) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 138550679928886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1099008061853302892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237141) (lf 1080971124496269356) (lf 1237141) (lf 1237141)) (node (lf 1564843) (lf 864790088797028392) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 8265105231896812109908) (lf 16980386013) (lf 16980386013)) (node (lf 141303419248833) (lf 9002902895471056437256) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1026915284114751620) (lf 14362001443) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8265006130714777223212) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 6789140487533087719438) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 1153055656032239652) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 8265006135112823734324) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957436235950) (lf 1130534360702631992) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 12013723795) (lf 918841536971112478) (lf 9076897070334237114436) (lf 12013723795)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101255893) (lf 123158187999296) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 5460866824533992112136) (lf 974935) (lf 974935))) (node (node (lf 1946329101) (lf 13087703092) (lf 1946329101) (lf 1946329101)) (node (lf 8389107765) (lf 954868679756480552) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 1130485978969063432) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 9076870015751124008968) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 131952938975276) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1130494775867523092) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 7674728318260832927758) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548871) (lf 3473729) (lf 8560181040999756775438) (lf 548871)) (node (lf 57728185999399) (lf 1135030259721961539) (lf 57728185999399) (lf 57728185999399)) (node (lf 963880284776317062) (lf 9298113870836938735660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15503777959) (lf 1130517865612050452) (lf 15503777959) (lf 15503777959))) (node (node (lf 2751537157) (lf 3449251) (lf 8781478932684030279718) (lf 2751537157)) (node (lf 12886327468) (lf 7896107269240841109532) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132620) (lf 7896107282434980642868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 1130512371275055172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 954849988058832926) (lf 8781587036667273412678) (lf 29139004465157)) (node (lf 100617327796375) (lf 100066161770526) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239497) (lf 9298113881832055013440) (lf 15101239497) (lf 15101239497)) (node (lf 7986667575) (lf 1152998479547695112) (lf 7986667575) (lf 7986667575))) (node (node (lf 846763051944411276) (lf 1080962877555081268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 954873077803057192) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1130494775062216712) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 6124958620587021942796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3457357) (lf 9003056024455457079316) (lf 1597587)) (node (lf 11745452171) (lf 810733698323644444) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 8855256906177794457646) (lf 13490512069) (lf 13490512069)) (node (lf 131957033566408) (lf 747687700647411739) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 3020136461) (lf 3473791) (lf 9076897053841562697766) (lf 3020136461)) (node (lf 31339638579237) (lf 8855401011470265925660) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 8855392017465150701620) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1130531063107223622) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136348821) (lf 98966985670696) (lf 1153049061915164752) (lf 117110136348821)) (node (lf 4362543159) (lf 8855355976573503766558) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 8265105225299742343240) (lf 1810643) (lf 1810643)) (node (lf 206715971502136) (lf 8707601867903835865096) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 6509813789) (lf 963875884313002048) (lf 6509813789) (lf 6509813789)) (node (lf 516151) (lf 1008922871206674472) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1130537656016338952) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7674593209172499939340) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 1153056754604359702) (lf 13221568645)) (node (lf 12684992677) (lf 8264916049926136627228) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 9298077843139431333934) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 1130537657895387172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080497675) (lf 918820090991370268) (lf 9003056044246666379320) (lf 2080497675)) (node (lf 101716973625493) (lf 1134993975837786142) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 7822320307239519846454) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880275) (lf 140754334384208) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 138551552344104) (lf 1153055660595642472) (lf 12282159239)) (node (lf 516147) (lf 810742494416699432) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 8855446073854818779212) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513899808129212) (lf 9076626821371245559816) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 9297969755648862617644) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 1130512367516958732) (lf 7852564517) (lf 7852564517)) (node (lf 3375401) (lf 9003056020057410568204) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 8707800041680603316260) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 8264952078723155656732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 7527091336166825705524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007367613317292) (lf 1130537658029604902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 106505) (lf 774708756708950046) (lf 8707800059272789360708) (lf 106505)) (node (lf 65424633258007) (lf 7822203200455068467230) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248672278) (lf 8855446061760190873654) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664330421) (lf 1130537662861443182) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 864786796906020910) (lf 1220745) (lf 1220745)) (node (lf 2056371) (lf 1135006070465789992) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 8855446079352376918102) (lf 16980353229) (lf 16980353229)) (node (lf 141303352131776) (lf 8781587002582412951560) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 88859811120685952419553314) (lf 15033983072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 7822320301741961707564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1130512367651176462) (lf 7047274535) (lf 7047274535)) (node (lf 3473717) (lf 8781388847497343172622) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 9003056021156922195982) (lf 1138821)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1130538756333289492) (lf 7584161893) (lf 7584161893))) (node (node (lf 13490004103) (lf 3219847) (lf 7674728331454972461094) (lf 13490004103)) (node (lf 16107700396) (lf 7822338307344378200092) (lf 16107700396) (lf 16107700396)) (node (lf 53331750395977) (lf 112162266251316) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 1130531062973005892) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10182981059645083369476) (lf 963877533244899358) (lf 9003056051943247773766) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159665344712) (lf 7822338331533634011208) (lf 123159665344712) (lf 123159665344712)) (node (lf 135805928128694) (lf 8707502788712033533960) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8117414155484147122316) (lf 954863182198366262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 1135017065582231592) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 1130511267736879112) (lf 17248821469) (lf 17248821469)) (node (lf 3178773) (lf 8707502790911056789516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1153055654958497812) (lf 1409359877)) (node (lf 59926403964965) (lf 10469310492) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012103) (lf 105564793733166) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 1130504672546062372) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 711654507528044572) (lf 8560172056890246201400) (lf 95118293049483)) (node (lf 64325255864341) (lf 774706000279437342) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430988) (lf 8855446060660679245876) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175177937) (lf 1130537660177088582) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447049751) (lf 109962102112296) (lf 9003083079038570184784) (lf 47832447049751)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 9298239987019668127816) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 7305658325498614562824) (lf 2072701) (lf 2072701))) (node (node (lf 532509) (lf 1080969474624847936) (lf 532509) (lf 532509)) (node (lf 12953575607) (lf 1080981565829988392) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 140754333794312) (lf 1990851) (lf 1990851)) (node (lf 3178785) (lf 8707691942095406694412) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8707610890496253411364) (lf 11074183301)) (node (lf 15906349229) (lf 7084333436405832597532) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 131953073193006) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 828753601303609382) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206178758790) (lf 13087506460) (lf 1153051259327840312) (lf 783713206178758790)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 112162400469046) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852679253) (lf 1099005862830047336) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532435) (lf 864785690951942188) (lf 1153055660864077932) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 954857684640038952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369941) (lf 138552693194836) (lf 8389369941) (lf 8389369941)) (node (lf 210014640652350) (lf 8560172030501967134728) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 55528894341157) (lf 954875284275494988) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 7822239236948668891180) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130531059214909452) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 1153051256375050252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1153035864822644772) (lf 10134560903)) (node (lf 11745419407) (lf 7379517370382741323804) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 8264961099116549947444) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960495) (lf 1130511270958104632) (lf 7449960495) (lf 7449960495))) (node (node (lf 1225023080049508360) (lf 810734798842003486) (lf 1153035866970128452) (lf 1225023080049508360)) (node (lf 93696104730989123407855654) (lf 6715425577628246376478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577716439) (lf 112163071557696) (lf 16577716439) (lf 16577716439)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 1008901984982138926) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 954863182198259752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 698134917183275016) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 8781695088973470040072) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 1130531059349127182) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 6789149494732342476814) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1153052356020912142) (lf 1138823)) (node (lf 10920940896786378424328) (lf 86871887822876) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 7896017207143898185774) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 1130504671606538262) (lf 7047028777) (lf 7047028777))) (node (node (lf 1006739467) (lf 3441021) (lf 1153035864956862502) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 9298077833243826683932) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965261) (lf 9298077846437966217268) (lf 7583965261) (lf 7583965261)) (node (lf 16175194349) (lf 1130537660042870852) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626131) (lf 1080950779504255006) (lf 1153051260267364422) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 117661166649416) (lf 761883) (lf 761883)) (node (lf 7986913385) (lf 6124994647185017716744) (lf 7986913385) (lf 7986913385))) (node (node (lf 105014031999119) (lf 918839888039215168) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 1008918473160097832) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1130517864806744072) (lf 1892581) (lf 1892581)) (node (lf 3162391) (lf 8559955859918876213260) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 9076536757075279380502) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1080949679992406044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455598217) (lf 9298023799943902789678) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930667) (lf 1130517866685792292) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552966797) (lf 774704902311346204) (lf 8560226100085774745656) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 864777994169024542) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 7527136373262611120182) (lf 5839167571) (lf 5839167571)) (node (lf 17248952529) (lf 1044949473161969744) (lf 17248952529) (lf 17248952529))) (node (node (lf 10256777044238822162438) (lf 1335336) (lf 1153055658985029712) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 8265096195010743402526) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 131955086458956) (lf 1728715) (lf 1728715)) (node (lf 1711436585126035516) (lf 9002758780282980319240) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1297089473536049180) (lf 918844288233209928) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 698140415009931276) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 8707754992490189996044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8560118002699601379364) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8264925057125391384604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 8855392014166615818286) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 936839992360697894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 1008895937198424092) (lf 1153055657374416952) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 8264916051025648255006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 117659958689846) (lf 14295802005) (lf 14295802005)) (node (lf 8389566517) (lf 140754334580840) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551422750854) (lf 13087637548) (lf 1153056760912593012) (lf 7896026205551422750854)) (node (lf 1548443) (lf 11677319208) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 131956428636256) (lf 8389369885) (lf 8389369885)) (node (lf 141304224686305) (lf 7674737322161552801800) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229436549) (lf 1135019264605519939) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 7527136367765052981292) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130534357749841932) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 6051207674188580175886) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 9076861023945032040484) (lf 11208351879)) (node (lf 96218744414351) (lf 8264961085922410414108) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 7527136372163099492404) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 1130531062167699512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570224147) (lf 864777994370547742) (lf 1153049061109858372) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 98966650126366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 9298077853035035983936) (lf 135804116164759) (lf 135804116164759)) (node (lf 974963) (lf 140753998102555) (lf 974963) (lf 974963))) (node (node (lf 1269907) (lf 900827139937992756) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 1135007169977434152) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 698139315229851656) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 9003074032256896827400) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981531652258) (lf 963886874261880899) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670170696942895236) (lf 116559775957036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1130534357884059662) (lf 16577798375) (lf 16577798375)) (node (lf 3277113) (lf 9002839848374808018958) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 7674674278363839266836) (lf 1204363)) (node (lf 7181033515) (lf 8855148809891132719132) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 100067235512366) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957033582820) (lf 1044920335768289302) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476787339) (lf 3359103) (lf 1153049059096592422) (lf 11476787339)) (node (lf 12282388627) (lf 131951865233436) (lf 12282388627) (lf 12282388627)) (node (lf 7584096337) (lf 131953475846196) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363537) (lf 140754334285892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 1135014319085289502) (lf 8707908152260916215888) (lf 12147925125)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 7896161336625625464904) (lf 680011) (lf 680011)) (node (lf 206716105818216) (lf 6125057697579801018376) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 999903581552459918) (lf 13087801408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 14362001448) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130533257969762312) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 9002749775282748817420) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8781587010278994346006) (lf 4630814725)) (node (lf 11611234445) (lf 6715389547731715719196) (lf 11611234445) (lf 11611234445)) (node (lf 15638077641) (lf 8855337970971087274030) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930605) (lf 1130533259848810532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707914) (lf 878301993364799516) (lf 9076734934150581715000) (lf 918828892453707914)) (node (lf 134702322573477) (lf 954849988058611742) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134419) (lf 8265006136212335362102) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 1130534362313244752) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642899) (lf 116561319460904) (lf 9003083092232709718120) (lf 14429642899)) (node (lf 516157) (lf 8855401012569777553438) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 8855392030659290234956) (lf 1663131) (lf 1663131)) (node (lf 141304224719037) (lf 7674674271766769500168) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 417827) (lf 963880284506996808) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 7527082324569524437036) (lf 12953575609) (lf 12953575609)) (node (lf 7852630117) (lf 828747552983023628) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 9002947933666353479692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 1153022670682914852) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 7527082315773431414812) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947140) (lf 9298167915131978907694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 1062940781927301158) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435940877) (lf 1080971123422527516) (lf 8707755023276515573828) (lf 5435940877)) (node (lf 31339772698647) (lf 6715398556030482104350) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8265096208204882935862) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1130537662727225452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376969) (lf 1135001675037114412) (lf 12416376969) (lf 12416376969)) (node (lf 1564827) (lf 900818886352863272) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 8855401042256591503444) (lf 15101304989) (lf 15101304989)) (node (lf 141304157569248) (lf 9076689871766028861448) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1026919682161262724) (lf 14362001475) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 8855301941074556616748) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 7231862345302922264590) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1153056755543883812) (lf 13356032135)) (node (lf 12953444525) (lf 7822284264148849655836) (lf 12953444525) (lf 12953444525)) (node (lf 130305886822541) (lf 8855301945472603127860) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1130537659237564472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 10940039198) (lf 1153055658179723332) (lf 14161207443)) (node (lf 135802505339063) (lf 8855247890182446678046) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150857) (lf 131954281152576) (lf 14430150857) (lf 14430150857)) (node (lf 974903) (lf 6789032397843495747592) (lf 974903) (lf 974903))) (node (node (lf 6241361941) (lf 954862087988478004) (lf 6241361941) (lf 6241361941)) (node (lf 4094009373) (lf 1008911876090232872) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 738675560167014408) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 9076897037348888281096) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 1135023667417153620) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 138550008840236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911047) (lf 1130504671472320532) (lf 16040911047) (lf 16040911047)) (node (lf 3473723) (lf 8560172033800502018062) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286739) (lf 3522881) (lf 8560226076996030562318) (lf 286739)) (node (lf 57727112241161) (lf 711654505716105244) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 8265105209906579554348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266164902) (lf 1130531059751780372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 4899020805) (lf 3506553) (lf 9002839861568947552294) (lf 4899020805)) (node (lf 16107552940) (lf 8265042150715703230492) (lf 16107552940) (lf 16107552940)) (node (lf 8707854107422429315212) (lf 8265042163909842763828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 936856485035114564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 954870333990141982) (lf 9076734941847163109446) (lf 46732801187861)) (node (lf 135801968418983) (lf 7896026205547059920926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843413) (lf 9298167925027583557696) (lf 1843413) (lf 1843413)) (node (lf 135805189939383) (lf 6051171642093026263048) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990878240020267148) (lf 1135006073083625524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 963880277192015912) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 828747552714588168) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 6789041407241773760524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 9076843000750429503508) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 864776894657396764) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 9297978763947629002798) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167620109) (lf 3506559) (lf 1153055656166457382) (lf 5167620109)) (node (lf 31339638579221) (lf 8855446047466539712540) (lf 31339638579221) (lf 31339638579221)) (node (lf 132506252353737) (lf 9298113875234985246772) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177961) (lf 1062958374113345606) (lf 16175177961) (lf 16175177961))) (node (node (lf 7822230220957683957892) (lf 100066497314856) (lf 9003074071839315427408) (lf 7822230220957683957892)) (node (lf 3825655849) (lf 9298077834343338311710) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 9298122893429356281928) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 9002749773083725561864) (lf 2072827) (lf 2072827))) (node (node (lf 532511) (lf 1008911880586788928) (lf 532511) (lf 532511)) (node (lf 4228243487) (lf 1080980466318344232) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1107970729612066824) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 8707610877302113878028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 11611185293) (lf 8855211860285916020764) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 116559910174766) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1130538757407031332) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154370575) (lf 918841536836894748) (lf 9076843020541638803512) (lf 3154370575)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 7896107283534492270646) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880243) (lf 1062977065811017832) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 783720904101576748) (lf 1153056760107286632) (lf 14429642887)) (node (lf 516139) (lf 864785690750451752) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 9298167931624653324364) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 1153022668803866632) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 13691805772) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 936833944040112140) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 1153049057351761932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 8781587017975575740452) (lf 4764917767)) (node (lf 11745452199) (lf 8855247889082935050268) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 100067638165556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 1130538757541249062) (lf 1957999) (lf 1957999))) (node (node (lf 5435924489) (lf 878296495940796446) (lf 8781587035567761784900) (lf 5435924489)) (node (lf 65425170161703) (lf 7895990176750040891422) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134471) (lf 9298167919530025418806) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980628) (lf 1130538762373087342) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515669) (lf 11678277678) (lf 1515669) (lf 1515669)) (node (lf 1400987) (lf 900819985864507432) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 9298167937122211463254) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 9076734907762302648328) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 16107462768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 8265042159511796252716) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 936833944174329870) (lf 7986864231) (lf 7986864231)) (node (lf 3506485) (lf 9002749776382260445198) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 9076861011850404134926) (lf 1204357)) (node (lf 57728185999369) (lf 6715326497336932417564) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 7084360467899201519662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 140747891441684) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490004101) (lf 3375485) (lf 7674737338654227218470) (lf 13490004101)) (node (lf 1466419) (lf 7896125283639350624284) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 7822338320538517733428) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792527921232) (lf 1062957274601717828) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10537312403) (lf 1008895937332641822) (lf 9076843028238220197958) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 105563719991326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 8265060189303468556360) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 9076437670186895654920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302559) (lf 963877534855512118) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 13690830888) (lf 16980091061) (lf 16980091061)) (node (lf 17248821457) (lf 891797947497889800) (lf 17248821457) (lf 17248821457)) (node (lf 3195157) (lf 1152999579327774732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1153056754470141972) (lf 2483101701)) (node (lf 59926403915789) (lf 954848888546983964) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 7822284274044454305838) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 878288799225069596) (lf 9002893914660080746552) (lf 112710479093899)) (node (lf 64324987297813) (lf 783713199668396062) (lf 64324987297813) (lf 64324987297813)) (node (lf 131956429430984) (lf 9298167918430513791028) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419314385) (lf 1130538759688732742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832446984199) (lf 109964249595944) (lf 9076870055333542608976) (lf 47832446984199)) (node (lf 4362543145) (lf 131951999451166) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 116561923440716) (lf 1827019) (lf 1827019)) (node (lf 1711436585663037532) (lf 7674593206973476683784) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 794653) (lf 1135012667535679552) (lf 794653) (lf 794653)) (node (lf 12953575599) (lf 1080987063388209192) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 9076626823570268815372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 15906218125) (lf 7527055294175667142684) (lf 15906218125) (lf 15906218125)) (node (lf 44535388921925) (lf 138550143057966) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091597) (lf 1130504672680280102) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86871016292486) (lf 954870333855924252) (lf 9076870042139403075640) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 94568603549726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 7896125297933001785398) (lf 14295916741) (lf 14295916741)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532423) (lf 900827139401121836) (lf 1153056760375722092) (lf 118208171532423)) (node (lf 1564861) (lf 1008900880973791272) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 123159664394326) (lf 6241820701) (lf 6241820701)) (node (lf 210014640521278) (lf 8707745983091911983112) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 88255274378863047984037892) (lf 963882476215304259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 7896026213243641315372) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1062934733606715404) (lf 15638241445) (lf 15638241445)) (node (lf 3440941) (lf 1153055654421626892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 16040452263) (lf 7527091322972686172188) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 8855256909476329340980) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 1130512370469748792) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 878300893987373086) (lf 8707908145663846449220) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 7084360459103108497438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 7822338327135587500096) (lf 16577650887) (lf 16577650887)) (node (lf 9298262528114529304756) (lf 140753863868443) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253979) (lf 819754099167117364) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 963870381587218472) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 1130480481410842632) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 9003056017858387312648) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172896167502018) (lf 7822338316140471222316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1062934733740933134) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 8560036925811680657422) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1153055654555844622) (lf 1204359)) (node (lf 1400875) (lf 7822131141761518780444) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8264952088618760306734) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1130511268676403222) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3473789) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 12282405043) (lf 116558702215196) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 116560312827956) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 1107993270875504708) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537312389) (lf 1080971123556745246) (lf 9076897071433748742214) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 123158724870216) (lf 778323) (lf 778323)) (node (lf 7986913337) (lf 7305586267904576503816) (lf 7986913337) (lf 7986913337))) (node (node (lf 855771350710796430) (lf 918839882200670272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1080976068271767592) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1044920334828765192) (lf 1925349) (lf 1925349)) (node (lf 3211543) (lf 9076464693983683182604) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 1134992876326158364) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012101) (lf 109962840309806) (lf 15638012101) (lf 15638012101)) (node (lf 62129722712141) (lf 1044925283906158628) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 8707800052675719594040) (lf 774704907278172292)) (node (lf 93091568025196665124454420) (lf 900806791724859422) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7718232147) (lf 105565330604086) (lf 7718232147) (lf 7718232147)) (node (lf 9445818464107210014928) (lf 1130531063778312272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777044239291965446) (lf 1597480) (lf 1153056758496673872) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 8855392005370522796062) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 138552156323916) (lf 2056403) (lf 2056403)) (node (lf 14020088509751603462204) (lf 1153012773199069192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 7822203208151649861676) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 747674506507804684) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 8560226075896518934540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 8707691955289546227748) (lf 1006706695)) (node (lf 1433647) (lf 8855220867485170778140) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9298113871936450363438) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1130517866820010022) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 1008913529384468508) (lf 1153056756886061112) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 8855211861385427648542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 123157516910646) (lf 16443416725) (lf 16443416725)) (node (lf 7852564533) (lf 1071986464089030764) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659209) (lf 1008900880973979692) (lf 10134659209) (lf 10134659209)) (node (lf 2056381) (lf 1008901980485435432) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 138553498501216) (lf 15101305045) (lf 15101305045)) (node (lf 141304224686273) (lf 8560181037701221892104) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 810742502000967812) (lf 14227767363) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 105564659515436) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130537656284774412) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 9076473702282449567758) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 1153051257985663012) (lf 13355835527)) (node (lf 131403384971407) (lf 9297978754052024352796) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 105565196386356) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 1130533261190987832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 878307491057238046) (lf 9076861041537218084932) (lf 10134659219)) (node (lf 101717107957927) (lf 7822230222052832739358) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 116561118134336) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 140754334695542) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269899) (lf 918833290969448500) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 900825483422728232) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 1130484879457419272) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 9076861008551869251592) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 1008922871206674499) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 117659287601196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 140747891392526) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1153022669206519822) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 9076680871163843870740) (lf 1335435)) (node (lf 11745468587) (lf 9297870667660967264284) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 7822239238048180518958) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 1130531059885998102) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3383707) (lf 9076861025044543668262) (lf 13624270987)) (node (lf 16308953267) (lf 138548935098396) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 138550545711156) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 17248952559) (lf 936857584546742342) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295408773) (lf 94568939094056) (lf 8781695128555888640080) (lf 14295408773)) (node (lf 31339772813353) (lf 7822338308443889827870) (lf 31339772813353) (lf 31339772813353)) (node (lf 679963) (lf 8265096218100487585864) (lf 679963) (lf 679963)) (node (lf 1693418338862825528) (lf 6789140484234552836104) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8191210140077751713934) (lf 954868685058244672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532543) (lf 15033172008) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1071941932593037320) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 9076536751577721241612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1153035863883120662) (lf 9463472261)) (node (lf 15906218155) (lf 7527046286976412385308) (lf 15906218155) (lf 15906218155)) (node (lf 14027399305) (lf 112161863598126) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 1071946881670430756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980775231620) (lf 864776894858919964) (lf 1153035866164822072) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 963857187447570462) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 8855301946572114755638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1130537660848177232) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 123158389325864) (lf 9076870068527682142312) (lf 10671546503)) (node (lf 499763) (lf 8855446048566051340318) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 9298113888429124780108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131228) (lf 8560117987306438590472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 17248559295) (lf 7822230229749414133804) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 1130504670935449612) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 9076734909961325903884) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 7674728330355460833316) (lf 1543626759)) (node (lf 11142328850567594852390) (lf 98966515908636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344237589254090412032012) (lf 9298239972726016966702) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 1130533259983028262) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 122889) (lf 1134992876326379548) (lf 9076689904751377694788) (lf 122889)) (node (lf 65424767508519) (lf 7084333437505344225310) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9298113876334496874550) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 1108015261108060268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 1135001672419401772) (lf 1237129) (lf 1237129)) (node (lf 2056383) (lf 918833285130780712) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 8855446078252865290324) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569216) (lf 1153030365385375752) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 8412526040113556504708) (lf 14362894422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 9298023798844391161900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 828747553117241358) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 7305649321597894688782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7674674288259443916838) (lf 7305658333200028598407)) (node (lf 16174669997) (lf 8265006121918684200988) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132676) (lf 9298023803242437673012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 1130538758749208632) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 10603749406) (lf 1153056757691367492) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761493) (lf 138551351017536) (lf 1761493) (lf 1761493)) (node (lf 7986667575) (lf 7674476113383164837896) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241361933) (lf 954870335466537012) (lf 6241361933) (lf 6241361933)) (node (lf 8389107757) (lf 1135012667535654952) (lf 8389107757) (lf 8389107757)) (node (lf 123160269340830) (lf 1130493675550572552) (lf 123160269340830) (lf 123160269340830)) (node (lf 3547567) (lf 1153055654153191432) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 1135024762163740739) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 7896161321232462676012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1130511268542185492) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8707745986390446866446) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8409a52e98bae134c929517d87a245f2973c059026a000c04552e585d24b42015c02f00563e6a971c3cb07fe04cc970d2c110314b7e2f684df07fd4b7643192db81164b664238786862f18040388408862b0c541ac8316a5af00fc94c52d58b96188291bc1b7246d4b4e373829b0cc94b460dc92c8a59f13c420452cd8372080c0f392cba4c6022a964c5e500ca07a2963c3d308054b160dc80f105ba07a409a92c38f7e4b06438879885b301dc20342d585b20d4416a51e980fa47a295fc4ef08051bc63788c7f06fe2eea378c37506de0dc45e246eb837e01240eb46658de2166437546618cca165c33052bd8aa202a42338641257708dc95cc8970fa321ec3e852b78daa1b6468252b590be4ace445881524ed4ac62ed81dea55f025c05b52ad8d7e1ba2955c5d70dd14aa60548fb883f70ed41db81faa54f0ecc18752a5a16a42e434090b6a5470f2c30b885f111620541fe52a1893a1254699529f81522a42847c5e30bca423a0e7c1b7006a08bc0e7529d812e034294dc09701994a6604b80baa52f1c9c3b047118a620db2386c70d0b421c4294ac6590eb906760b9852303394a4e30181faa52319ac8b2528f8cd64a3624a9164a5170344110809704a94a2617788a30fdf22143f7419d81a206720c5c17103154a1e1d78674a50b05dc0b880b8a507025c067528183860884013527f8be619ca93ec2df03d149ee12b8676a4f300642d852778be249ca93ac26f0bfe19da939c3cb07f93efe0758fbea4e317f4339526f879601a41ff526d84e60352935c29706d949a607580e51f6d499e0718f0aa4cb07042ff85b0a4c719e43c144e981fa13a425f526186aa14fa92fc67910bd227644e889f1055497675f87151d81496e21084151b2149663698e0aa4af131492ac895105f2214417525387a210e402283f4a4a316c439486c50a7d28a651481af1711493e55381a1167d49362f9861c87370e6c1dd4883912a1c843bcc7791105492e2a3872ea4930f241f043fb87960fea923c7af248b222c40a52438a5614f4240524185be2d9a91fc1b7039d48ee1bd8730a4731ca491c46938d26174439c923b0cb948f61e485b908360f8291dc75f04fa035291cc6c10a7d48de15485bb00720742060c6e50e8502f605e800d018146061da91808e971b8436e85b08a271bec3a5446786fe190439a419b82e6066a230c4610a26119a8b2c5510c76459291ad1df0f4d1d162b28744a46706fc02185d9058e0772918c04f07e11db6004876d0ed511b604d846d017548be8ae8848a45b17341f7522b8b76073a3c9c1c10f2548361e9920c8f270bfc0fc47738f6e04243b98792a45313bc2045227838217e40fb5225861a484a911c29f06d9488614b83108feb21c43fa521187a6484290fc3d1037e0144013521d857a0b2c1b6521b911a1e3a437c88b10dd48666fa8df30a7d485e2ed805107e520464238810a42b1acc14547b1911a1ec2909c6bf0e1d484627884290809483e2fb9206a41b13c421484088f7313bc38747778eee1ee2050c1770141482e135826706d948261e98404a40f0f4c203520187a64802902c3891511480e3158672a403181420351ff8c0607e28fec1c103f51e8e2ae87a2a3f70e440c451f98226047c01351f78b4e1ba20c4c5630311102e1e9840aa3eb0f4c302840aa3bb05c48ee51f3838218140fd51db82e2476a3c8c8710f2121ae43e886aa3e3156c2ae8a94a3df1afc37347e98ab212023bfc77f0fd147b63938744a3d7223440651e98c0a07e28f3c86b10fa203a41bc89f106d1f3644987cca3cb224442551e3906e227c44751e18946120241ec8531079477e3bc883aa3a705c48e951dd8ace476e1c3818aa3b3204442387b6816b159c05a515ba2b6202a8e9c56923a5475e406888d10c147560b98177019d474e1ca818aa3a31b541bd8732a39f18445c151cda37a1a2a8e5c7e3110a22528e4c74f056a227444f87de8c4b165438546238c46165431251c78b42169c33951c58b2a165c33951c38efa22628e0c5fb0e151e0644e86110f0221cc34651bf8d1a46f644e889f10e521e68c9863d112e1a2c3bdc77b10f1464e1be9192a377068458d51b9874a46de1909184a36b1d3c8d9d15d111d46c6450889123470de48d151af86c209ea8d6c0b3031546ae0e181c506d946a639383930cb21d1a8d3c6110d1946960358091001a033a8d1c5550daa1cca3cec8930f3946368c683ba97d70dd41b88beaa343032c0ce519f90061f8644987e0a33b0f541eb853ea3371afc3755199896a13228cbc4b509c9458e8b1868ea32b18f411b51938aaa464631e8734a31f087c1c5836ca31b2244401518b871a462608c9156a30f1e0441b84e4a30b0a4417751838aaa1cca8c0c1730282066a8bfc5cb0c3545f62eb83f48cf71ebc33cc88b0f75035633c859f0cf5034e069801501a945ee45491798776201e3bf880690ab19ac37e874c8ed31da442a8592a2ef0edc14451758ea245ce1319171914a1f6643d87d8a2df19ac8b6c5770ea145ae13188730fab227c3ea516981ee009a8b3c17303394596345873522c721d4448c8931121458603580cea2bf229c3d5c8530f55457644f889ca2b7222c42a40b582e202d43d1c39103151df63be87a2a2b3169c2cb83950ad2455c0c4874702321bb20c4c171023606228abc1710311) (ReplayFast.packedGroup 6 0x17d431085990e150be683182f905f916f62cf861c85f319dc0b0906126524124790867700aa002c03f903307964c140b3901b01e203947cd82f920d6137c96f82e925c10be60b3901b01e217c40dc83cb0bea0be42de84dd09fe140428192e30c4206a49a08d1e8b7b17d4909870f20d21664310861d086e1a9c82f90650986170c35c915b07c50be62fa901b0be206e41e58e351c660b6c19b833505f24abc94c828d050a05e42b386a704ae455c83281eb072a1ef43e1888d0ffe215c3c7881d02160ffc26084dd23361c2483485bd0d714d560c780d2a68317342e5934120bd4ca69aa8f20a4c70c043864677a6524184790905300aa498c03c807320923f8498285f104060f2c966808b04ae096c3c4878720ce1ffc423869b0be620743e083ff24fa4c2426e906b05b619dc2d3870ea4c74c1482980552066498c9aa9048818b03140045357a67e3c82975c4df05c24baa931c2030116498c9a9535580ea4cfa9a9c2dd26114d3e35f870aa68b07048f442fda0c60bf49948f20a66b0f441fa532f8ac6061a994c443264d4c962fa861ca62b17e4847c43b26511e56445879485fb418c17e908f0bee16cc98a530f85ba07a2964c3d100964b22164c2c909ae1bb2847c2fd211e4d1482480df01ca3f847cd820320a6418402e9335261d4b76134836ca11f4184982805d01164b743c4908f20914b7602e926da4da022a93ec1b924f917be06c8f9a85fb0bf42f7447b8c4e191217ec5ed08f50be617c82fd047911ee23d93452092080c829808301be3f8496e9061261f41ac987931382c240ca987c5f1079606e417484df25be206c40c884710e21f043cc81eb026e095c0c7929aa5bb4184101905302c24cbc83285f50406414c71a8e3320664c3c96e83c1077a4a74134934ea5bb17c410190531c6a38cc19d8167203603c496e827126264c94146534f86da1b1c38553138bea09fc8c786230d8e140c38752dda536063c96e92e2a61f025c71a8e3305b60be417e823d261e0f041b6826901a14c3e2fa85f1079606e4142825703d61ef43e1888d0ffe215c40e86b9261e0ffa23dc47b00b6015c9a790488bdf03947cd45ed885a4c9a23dc5ed20c24c4c23d906b268a41242f79351206517be2f781b905d24b2c0f453518bee0f4c9a853138bee0f4c0189312a6a310b4967534f9fc24d361369226a697168c2d280268bdb017423d906b268a41249a39033030611ec835805d268a41242f680df01ca3f847cd8097011606e43c388470f82079c9a4c25701a14d1e1e582e925be4c2495ad2b510354d16913934384da4cfe06f8fe088f717d423d933d8b924cb298fc01d001e02da964c47d07e511ee964933e88e311ec238853ea633173498f52c9a67a412402d9065260a022c3c392c9108e0b6c98c5341898641a299ed33d267f4184914c3d30bea10b4914533d80ba4cf4982808aa67b01743c4908f8ffe2074847933ba0ce4ce62f49272a62b109c98a861ca66f09a411f809d04514cd62d985f5265e188483285bf086e417a98ad05f0b7e4c5483253338d860db2998c88d10ae164a997c5c90bea4cb6353861ca65707040fc44278bee109c994c5cd0c414c9e31193258d6241b2936c7890ffe207493b46b98b321ae430e85930d3649b2991c6a70bee172430e53218372016c93ec5ef24f94c7e213861aa63b0c040fc531b879200c41f153198f824c22348c69124054c0e1e89302a5df4bbc32d53178d7e1ce437353158d4641b2989d05f084e101a988c1b90bde0ba40f4530f89ba1c22986d06926171afc3845303809e4c0a984c1b90be207a23c9c5f90f254c1e279870ca60b00a4018802d2036417c26a83d10b9a4c0e21b83f4a59317d42f881b907961e143c48787259222343ff88470d36215c40e87c120ce4c0c31386b90b254c0e1e581b90be207a41ff82db09ba1c3a964c5f103720f2c3c287890f0e22343ff884710ae20743e083ff03ce137412b92c8a603206c95a81e6a5931c3c2d386b90cee164c936c62720cd423e13792268007000c847926d01be10647f0807720c1423e001908f24db3c8497490690e364c02847d06500aa037c7f0807500ee01cc824908f20c2081c964888b10be185c33f868124da419a964c3cb037240cc3dd881525924b941ff82db20d64b7626e870ca587002c00d85d709a60fd2001d06500aa417c0018f210062107c06f8fe100ea01dc0399049211e4184819820725ba0f8211ec24b047a0db231bd1eb102d000e82f805500e201b4037806b211e40cc8248fe10c6e000c01d901b03224b0c0b19052a5ef4bdc3e152c383720b741028131258607a231bd05f00e24184037904900da40cc847906500aa18dc102930182d2414a95ac8470f814706297847e8c6f104495a83e1837210441e486170cfe1a0483391c10f7a1f0c44687ff10ae203440e83e107fe4b7c31b84dd20d6164c2fd86b90e1147060dc81e925ca079c16d906b04ae17ec8e092ff8b4e19d297ec24f0176113423e905f00620f8297dc00b002a16d483285b9049e417c23e80baa5f31e2497bc7ff103a49ca97ad24510bd060e016901b01ee00c482f83d1005600a471a8e3301be3f8404b8027038a070c0c1836d032a09c494d41838496060c95752f38e724bc632e92ef8b4e1b9a900c07d24014bb61e480670822137c975d2df25c3)) (q (ReplayFast.packedGroup 6 0x1c9c3a0473f8e4e1cfa204c3d308110a860e282a0897f0f5c25f41d7837e075a0ccc1730331067e0b9819e832f05cc0cb47478e4e1d1a829c38123050fce1e883f287df0f441f744f78c0213da3c9c0790f2541260e192b2a06701d49a6501b80fa47ca7f0c3d1242d20362b291a8880b11dc1f942f9804e168c0fb41e984da0342001c40520c207a4034904905f2000c0ae880d20a53c8609c8026880b000c17c806d07a610bc278840493b701bc0e0826d03ed0be6790800305f201bc819806713b64182790c00305f201bc0f489db8c0a0f86217920685f30f84819904920a60be403281e900060c5c8ad488d8bfa481a18bc42f07a613bc18b480d901a0be2432c5d325912056037802a83d307a40b280028f871ffc3e1480d8e3241ac30184f326811e6610288148ed7112424245ef8d560952201c17b02110fd62fd870887c305a400141f9a4be185a0f4c00302d2414c17c9061000607a4208905f25d24c120f4d05305f241842f181f920660f8482481b9040a1c6483592f703d20b6c98343e1800607e481982f900da414c8ad81c1061a47fa0fcd0532036418400180f107ea41ac1f0904900de07e21f0c2f9040a0f820fcd0610c0607e21fac3cb25d507e60e081f903ee0b6c136933b1fc220640c888710f3204c21f1d2f50c2d0f8617c85e30796000c9a388150e3641ac3de87c320d222343ff92e9101a219482f85b900760f841f1906509824c5c836413785c24bb2062c53509f1000e17c8f210006083c82980c500ba4c0c83040c59e420be40018207209203140e0807d0c0a4d0c0fb40c585f23c84001820720920704107905307ea0be483085e307963c8420c80c509ba0ffc40b888d101a100c79082f9000641842f183cb0832031426e83ff103221c43cc820720924cfc26e81c104da07cc16d9355026d100e17c8f210006081c2f7904887eb40cc17f807903e609b49ab40c5818a0be47908003040e412403c81c1041e414c17f934303e503160629032830707040fc81f705ee482a062cf2105f2000c107905324260be47908003040e41249948f2101e200b417c90610832178c1e58003040e41240e0820f20a600ac83592df09be205c40c92e3111a21c43b58799026a0b6c0f9826d1fc2276c062402b8382466a001cf2105f200ac206841f0832417c83083d10006015402d8059209240cc30292ce80073c8417c802b083e417c1e8841920c2103400184d5009e0fd42ca85d720d2100c27792e080073c8417c802b083e417c20c9061081a000c27883d12639000e790901b05f200ac20c9061081a40cc078800309ba13bc8358183026a1e6443887bf25a24804824400385f23c84015841920c2107c82f840d23d201dc9618fe120d216dc00151e985f23c84015841920c2103420f905f07a210127cdc601257d000e00180d90ba64b247cd4e35909620b6449882c9c6748e429f80fd097d1eee136929c87fb01f48fa42c3a5fe1c220c1c2db05d24d14824402b85f23c8401584dd030613bc83584f120661c648298e351c661c5483690690586412497282e90f761efc44588710f061e6497342c3838201f430291e903ee0bdc90582c30e7a13fc332402b83063c841fe93030055419e0dc825b03cd00ae015903302c20ff23c3c4c3049b0f241f1402b8f0e41ac79083fd049a0be438a9069011600ac01685a10b2a0b2480d4787849a060c300802a849b0be43c388470f82093482492e5258a4b42126c7890ffe21943c2888d101a0ff40c183d31e420be471a8e33038201f4302840923d207dc212830105ee09bc905905f20d6419c1e485b900620f8c2f08617098219fc340871520ca41b483485d1049a4bca1fec3fd20a500ae0c183d31e420be40458031005a00ac82f901b084a1354918840908fa4bec00152fd837207a21fec3fd030520560dc85e5261d0ff617c871920d6180498641839e42418402e818305f2178c1e583fd09ba20541ff52b38c5e4cda2f7c00b00ea3f8497e85ee87fb41840c1931307fa41ac83081831e4201741e592df102b2054445878325650ff6830818307fa0c0c38652f983724ce412d9300a4c7095c94e43fda0c2060c931904920660ff40c18f2100ba4ace045802d2427059c80d43fd85f21e1c42387c124264b420c1cf2100ba4be4829932720920ff48198f2100ba060c959880a83073c8402e83cb0306022c00592fd00554be617c85e325f10ff6790805d05f2178c1e593530f861ffc40e83fca64f414c17c915b05f2178c1e58f2100ba4c9c26e83ff103221c43cc881511161e0c40b888d101a0704279860320664b9c04582db005200ac97e81f8a64f414c17c915b264e414a0c1c05d03054d061869340a52701e40e0830d25254cee137933aa5fb3c8417c801525f64bf4001534185f21c6c38786bf20d14c9e301930d85f21c6c98653178ba24c5a0c1c18301154c7603d8404a60b1c6c834530380b64c0c0e090489077148441d888510854c0e02d8059209240cc17f91e8a5c31c5483552c5a0d6484e16d870ca337180c98e515b8e3241aa831c6030e1121a6016808a90af01ec9a844f787a601ec27b84088fef0194962440787a601c4203478f8d36187a33bc88d10d117b62e685ec85f3418c17c840d264d17b626a930285fb227c3fb834c85f3418c2f682fd20c619dc0b482f88d73) (ReplayFast.packedGroup 6 0x3f2a3b9c16520521034836912902d2432c974914b008a00e42e281fd1fbe44e42e68773080a3f2a836c40d20da44e48d6914ea0db106c87b92e9229605a438d90ca9fcb1ec419081d09fbb1ad48a740939fba024c0358ee11dbe41b483a80431fca44e4102909f13b609b42ca81f303b6077414b824504760db41da80d29fcb110c7f2506d841607f489c9033213d3f9603580930122010c83a8fe5227240cc84f81fd1fb93f961058fdd82d2432a049c06b012643dc02284390121024e04980290086010401f907520523f2c2e3877382d2057c8659041055205ec078877303a11e663c887b4812701ac048840d01250fa61e2822b0519024e03580932272110c048409387920fa47e5803702ca05a40af9029219641040788fdd213e0c540dc80650f321ef43b680931fca4af27eec3e910a23f7421f91289fcb01ac21f842f2252444c8f8889f10153f7e9748fd98e36452a1f4c03f00d602441f4843921ed0fa61f4907500d600fc048840d1fca48b48948fdf1fb241b484f85dd13b50fa6035803f012210347f2922d2252025c12380bb03b616541f489db21ee3f6484f4fe5812e00fc7f29075048e1bac05d80b725e704641c692cd8ace455a7f2c06b04023f92916c06b007e10fc048506d807a16ec30b886123d61ec4924923f089a08ac96b4fe58f76427a7efc06b1fbd3f662f28fd91fba025c0488fe51fbe48427f2c85f113e10bc8894fdf8d0a4524139929c9fbb03a47e54fd98086010401f907520523f2c8f88fd310261a143bb9149229e41b4139930121953f562068425085243dc8948685242112262f2820703cd120e24185270911227e2f880690cf24d240f3427984f2227a0a5c027029603327e9d22d23e122160788130826f3f6403792cd026e47d47ef4137a59a3f64442800300de1034221843902d2057c0b28fe31fba3f6c7ea8fd30bc6019c078803b1c6604dc7f28fe90d0a49cc301881710324914995921b2582217c16d92f302620cb40d08108a44b180c9124243848618be317930ea64f1f443ee531d852e0b3a98bc60303ed4c5611385b0a62703fc01344d989b20fda987c09904514c268e2924c8d2317cc3484fd9a59a3f64442840d088610bc7f193091fbd4c362b392e0a613057c0b48fd525c63f6a983c45524794c1634d924ca607095c1435301878a1a7c14552ff878a0a3297dc55b0e7d4be6032879887c749cc34283e2a5ef156423f52f5889a0f72979c617242216dc7ee92e91fcd47c601b91f0a5e31afc1fa52ed8b860932975c4d526694b9e2e683f2a5cb14bc2c84f838bea1882442d2cd2562057c4428f83007e4b3c7ea8fd91fbe05940b48fdb25c63f8c7ed82dd1fa603c47ef806722b62064960813509be3fa42fa92d505aa3f9c1568c80a5c70b7410291fea5c30e1c8ab52778762065a918c2dd23fd483614c80fe910b000c44292b101c648c2633c6fb20b522160af8003259a3f54442920d02ca05a497493151fa63f6c7f382d518ce3f62442c071110a49da96fcc49025a3072967c06f0121423e2fa930a98cf0b741568c67062a17d484752cd81c6000a964c03f012118de31b83fea58b14d424052bf80de38ca95ec2dd040a2d9a95ac57b03314ace26c917ca56301c490452779fc605a49748fdb0e363f9a135c19704d60ed40f9525f8892028291bc327065a2bb2818c19120613e0e7c18002a4633f7c2078fdca45b475c908522ba42216e401d8861242f47ac12652138bc649ca908c5b90c2d48367f184151fbd47fe8ad91f3a56a460a8f8c457247945668ac915aa35b1ac431151a18af6459a8cac55d030d3e0e07180e91f05456640e87c303cd38ce137889f8bfe07da004c1090f220022449c1a1150d222e3028408910b17dc204487da33a38ca43dc06725c521c602d92cc858717ec161485d8bd24be242dc37f25791a4e315869290b31cac8ac485386fe4652202c3d10809214603a80908f1f17cc3c7484787964b7a422c1b72455030639380c08a2715cc28948438ace46b20e8c1b703a106060b6818087bb0f241ee43df87920f7a1f2c3c907c9064e0b7819283d706e40f543ff87960ffa0f3c1b903cd07960dc81e490130edc8d04401879610023f9c8090fe520ce4298850904f214c41947ff90a6209a3bac7ff0ee91e263ff87888ee3211c3b8481b908e206a412c87b10491f2643d87c88f1721ec3c547e3910a1f8a3e3c8850f8d1fe644987f88edf224c3b74821912620823fdc89f0ff51fae44f87ea852b21c414a482990fa20a23b3c88b0ecd164e42e85929083216c2c9483f90b2164a290c8430a411ff642285208ff720fc29047f9908214821a6c7fb06991f763fe834c8edf1fe41a642958fba0a52004c76f00111d9e3b380088ee31dc400447758eea00228f4c7390ba24bc28d4c171265d466e0319338a30701a498442d987a60b620fdc1c103f517060df92b0839f17040e744e987ae13a28adc06924ed1d163938744a0db082c91b506b87a248c2834c07b242141961e8922ca0c301ec90647a382e21e8a82fc55923e103fe0ba80fe8453070c11441f7838207da0fac1c103e9112e1ea844a830b05c40c2418782e2061a0c6c1710319077e0df81de83bb06fc0ee41d9837e07620edc1bf03b507ce0e081f287e30f441f843f787a20fda318c72b0c611d0e39387428e83))) (q (q (ReplayFast.packedGroup 6 0x247bb805b1fb240a4016808b25b2218c43882570c2e19fc06a521d801a027490e81dc9fb3092c7ec5217a5b601cc03b911300123ddc9599139083241040868279213e485c0048f770832060c02d82c5205249b6016926ca42f4d7c0048f7725b601dc88992b322721064005810d04f2427c02d818303ba16cc2ed85d921ee11148a5803116ba022c3c286d9242d4d7e08692db04f2427c03b911300123ddc959913926be4d84018843121ed4d860048f770832016c0c1926ca6bf4b6c03b911300123ddc0c192b3227210645c15041821a4b6c13c909f2082060c91890ca89d713ac926427980ea09e2951d2a322714d762d386eca29f44a48a7869d01a94d4e16e819115654cee17e87cb046d1a6634c861ea65f176c02881daa60b01240ed52eb878a0a2a96dc00926763dda099c5db02654ace08692a38b9e4c128fac04d26a54526206861aa01f1b0c15042718b66176c2ec827121ed3f5602583f0903b109497547958bb601441fb44eb8d2e453a244c031011510b62d385970dd90fa6136828684970134166930083d30b1c0ee413380a24cd2086c10d085904c627584e70a7d04361259139030600247bb8131081a108420c841f2252444c87b804b08ee20747f083f10b6616542eb907509821354830914b005e40a482082af01e204340e8413180123ddc0988057201e016c84f80550f7504c61259139026241d42dd81e907d2444c8a485df030600247bb808b0f0a4b648f587b110c621140e88617045619fc3429129229e4bfc86582a9269240a48a5804725663f542c790f709621134924413183d2060c0048f770266403c02b808b026604c48074133809206fc0f483e922260f4c1259139030600247bb809700ee009c0779283031e47d404587830cf21e5424484dd029a04cc82051f580123ddc02c805b2082427c0a691f4891301dc0048f7701a2102c12b860526b904c60048f7700ae0124125913922921e0c33c8131213e096c24441e980123ddc017803120ea43dc2ed824703d12076211840487d300247bb805d2292092c89c85df03062074014804b0092011c87b9075205216e4951818300123ddc02e92db049644e48a7867f0b72060c3db932f108a0fa4865535d8912427a098c24b22723b8476f824703b604c42ec8fd9219520768a480091eee017412591390bbe207493952b388624aca9acc4d520d520769ac912900123ddc02e8183103a1e2404580091eee00bc018907521ee4d6e2ed843108094d660048f7700ba4524125913903060f8c2d985bb0f2e41d21f1c5df07c54d5e2e6843308094d5602792b2880b012c20247fd904a1ff29a9c5cf26a30b140ee534985564d229a6c5c724914d262e281d0a68f03947e5442d885a3f2a9a1c6b30c45111e2238630a68317dc30f4799852e0c4a125c787049504363cc810c913f022c44f8782a67f173421b8620a42b095c8ac5033801203ac7bb424b80123ddc114c0eb225107a60048f77005200bc0ed9074830700247bb8ee11dbe08a400581e9227248547e5804920ea07fc104909f219617e48198183201e0f04125933f01c244a299fc6b3051948560f4913900123ddc3c380e722511e1e359843d0c4510b600480e51eed07a6005800d00123ddc103820d213e41d40248fcb00123ddc06c81e9201d09c63c3914a845308a41388fca85f717dc216862085ef18140fb427180123ddc7708edf01ce44a406c900f04e244e4103820f041a427c865907500ea09b40f981f705ee0bec2ca81dd03b60b0411d836c84e300247bb8ee11dbe40cc84f81ff040641d486585cf03ba076c122823b05760db413883bd242908a60048f77045241d40ff909f041a44e40048f7720664cee06f900e845300247bb933f219608a484f820726754cfe0048f77041e4cee89c82470eed08a67708edf026304c412381db0dd616542cb82bb0306482c00a81f504520bec1b64131858204c299cc45717014cde92491d70c2d4cbe01d82a903a14ca603282dd25f94c3e4178520a60317640ee52e3852e0ecc18952bd8b2a481a916c13d01fd1dde2e781da8ee71ec4430861684a3204c3bb81d0826309440eb40938bb60772004c093201e04c42068773213e01bc9168091007e3f2c04a804320ea06dc21a90f7079200a40b2902902d2057c8659041055205ec02f80f1001148b6098840d0ee6427c0378093201e44a4048803f01ba3f2a098c1311f96024c06d900e886b011421a809082631dcc84f806f007e024421f8773213e01bc01f8091087204c2836c5db03b504c6916813102be4102098c093201e1dcc84f92bf229241b4889919b10324b040b2902901e204c2916d0f722521dcc84f806f0126403c95f914920da444c8cd881b10c617a416d932b0bf244e4342816924220c9c865413180c60644098506d8ee6427c302806f07c11e5e12381da8ee71dcc3cb842f0886444c89c816902be432c97190409fbf010c0eb47978ee607840b490cb02be410418a82dd19851dce3cb90750ee643dc2e38169219607f40b2902900760aa40e887af0f2a024c807806102be41040c882dd11091e5e0b290290ee643dc01d83c9081a05a48658093201e01840dc80430122057c0389041222603c416e81910822221489c87970b9e1db40ed8095048e3f2a3b9c40d20da44a4049900f0ee641d47f0847701b6) (ReplayFast.packedGroup 6 0x214437e8a85151346ec5414a858eb230e41c487430ba219fc0c48edf22ae046437693d50b421afc23c861b226e1a148a347538aee0eac0d08a89070e06248ab8d2302020464645837705221bf419086d923910b964288b1b17c60b945428752990b15749c34c39871247b2542cbe30aee0eac0d080e3239a18cc31e863f20be2a141c39204950b4f4468d475383421d4c450916c8ea7140444887e122be30e45428387031215748ab8d1d02020464642837705221d4c3ac91691a4d1d4e1bb83af078e0c6c5c381c905610b9658d8577075621445f1816f043214049f7915f04c61f5c3ed87d903421eac4528a8503261d4c1c3855d22ae0b9408c876f06ee32129f7c0c71635457e2bb83ab0e0a457a9f6c38306720f1a9f5c07503e54fa63089140a7cf13dc4458310a7474e8c44a516d875645b29f2c6110cd61a329f1d3a50e494f863f182b2a2df0e9c8b753df86ee072419682b8a7bb208441684630a3a13229edc11903094f6624891cca7af17540ed53d58eb21d0c8f693d38ba24d769ae865ea7a31d648f653cf8aa21cd29e6c72121ee1d3a8afc12d0ea6457c0c953bf81464efa9e5c07903e54f261bb8291063e072415893ab04714f1e2ea81d885d7078c1d1816f069a1f743f787d905d54f160f1825ca787118c28c85828467072411993c186960aca9dfc10103094ef61c383c6a75318f41bf9193014a4ea29ddc77d03014ee62a18582a76f0764413c5d90baa1d1a28fc2b50fbe1f9c17e88270a3e13229dac219046d1cde32085510e6d4ece1ca91eca7631544233446d8c9a11b490d53af872a06229d6c371274e200c1dd8347068a08dc15a93ab8fc61f3a9d3c7cd0fc24e9a9d4d2b904714e9e11b834b05694e963bf888890a3214458d53a3905e13229d0c1ed254d4e7e1cf93738ae64dca9cec39f0e9d4a8e41e84e490eb47343458519254621d29cdc56f206d4e6637e872090a321449cbc1a719d14e5625a86fb099222743a753938aea45749c8c3ab26e546d62ba83ab0df646d48a7536187264d829c7c66b0ea14e362978484a717040415c53898ba64cd28c6c375231a1cca9c3c55b15114e162bb9036a70715343908fdd0e654e062ae87a322ae011c056810f004d4dfe148937186f64dc29bec3a30aea04b437f819305de1fbc3d353618ab64d829bdc5ff03e94de637e874f21ee1c7a443c827110d4dde25d80fea6c31d549b05375a31a4aca9b9c6fb0e9d0bae175819104b94dc615a87e3112a1cca9b7c6110d1d4db68b1872e912706a44495367a3a615a412791eca37f0464169485184fa4d9c4288577075606840d48a87171230ec05a86110cd6343c3a88495237d4d9e4289366a6d71b64390536983c60bb29b3c1a9050634a2821c2910dfa078c17687ef114640da7e5c70d0cca3f2c9b191550df61bf46634fcb9996322c6938d230dfa04b436c904290a321447e5508783422a227e5c1a115053d0e09082d29a5b184438f4c3d8cd64732608c5991f9521462ae838522ae046476f8117016a0624141827d048e093c42891ed02ce188c3328c11191234b469086db1716188c3328f77228a435483d820d02c63dfa428c759078a188c33293671a422e2c7bb8c3d1a5a1b4c8629059018e08341008ff51e86214484353678eb21994608cc1126cb19946458d23171a343619686d90c224312608c57707563044063866b0ea2228445288910fb2098c1a08d0d26c71b4c36a8c829a1b1cc4399863b0a9a3432608cc1116a6184436a832d21894d8632891eca6bf22644198582a68f1bf4976d113206d4b6e81b86d31142224492552b38a9a47428e6d1cd0ea14a8e4108462a4db15ec8c0521d8c024b1a90dd2390dd9485e450889123a145a62a686d30e65453e3699052824b04948ab514b8dfa454a89cc641155544a68d98732a2271c8487bc7791145432e8d99036a13f20bc26250758aba4b82820c7050e9d40de1d286fd0e9d40ce14882fc8ffb1ff422e5029820e06027eec779112920f641e88a69fb317640ec4fcb8b4e196a7bbcb8b065a3222796c4d70cc93c5e02681d69e2b19047e64ee18b9e076276fc55d23b51e0e5fd8d3501562a7234cc55d031513ae03d920885970eb419b83c684f309e4165806900ce3c52165c2791e5a019478b427980b2016c02e903684e3173c114c04303b5060e0399168821b17c40f3402d81f20a82004c10d25b609cc96d802d00ee00247bb80d1012e4d1a016c0091eee08a416580091eee00b483a802f030609e43d7923f0456043496d8fdd04e109e6889810d25b609e484f85f100123ddc02d81830cf2079c12b9033229d0b2e01690750b7644e408685b309d509c61398286848301dc446402d821a00247bb9217005a103444691130832105c89c91290be6173c34c41958a06102a016d217005a444c08685fd0816140c446402d821a00b4951410989864bb2016c02d0212059c8144109821a4b6c13c909f00123ddc02d818324d900b608692db04f2427c2f8921700123ddc02d81831dc23b7c86590411fb240a4016808b10e21e143c1825723d6486c33c924504e2460c1ff82db09ba1c6c8a592b30b7243dc02881dd03b60a8c15e82cb0212007490e819502a904260048f77005a4b6c7708edf01ae487c0ca80ef06da0424120817b1f954ace0c1810d25b609e484f85f12196)) (q (ReplayFast.packedGroup 6 0x47526e7c67b128210a475c4d9b9b9e010c6cd800b009239726e7c9411d7219ec6e78ed7887e366a0f4c5d903d1373e0728dcf02e205dca154def92823ae4218867b92823ae433d94071dae37bc03b806b1b363a9c20c92149daf3b5c74789411d7250a406d8dce9daf05cc17289411d723b5c6cd841f242b1e1c7634ed78cf601c47538411242a3b1a33dc67b1b9e475406d8dee9cbb373c8ea80d91bdd22362eb94128cf7485476389411d7205cca148e8f0cf600fc6cd841f05c919ee90a8ec712823ae4a178ea7111a3b5c2ef83d328523a3c2dc817502e205dc9a580b720da009c16c822b1cba06fc6f78e3b00c2096c01e82010cf550be90a8ec702e650bc1725429809650a2a17c9411d7210642088d9b1d1e00fca14c47725094c662099272a42b25043c38eb8928325040718deea0db05d40bb81c100fa009a4a0d06d1c7650a46e7848b0a7a14ac0bb8173285a08ac90a807712820334747847f04ae09cc136803d0b8e4a1476b8e5d007e17ac6cd81ff00b619ee33d923ea42b41b471d91d500d6366c03a8e5d03fe3a9c2f8806923aa01ac6cd841702e648540694941a852373c02583d1091650b48368e3b02ea05dc0b98077019a009c9a5827304da09fc76b8e5d26323b1c1008685128150b629e81710a5605dc05e80b7009611faa15c247016d41b6a148dcf0916091c024853d02e214ac0bb80bf20da11faa14d42901ce366a701c26d1c0550a606e94291bdd500e0bd8a2c9d87142c28092c69cab16d410386169c0705dc0b98e029b8f05dc0b98ec31b8e09b4701c07501ad371e35686ab0d4e3b0ca15852b0a6616440b881731422371c07494291ad9371e0b8817702e6371c75a8e551b2601ac0b180cd1c0609fc0bd940314660804001542b81d603946e3542980d64752a13c55507021cd2761c6ad0d563b0c35580e31bed0bde03e82f69bcf379ca1380d901ba364aa13cd6d01c2371a6f3cd711b5e039c6f3540d9b1e1054a0b940d1b252d4616e8b50a84b505c6cb461f8b92187aa11c5f10fed508658380c71841507e2cd859d004d1dce2dd8772a83b105420d8e82a807010ca01541b881e3a2aa09c431282547de8fb865ca83317e430e467b8cf6079a9fec04d27f9505e6c784111b155056a0a841f08423a1aa0acd930836362aa09c4d307dd504602e83fe87e7174c1f9540f86021c2aa06c5d308620fce23a83f2a69705d40bb934aa817096c61f535d889a1304151935ca81305d41ae836302e605540b08310a80f05cc1724e2f9c5e01440228d7c9c5f362c0218e2ea80b13bc189540382ea05dc0ed81bf0b36009a6e0d40308b211546e054039b8e116c74340c18ac20e3c0604a1183662842a00c2c703b14ffe8e9804710a1053e0a6814f004d4ff616691c88dc70f441ea847e8c8f193432385b08dbf1b7c37185b0a7f70ed42be815103354fe62d085950dd94fde1da8141032d4fd62be814303314fce2be814303354fc632784868473175c9aa93350166063211ac239068208d2508c1af035228429f7c3b10ec94f6e8718f61082644029e8c41d08363dca9d9d0ed1ea6108487a53ab8daa45329cbc3950e854e462b493b290a315a44285387a5a60b3a9b5c11905a94d96792906f040e41328e5d1cb05714aee44a87e327bd481603b84f8a39317640ef48938ad2224a8d4c11b235146ee1c693da88cf15149af8466a2f3193c23f50cb8aea4e42818c0270b56112a7bbc36f065645e2644d0311fb532063a790f706564daa61dc6fb232d2fa641c8891229d2a262ae918a9127046442842e585ca4e5c58d4851872a455a3f2c39523a611e43a242338daa0dfc31e8731112a225c3f187d104650b96172838715110b961728a888fbf1fac3ef47538ab64f42172c85116360b943a9855d22ae059c2ae91570232045c0eb81011dbe028c0c4889317d22e2c7bb8d2119120ddc36c81c927be41643f286650fa232049e848938aba455c08c811703ae0a043ad82cb187612942c8850102ca14bc38688931f971a9c2f6847e987715748ab8119022e075c76f818901760054048815b0eb60b2c14085010e1a3f2c9e886a71127224c5ae8b53170e2d9c60dc2910642031c9be489399860c9c37e90c720b608347a247539836224c1c38189035234a45c48d1f050230ec3a982192376455c08081192196321a8ddc5690ace34ac687837f0da6190495d8736a1970ddc0e486d927be421e9d58230a0bf180c0fa4d2781460612662c54723a1306e0d48be690b7086442d42e596360b9460d4c85875e0a1a640c6330471318e0e4832d0c220f1482a4753814602a43a94c1b8352345a3a9d1dd1a1d0b964288b1b17c60b943a9863d06fe2a241c381890aba3b7c8ab80a302324d8c39888970fa208e45c181c919011d4e5368753210d29b61c4875905951d4e19b867f070e06242ae9157059604643ac862326c90b9658d83ab10a22f8c17281a114da0e1c0c4855d1dbe455c66280a30232318c1bb875319961d6461c8633190a0ebc60d82190cd6347606393b504c61f543e54c858eb22a160b383c68ea70ddc31e854d0e6a225c3e8823903922d9a172c2e510a22c6c5f1863d0ea60dfc58d8577206e228444891690e621b5454483870312455c08c8c828ea70dfc2bb854121961cd2172cb1b05ca068464242e590a22c6c5f1875305ca) (q (ReplayFast.packedGroup 6 0x23644ac84030cbd1ede34285df0c2e217c33c800b00aa0f8c6c7906d00ee360c3dad0671ae11e466cd867a8f0710046cb85bd0d0a177c2db861710c247ac33d8e8f1fa635f46b68e031c9916ce2008d971b3e177c6c986850ee616f42d98d8b1fa648446b6886123d61ec43c887831af91e460b8817727fa01246ba80bf0076113491e47838802365c2dc867b0ba216f401e923d049a4d740e845b38cf617442008d971b3e177c6c986850ee6134c2d947738802365c2de867b049218ac3b98d7c8b6705c45fd8a9d080605c41fb8783009635b2201c47d014a35b2128c67b04a216cc12782490c5635b46be87b50f6e1e444088dab0806368c70e87390b4e38dc37384d31b15100e2008d97006a1c6c6c3816102ce35e46ba82af01e2100a701c029009a380a743c029009e07441578d7490bb11d442e45b38b66361c97f8daa8b6710046cb867b02e61c6c6d18dab23d2142417242518802365c2de867b0b66174c2ea85d11b1635f46d1803d04a235d438d8e869d1f00f41288d750f624d24743c1671b0d38762de867b0ba21ce432e865b0456092422684751afa38746c54e5d89e25022701c1091ae91a4e38a86931b4507e60fc81e690bb362c2268479084600dc6b6462b8802365c2de867b0456093c1248d6d1afa00d442244018cf6172435384010be6452433d86a7080217cc3158e871b1e3a3c6c180690b7a49ec7014401880217d499e867a880310047478e871cba369c6c18d8f0a660d741b185391af20c6427c82e909be3352200cd9f1d0e363c7478d830be201a433d86a70b9216f46b8825b10ba043420687c11036100430d85f50df6369a747ced70cf53a1e991867a9ce7064456e4e1d8b8e3872734c31320353966a0e8e9f08223a1a726c17102ee094c05b4e1d807a3872724c06910b9094608482af04a11a46348865c9c6f00f42e3934d049a113426092ee9c6701dc8ea4e2ba40619ea713c01b24f1387692491d9247d380e2f891589bcf002c8ea44238b7249221f9c42307e526ae02489aa9bbf1ce46edc3c50ebd372e02689409b3701444a046918e7236aa2dec0530cf50fa67018d7085f70bec6e58e5885f7361c6ef8d9680a7366c29e852b07d2014c17d85d5128209240248051090216f46e38e030d21371e70e8d971b0608146c3469187d20bec4a080491b36379a17dc0531b3601fc17d8d871bbe3b5c6cb42fb9b36014c03f82fb1dae396217dcd9b00a601fc76b8dca80ff389c6be8d8303fa361a029c3e91b3614f429581731b8e376c2e486a705f6188c30e8691086e16842cf85f91c66093c240865b00a64d2c03f80d304fa142c3b28e2a80ff058403f405386ce0d541ae852b0016014c8ea82c904f64bac3a14e338b921a44353861d0bf2188c21b836702e20d740bb81730b7a0a1c921827b016e002c9414dc78a7a0d5429585d512820924024940100a207642408e330e86198419c8dc69c671aac97f4ddb9bd6380c6ed8d9301c635c26edcddb01c6000c1068eb49c5736ac72481ff1cd116f635385bd1d1d37ae71b91611b2d376e6f5820d1bb5387670e92de9c4f38ac10482031c4d38ae72681ff1c550fa61f493411c66002c03a8edb1b5d38ce9a083e91d4610f4a0d8e331ce6083406f8dea9ce7037c6ed4e599ce608347154dcb841e372a6d7c0df01ca36ba719c6ad06aa0d741b185d5128209240268e3303b23964146534187d23a8c21e86ad1c6e2504124804d051a38cc21e8e370baa07641aa835d06c6396616983c70a1247a271bd3411cb207fc71b5341840e083471352df9ce6081c72643e99d4610f43568d9b1b2e0fa46c182050402361c6be8e338baa09240ec833905190fa67518d9b0d5a0fa46be8e33001601d476d92369c6710c46c5803d0852363c206941b1c6635c46cf919b102e47ac9a6844d0a1612b21f4c6ad1b362504124804907d248de6b680db1ae145866c182011af93a8e0b982e501124582745cea308263a2a8b0c17305ca366c3c386151b2d387610782031cb1377e105820f1af9372e6cb82091c6d366e1aa835d06c605cc0b48ea71bbe45841728d9b00de187c0b282cf1b96180ca0d815f062648dc30a8deb032238726e5cd9b00de45840b982e50c3e276c96486151b953ae675c8eb48c3f1a9c2fc861e9b3745846ef8ea702d24b7c6cd9340a2c3377c753816922c24b7c2219340a2c3377c7539160a83705dc0b9826d0199372e6f580db1b954586221843f1c06140c09b820b1bd6038c75a4ddf82d205dc0b9941b22c2377aa0dc16902e205dc06d8dbd007e093c05b54078d2209ea4d5c5d504a6076a488c9010346233246bc911034606ac46b4911918206944d548f791ee22bc0d88910a68338dc0fe8e58a5bf4b7c10582051c4d4b7e71582011c9948560b8817314213b6e23c92849daf17e499e48d591aa06844874ec784b64b7c5714eb9a8363a8a753c04312813a3e35385c90cbd38ee35385c9268137be0ba8177283d373e0ba81770b5216ac0134d9b8d4e188a4a0c24927ad19ee33d89411d723b5c6e78ea700ba37bc7478d9b1c7600f433d840d12823ae421e8ec7041a022c6cd8e3b0cf6250475c843d1d8e08346e78ea70bc637bc74785c7007a10341aa852b0f0a4b648f587b110c6093492481d10c2e130422682a30db219fc76d84ad0cca163c8f64e5d80e6) (ReplayFast.packedGroup 6 0x1ac048522582b6066a90fc13926ed480e044861504290bb61a5825905d9479e8b38049253147669798cf0a31f05d414c918e85eb09741a582f49fa7032c7e941d383a6047416a51bf8da64e0a8c8d1612375458e94d800b253145868b380971cb9456603c81f6a2931b9c169506da3ce1912833c6ab09094106261922a9db7112472e4e2b9b9e2fcc7158edaa063335c1918b9ea0370c945844fd38192009a7e5c2d105a601340ed49918c7a2fca49fc991064624fa7cdc1251a013b6e69d93b118013ae6295853d285a1212747d1571d1e062a75ad1ab262a0db21cec28f06c20bb40f0827a87330e741cc8b089d4701243bb4e9f80924aba747c04701753a1e0c59157008e4a62741c29b06d939ce2cc85950e1d39760cd916700e6034272cc04b07ed395603781f29c9b0d2c12f4e3787ce11fa15dc2bb06d938be5d28b4f1c5715348c84d9f8c82367a70ec3b506d91e5e0248796824b0e340924e038c7612548b18dce9bbf14d423f4dcf8c764f3a6d3c36104a91b4636893309b47095410f828a9b3f02a411b4d97871a455a6c7c6b31f9530f61d48c3c9b170e949bc47b58aca1ed202fc41500bd361e3558dde9b07179472a4d7d87aa40c26bcc543099135d62b792da87c710541f14d7188363f4a11cc5d70471344e1d4938e8b8b15b48cb40f18b8a03c2612ce591d712fee02e931896a315949f84233865a08ca0f4c1e9282d28be1c691be852b0e4c9b341bd837a0a523b6c5770ed91d9e1d287668f7701d43dd4985807a4d32086c069021925662ec9400821300ec084473786fe1cda092c563024924e62799224903b013c40e488b87a63e6a423c067108d21761d891a0908705c4421480982e620221f9c3870311094e2ea8252857f0afc1f943e98bae0fa23a9c3890ea51fde2b493968f6f01f444545c180a217023dac72708ea11a493091ec8f230ec49f94783a78208c23b9c18b27fe02ea3b6c3ab0e9d1d9e2b9904084730fbc2b382388d270e449c042e3a2ba1d443a6851b05c60bf2348c57b0eb6164232cd2a30e9d18ae0a083b5061d18368b382e48b7b0dd48b445b38b4213a226cc4af0901100e32c874488034a5c76242538092094c0ef42f380fa1094277888a85e30bcc1a282f083f707ec0cd43f381f2403a1f4c04f09b10d9e39c82518b1e1d720f4c419083e3a0a078c2af03a100ce33d80330d5636aa04ac2a30cc9017e03483e28067017c2008d970cf60254005940d0066167c2ca85dd01e216dc3068da30ee61a42078c05f0802365c33d8095001650346c780330b4616f407881e91b261edc6cf85fb1b4e1a4c6d540f180aa1774128409580be363c01985950802365c33d817506aa0d8c0bb934b012a03c4a0b8411243e012c02784751c5e35b46ba941307e6368a078c033012a017c6c780f10bba07a4128c81724e507a6019859f0b2a10046cb867b23d61ec442e862b0cbd02566c9805f1b1e10046cb841501e200cc04a934a81e301a403183e91b050256014805f1b1e00cc2cf85950bba10046cb85bd0cf605c4939881723d61ec4315865f089a108c6c58e2f009e0fac1f685bb03a235d454181071a25017e019805f0bfa367c1ae86011b4e18146c1836706c601dc03d8d7104f635e418c825b05d2307202fc0330c02181472e80330bfa0d743008da70c0a0d8c6bc831900be47546b8405f9b060ba46cf836706ba05cc061825b04f639ca019c4011b2e38ac6cf8251081a00cc6c59415284a0f2416c8d7120c235e40f48d7d036e00f42d9876700be102427784031b4d017e02f84011b2e177c2de867b02e205dc005807d02ce360c6ba825b01e2079c3de87b10eda18ac04a8d6d08f202fa3b3c251080200cca128d97282a41846bc840d05b235c47158d9f0b7a0d9c1ae83631b0e1d9c03e8d8304f60c3c12d8b508ecf361c0198251080250946cb840d081213bc38c8da68b6710046cb8da30b661c6c6c345b3806607a42de81671b4635f46c583550a560d8c29c8d7509b60b5c1f2c4c3055e2d820f4c251081a10046cb8033282a509416c8d711b1641846bc805f0b720f242de867b02e214ac29c824903d2368c2d98167128226ac6ba84db005235b426180f1012a2d3451789390ece02ac40583e48b6707a433d82490baa0d541b18dcb05a607620f4c67b049217541288401006650946cb941520c235e42068e2b1b3e177c2de835d06c64ff46ba81e90812137427794011b0e0c4c3fb93451b05100e2008d970b6619ea0f4c251080200cca128d97282a41846bc840d05b235c47158d9f06ce0d741b1800b00fa07a46c1827b1b0e0c3c12d82dd0c1e3092019c251081a10046cb817502ee00cc2dd85b71afa368c961921e8067094420684011b2e00cc6d184031b2610546c792c3240d16ce38c8dab1bbe361a201c67b0066368c2e98475282500ce128840d0cf621946b683d90802365c1aa83630d9200cc717804f00a235d41f9c2d7055e183c0b8817b14cd00ce128840d0cf621946b683d10802365c7158d9f0bbe16f4a06938907e6364c34284d51aea00cc6cd8d7520da360c364817506aa0d8c0bb8d7d05ae0abc4c281d1004e1ebc02a80770cf21ed2128c4011b2e38ac6cf85df0b7a19ec0ba817102ee09446c986850ee616cc6d185b70c2e21843d887831b160f442e987911afa1edc74380271b9e))))) (q (q (q (ReplayFast.packedGroup 6 0xdfca76838707e60f1c1ac944b04be305c08c91bb145e0b3c051943d038e5392a25cc6d18463374979944b19a153b61bf947b04be535e53a81a116114ea6a738d550c7a024c1518287075e0f1c1c394e10392535c9d4831f14e9539e04983ad05964fb41c394e729d72beca74c1a114c9539e16583871aaa024c11994e0a9cb4ae411a54e194660684560547b95d2068452a40939aaa0ec43c893ed29c2024c386947b181a32bc6738bb10dfa0724308907d1dc2451aa3dc31b1e562f046038573276b1b54a3d4f2ba76a326a049d4e107624fb41e3838729ca30346578f2b19ce2ec40e48092a9cb0ec41e3838729c24fb43c88d5529ca31b46548bc129c62992a72cd55076253849f68bf90c7a335c5cf81c9063e535a8d8d1b125fd538e9c79192a9c30cdc165835128de0a1aa6fc12d02094ed61198b9e84bf19ac31e821904be1f2c43993b501d21a2aa6ec31f0752410a049c31f01254c9e01f816a8eeb05b43ba93270301471e3088e02a1a3471c15042eda1a20bb444754db975e072460545359fb24f1c37585c11e2e14d2a6cc6d31945321664283c6a9af43349e3905ca9ab3f649e38740a9a709b49fb54c78c7a531aa68c36f0569533e64d831d19ad061e0598186a99b0dbc1b88bc0a06f4ffc7e9451b86ea1cd2176c37b22ba0bb428d9036a4a318049284edb8a5e3b6aa65c7a5299308641bb876ea98f1b54398457f8afe14faa30c9911a8e303431f8d689323518431d8990a8c3518460544038726100aa62c39306d90f9e2af848707ce1212a61c5d50cb5530600f8019019952fe37f8720a97b12e41b654bb803a005c06843e787ce12baa5cc6d91ac140ce1d09032a9335264158549da972527463d54b986560c8465e54b785220acaa5ad3f30e1952ce2d285ab0ce552c62b98d4ea95f1b2415b42ed85220bb2a56cc4b0cd63552a55c29d062552a61d4874f0e9a15cc3358d6485db1bf417654a798ba339c42a8d68a7c3193c39f434da7c20d325a8c3d107aa51f45a851c7a38e09eaa52c32b1629528e31986c90e8d1b3e36786d70b2552862fb85b0a93f12d4263549d864a31b2993c2a9054e4c9c118477586ee1dd2a4dc6bf27f21c2aa4cc7e30699525e319863f0e8a2a4225dc3a9074a308a25cc4bb09720a823bac79b0f420bf43e882a586960a941184105874a1c1494487668207040c0828774a3ef17448fb4f31a7ee0504798862aa347173c0ee50d1a3462bea132c66b21a10986132834704c152568d993729fc708247f14fb182720a82049cfb10dd64172028c0510125524e2e586e8a92301ac068530180924c02a47d4390ec94fc637e93f0a9071b94090948328f152363588764a91716ec0e8548986e208daa43c38f00261b7ca42c2d3009a0b42a41c9ab05a952069508d54a8ff005400580baa8fb008400980b6a8f7302c5e89475169d51e61c786e528ef15843a354758c22362aa39c03f259d14d62af84870a6a136aa38c49b1a2d51be9fb826d0c5551b61c69468a8d7516c02182cea8d3046498291baa8cf15dc30886d31b1538ae7158d44a8cb0a043ae546380e2024279bc2051e6d51863208d44a4bf0894057925ea8bf08b4398545d8b9e172c16a48898ba219723f9c7f311111a263bd868890a70dfc31e885325721cc2a2dc2cf288e076aa2cc5d50cb9515e13a92a6a8ab1bf47d74e838e523a0aa29c04700920b52a28c00b01a14a7e94f8a45014e2fcaa27c3b122c14a7e052929ea89b1b2c3b446258d7e1894373483d907a1382a25c0a90c7e152c43a5305a88e4c141675449912245a2a23c2cf0bb20b4aa22c48f1a2d510e410882d08be14742624e1d852e38728eccd9f23b1510616885d51f9550fe1bf9168945f28bc1ac93eca87b1b24398543b8432367aa1cc5650c9e1d1a3eac553014e21d212fc3a90faa097a176c3a122ba1fac17682fca86f086411854358eae0f1a8b9c66b075245cc689498588aa2612a19c3a9286319ac131542f8762459a6cfc37f0e6e4ae46cf542b8c021c2a272c6ff096a04b427253678c061c2a798d36706253cae60680a515513c767958f1d04163cc2a14c1e3064e3fb243ac495075219ac43a541f8ad2474c1278746a7334e64611541d8142149c3a3541b848e0b3aa0bc145274121561d08854a82b168c2d48672a8270ec41e3540d86b20f1aa04c52f015a0282a00c6fd21ad4ff62948d96a7e31bec6704f5588223d529e7c297061d4f060cd807322cd4e5e1c58123016206129c7c88f271b45743b35383a53a065a9c0c6e705a14bbe063812d1fad3c2e9778f369e133c1c784820b1e154de67408ed50416392a9b3c60300ea07da9aec5f50e154d360358091001a03329a5c06b25394d0625f853ea67b0ea49b953238eba4fb2975c66b0c7612548e691650d1615ac1a0887322ce1f54975531985320db298ad08b1e6e082482852ff8ae6344a977cf2904023dca93cd27919cd4bae0618262a5bf0dd4399518fa31e2dc2176c2ed0e9918c629e8630a5b7048416a4da78716369c16752a38c6608da94bc4951a8149ee3278744a4f32ec40f18c5ca31f4e14560518982c2066a404c38b076e46ec8c480ad0162148c2948809231e009a8f3c5232719088e395822306d90b8e1c692f32376462429185410e661b24517936b06b2479a12fc2e304bd3c8609f8f20a4c3) (ReplayFast.packedGroup 6 0x410e5bd916916fd40de2ba812d032540ae1cf917b26e540a62d6859b0dd91f7e3ef82b48d131a244524fe38db2362a795d32f278e1bac2414f139a2646cc6e74f098522532277ec1a715f539360a281ed062938be5be81a7158138ae3758f170309359e0e49058860f0c1c9054d1d83121bb25dcc5d90dd12a1654294b9195d2a1636a94d8819b530406685b0861302c408b818481f70c2407d4a7f94fe3da40748f0494ff03ac0728fc0945f28bc07480eb1df928be7d580e51e7924fe36d81071e2521fe006945090ef003400580ce819b389c01080cc8fab3c241078fe28e8b3f6c7f9820d1e111d0653281ad18f518be308905481f703ec36382a085c70c8486a4217895a3ee2049c0930c5e0a54049862f23a6028c4288101272218cc3fb86c911260b8c0d3821705121d0456a8afb294a4eb23a0c893072a05c439383b723564fcc4f28bf909760dc443b462f94fe0b8a12fc37904bd12ee428810f206e4fda177c1c916f90b8e10b8cfa84bf153c814421781260e246aa82cb04be09f425d8217052a09f41c482cb28f6535ca70866b0dfa215445188a50fde1f64131c1e3064e39349b4422383e6395403c816a842f024c1c482cb04be09f425d84031aaa1c9c0b983b10f220a541e393ed0636085c319823f06da0a3c11186fd04c6403c3a185230ac2066c09482ef0fde1fac451887f29522d5c6298d2d0db2305a131c01d002e04e406881968447308c53a87d519a1085e1c483b1078e0c6c16587910e1a4fb414a817304fa1c9c61c87410a46158436493f90336459c09481590272030c807836d0446085c33a8263182e31b4335914a84c712ec13182910dfa0bbc3f887eb0fb221fca188d2d16ad098e6118a7519ba19ac083902a84bf024c1c4826310a2097c1d78a8484bf024c13191d30fee0e241658851057e4e440b887270c5e0db41de809307120b2c25d826305c6474c05193910c661fdc44983f31aaa1d149fc934f127e2f0412f8c16927f0c84a00474597a2308c6368b090cd608641bb8d1c85c71fdc1c482cb10a20afc0b887270762504c143836d02b209a40cb426381260e241658d5504c6535c1718745127e0ebc9f694e129aa53ac0e486fd0c2241cc83e90770b924c9249fc38905c61d1416594d728f6097e10c866b074a097a404c16d02de286a3a2c633292e18fc3a281a116450b8e52281a115a9098e0498389059635541d88791078e0c6ca5882630aca1d0c3648b9f28ea335a131d29f017a52042568fc084bf215445287d90ef6098c071868a8127355c12f831b1aaa024c0d6839f06ea0eec40188911b9e2a6c69980b525e63cac5fc425f9aae097c171809284bf097c0b98a2f043e0edc9f9809306ea29fc1c880b5290212b476290bf23560db45dc893f101221da5dcc173076e3b148d593f723020a742919157022e27947e94a7f835a2a6a517c25f01aa52b404981ad153602d4a4084ad2261024e0498cfa84bf024c12f8cfb05c7069c59641878ace045c0c3426584ca06b40d38a1a84cb29fc0d08b1484bf024c13283b727e6097c67d81ad06ea2a6c66b8d4f10ee1d9c8d982e290ef0e7c66b8d4f299e210e8bd876684bf099404993f7230203242918cfb035a2a6c4f2946f06a2097c74742ed99360ca45cf425f838a097a132c0930511097e1a8829d10863f4a049cd5501260e1413e825f0636099462e83a905da2d042bb82cb0672339c5d89043195d0bb613e8c5d07520c6c5d882ed19ce0ce43c88caf1ace15cc82142ed86364fec6b392ff0df6184487b426584be024c13e8d5510ee0cdc17680b5067209941bd918f182e45c45b14265945e2ee4132866b03c64a347158b2285db0c6ca3d94d7067219aca7094eb03c638ac1768a1a90ef355412f809304fa0cdc71780b509760ec418d91b124f2305c5ab8c43024a125431d8c5326de1b4c9cc877910ed49e61d8831b25d633445ca86fd0c22215487bd0f70e4546c605a837b2362310ca56928ca36302d49758d329c5f0c6c19c87910e1a38bc6368b63182e1bf40f1866b21524dec8a94e2f9c5e308c5ab8c590ae6184436a8d8a9c5f1c343358e2f0dfa03548a94e2f94ea46c46704265a38e310a12fc09304fa0e146aa83c707620eb412f8b4118ba49e43358e2a84bf0e141e383ad07620d6413e826504be02d41f9918f1c5e45c460b8119283646ea8b8c66b03c638ac57d9171164538be5b18b57174a2e548dd854d1c5d463e6368c2319a245c68dd85511c5f18ec051887484bf5384a3d94d7064e097a715c0c722da45c4130426584fa0e141e383b1075a0dec13280b507e628bc1488bb9063e097c6298c430a9a1b6c31d9371219a0404127818497732d5c9478b94945f308c9478cd084cb5384a3d94d7063e097e0f1826526f6422a049cd550126097c18d8337067228bc5a08bb119ce32bc0d085770c222aa46c583f3297128be5178ad5178215dc9da4a2f86fe28bc1f98bb9046631b457d946719452ee68c791b31c5d28bea70823329d5097e0498d5504be30345a081a107562aa41c382cb078e0ebc62e866b0432031c13187d9114a529a12fc0931aaa097c56a81a1075615dc522838707e60f1c60083af177219ac0638d131142229444887d92566098c5e0834125e64a34715425f81263554a7393a904be0ebc9f683c715f60e1ca74425f8c7a)) (q (ReplayFast.packedGroup 6 0x53fc2425571aace5284128c72704a23b52ab3c2e9084254ee39395572a26559c38c87152a762ee475f82511de5559e29883d3037e14a4395853b06d6176c92887271d82094477b55578e5254ccaab8e98aa671c6438a8e6d17723a52322c6270d0219125b9c1bf05d236342ed853107a614a4395853b06d649446d494a11b32103409984d30e2a3692174d567083e06fcab88f3b081a106c8258d850e521cac1e985b10bfa368429885290a760dac9288da91b2a0d7c1b290691af60c6417495330c2a2dcc35a8dacaae3559c20d841f081a17643e18d951d7e05a495ec71b1ce11f0e2ec85d50b2a16e41e482d9257a015403d807d00e235ec6c28d9d1b4a35cc2f2956d1b42189c12d87c32ad755746d447c383721aec17485930f8607aaab3d4a12ace3664206904aa94306fc2e794a0aacf10742068eb72aba3b4c8348e1f2ace4d1472d82e92ada55ac03b92092ade1404257556f8d6a3b52ab6c72b0bfa1a84339556b9bda396c1b4835f1d9655a613d825b1839559eaae835f06ca55969008318a80b4d14a0287b6aac71a7475950419cea39b473e8dfd0d0e4102ab0c031260d3cee395872907a63cea368c6770da2190aa53c13309aa529aaafc4f320c71ca48314e6797723994aae87151ccd55763949556a8571ca4a15555b88220422aaccbb91b49555e30084ef0e1155562dc841f2635554e38a8008aaa3107c744554f8e2a3abaaa6c7151dcd2ee639487271771552e39487271d5e1c547568bb9858e2ee2a94c6952a51552639487090e16137416d91f2aa8f1bec77b55458df647ce8f9926ea9431cac39483d32941550e0248247253155063569528aa7f1cac29d836b0a6214a474c8e8507a64942128c6b504a154f639487270dcd109603d84f1084a4822a9dc7270e2a39f426991beaa731c9c128553788b64922a9ac4d30dcd54a639587272a5149c63959270aa671cac393867f0d023674a94c24928b1122620f84888f730f4c3958729037e16c42ec95330f7254a2a99c7290f723b4aa98c419083e3a12a97c6fb184154b674e84131b59263e37d898ea6bb1ca49ae552b89ae1b9aa86d50d1cfe54a638d8eecaa1b1c64a8655279d82549638c8e70aa471c64736426594220992a90ce810e323bdaa8fc4f109d55476a8e841508363a12a8ecea108223a22a8dc5d90dcd546673780691c9d545e2ca8708aa2b17ec33e55138e561ca40df83d10bb616c2a88c7191dcd543e38d8edcaa1b1c5473e550b9d4a3a342098d98aa1316e42db8e94a9ef0e24a7b504780de411aa83c3870309541620784550b7e49cc0009248a58b157c96284da83f317940fc550383360b9298ac57b0762066a8b8c0310b7e0932717d1711c5d4c061639300a5eb143425484c125e93ca698a820303fa3ca2816c2a9055640b2a80c92712560c7449254ff848e4cba751c2471d4549be2f8926ea03b0abc80e54fd8abe121aa6dd4db19593cbe0fe8f2ea9f7116c1178bbc9807300c3208d3ca9f306bc50e50cda8260e1414350a1a1624b2283bd0cd20ee07f485054f78eb21d0aa7ac611064e1c927a1c297066a3d0a1a1c6d30aa212d42b693b91092212c4168891098a1ccc397834308a21feaa79c77b109d53c61c4875724f553be2fb92c6a9db0dbca75c32b2055111e3248446a9d319543708746a7474acc36d93a28fab0eac0c947458faa1d12a22c1d703b2002c2ca932aa83f0e4ca0f44e58aea1392354c49328890d9e3548366a06f0e8c81b54b18ade52c2a73c3872825487e089921e81e300e407853d58ab64f523c1c3770f054e562b99394a74f0ddc9d3414b80e6052a9f3c07b27cd32061cf8c80a7fb05c416293fd0575525e2789496a9c32244a6b54d985a24d5416754d786fe1cca17cc1c105f1533e3848314a45b044491654c18a8a28aaa5cd39b160d52a646786d311c1529e26982d29e1f03ac0718f0ea94b3d9c06f9008a92f01ec20450b1802a002c05b4f3b8c0a16c2166c56910a20b34a4b4e5988fa396279ccf3908223cea856d0ad082642c2a4bc38f0e8d52062b7939ca8cf007400780baa8a315a43a34e1d82e638721c5c38b048e0b340c2544b8a8a150c677543d8a8a150c6205431a8a64a62916c4bd2459506e9f593170f3150067f083ef20d6175c16a53cf8ad2474c04b87729f973f2c2d086e6a76b172c2e782d0a75315bc23353998b9a4cd2546c5490a8a150c54653818dfa29ca4e6c5450a8627329bdc1af0352281a36fc38f0dbe1d1a091c38d0246012c0c253419d061b9a14dc29906ca0a6c9a052938ace11fa0fdc603252607ea9b8c0a7141108a62ea8228a45b0a6491653698a8e15242a28a94a08706cc0d78a26968f2d1c8214dc19b8219ea9a7c5d307dd39662e98e58a64b0d641a782d6a1030dcc1b883751491412e038904780860242791c0a9014a284a160c04324c10aee16082ba9e3f06bc5354f1d9e46411c78f8201041a3c72823cf23041e081478e4f1f9e3e081c8234f239e46412c0fe82091e39412e84081ff1e7d3c8e82a904b04063c8a975c409253f168425f528f80e601d49e752798a8e151467a51bf8b421654373518f837e07148c751b18c2a1c928c7c5af0b3a4e028bdc891276145c60d981a9156945261d09368a1ef151c2a285431a7d42fe16986bf288e45225bfc375237d2d1e5bf837f168d) (q (ReplayFast.packedGroup 6 0x1c9c37380071c0a0d5c1b282d303ba010c0248d7701ce36ca1b3c3570a521c9c1b285370baa1764a238e091c16136c22a8b9117321b6c5af40698bea5522003c00706ce01a4a07871b1d010ffe0f5853106be50846d6413583d614c41af9530800f3a9c3528ed31d1a0d9c03481eb0e5214c41af83650c6e16542ea87090e163b2426e84f305b6387c18780071b3210fca814007800e3b2c3509274800f00c403385c3079607ac2f4862707fe205c40c881b23d64b041268135000e1b3442046379d4e1a94769806906ce18dc02681db02ca1efc6cc49398a0624ba31bce751d1a1b24395872906ae14a41b28537037e0b4c26d8e0703ba0ab4261801300862d842d88d990c06080c72d436780d23a9c35281eb0e520d7c39383650c6e3a3473a8ecf1da617641258e070dce00ec26083671d9216fc126880b248a24e45fd8e5b040649bc6cc84dd2ae92fee39385d90e5255c249cc6370d4a3b3c39385d91d4e0d9c764824b1d1a14ec1ab85290f2e3734243818d08b62e6451588698e3a3f74829436786ce3b5231bc6370b7216d4a848e9106ce3a7231bc1eb0a620d7c31b886110be218c8f5924525b221a474a89392a62369249cc5e317f521a69228ea703d606fc2ec824b127237f474c8dff1c2a10fc6c6805d10d13856922872b0e5224bc2d8860322b639426fec24b0bb2178c0f587290e4e1b9c260824d2aaa000401d83ff1aee137421f850725e918de2f1806903d61ca4298835f0e4e18dc2ec824b1272185c33f95390dce130474e8e110076093440987891bfa54c46d64dfd80ba122249cc24b0bb2178c0348ea703d61ca439393511cfe39b46fe803b0dce1304126880b248a546449c90631c2a137403383feaa33178c1fc81eb06be0d94a8c8e4f07fe081c26e8d892aeb1c340af830ea6a307ac298835f041e08149a895311b094d462ec87290e4e4d446d495718dce13fc831463783d639f4aba820f040a36949a88e6480d33a9c35281eb177218dc7678eed0bc654247098e6500d2217cab895758c2e19fca9c8ef280d3384c73280690bc619e492283ff09ba1c3416d91832ae3081c0b48da48c6f3a9c31b956f9dee503e35a95389bf719fca9c8ef68c6f1a940f586371bf6503c0b38e06a81f55bc7464dfb9c2637ec35a8e6a9c271ca4301940e9bf719fc35a81e1177254242f181eb02ce386493784dd0e1a0b6caba9183040e37ec709955b23d621848d1c1692345384e0b48d8c9bf705a46bb46378d4a07ac39481672ae2178cabc87090e16137427983012aee39446fd8e130212019c31b5579aa72180c73581eb0d4a059cab89577977254e403481eb2426386670c8816aaeb1ef470cd1eb1c3155c67468e072adf042440592452ade180c8ad8e5aaadf1ca4384870b09ba0c049378e5aa347468c30b525b971a2e1436d8b5c9d4f3a9c352956f24b5553e3819330aa6310fca10c15f2a053a9e92d86a50d6a3a9a9add5331d194d4621f9046a4b754e492d53218e4e1d7293ac72b24e9496e3528ea71da9468e6d682071cd53a9e379878f1772548270ccef31d3a556c7084b73809a4d423dfc2470f7d1e3e76a87151de51a9621e86a48d5f080c99046a58d662dcc25544418a620d7c30642e988824d0a0f5c40d03d61e3c3528fe105d23864357952c9c33386420b84131d1138666ca840f1b190ba60f5840d0d4a3f84174878f1b223a1420e8ea11c2f1abc75946a58f1e103470b932f0c46091c3524e1796e61e3a357c58f0d5d2dce442853b0a52550475184868d5f1c9c35748858a7614a424089ab08fd1abe357875c8d4b14ec2948885265e12043528486910b14ec29486530d6612123c7c78f03d60ba4a858d991d4a105c75b935b0f7f03946e6478f83d60ba4206835706620144099878f0832134c27f8ead1e861c34aa7478f86620d5c26984ff1b4a3d0c38685db8e2a36a2198d5311b2210446c642dda4b6365420c8ea083d70ba4021957103d6468c16e8ea500de01b41988e1885bb07ac02880432346075cab8806b00da01bc12382dd082237b406d8dcc85bb0d7c1b28e8d1ca2385c0b482dd1cd907ae1af957100d614c4036819f00de0ba4206836906ca14dc0f585db0fea1efc2e78f830f1e0c6427c827b110a103c6f48e571c363b1c75e488586d20d7c13d8531033e39446f18e171d8e3a4a3fad5731fc11efea8e8b728bb707ac17487bf0b9e176ca8e8ea48f7f0ba475381eb0086103429d852903b6091c2428fe12a3a3a948d68eb283d70ba40f587bf2aea3a923dfd57100da0ba470c806f0663394c1af836505ba05a473742dd8636081416e830f16d507aeab882a306be01ac298806d033e01bc1b281eb0822508418d830f0fea0cc41ab83650f7e385a3fac35706ca39443dfc16511090cc616e820525f22acc3df87f5034e0cc2a10c35706ca05a40b28e6d110b4ba416941ebaae201ac036806f00aa0ba4aba8ded1cb6387ca10825703d605a473a41eb8be20b740f587bf2582064444281651c0d508670f8e5b1bda0d7c298819f0e560d9429b95770d4219d414585fb06720c6476984f91cea137c16f9420aaef387c72d8ded06be14c40cf8ecb04b606445715575881a4d0aab8c043081a0242ab3cea516e73a342078eb685d31034174904b16e50ba617494a1081a559c7468fe12ae255ce29d85291b36) (ReplayFast.packedGroup 6 0x16c44e3845508ae0f7c1b386b11dc50f7e39587270cb62fea01bc5cf03d61cac39487270bf213f432d85d51cbe456c40b91eb0f2e374401b845707be492426085c30dce3b722eac4550d0634d227ec5cf03d61cac39481bf0cfe100422a845717f60d9e4d58dfc8057001c442872b0e4e00ac74685cf06ce3a4432d86a31d390d9e0158e8d000e3a2439583670cfe1a0c93f8e9286cf00ac74685cf000e3a2444281eb0e561ca40df8367080334d468589c70c3216c2015c0071d12092c0158de32a663a6406e8dc30f2e176474a871b1cda05a47098d8d040e3942126c72b0e4e175431b402b849614c40158e6d041e08146c68e5104da39548c080d28057092c0b48d8d040e394403a802b09f9018e03192128497092c2008dc3049a37fc0268007110a3a9a200c24b049a37fc02680071d1222144a08e9108b22e3a126c24b06ae14a4080824d1d2226ac6e1818d28050936003824b1d1222140f58727049a2e345c0864108b22d241238dc2849b092c1268e8d0bc607ac0038e8907f2111420085950bb218d474c86a52a923942352ce951d1a040440a871b208118d6125824d26b51006126824b1d1a100427ed5331d311006125824d1d1a16d40038e890e561ca40df84010b62180c2fd8e5100be3a4a200c00704963a24442893306cf11643cb8dc2849b092c003888503d61cac3948727037e173c5c1824d06ce3a642fa85b1128a24cc31d894286cf06fc0f5824b0b9e0934a0c86fd0df647cc728424d8e561ca430c89370b61092e0038885079607ac39587290e4e06fc125803b06ce16fc20085cf049a11545c08b99126624c492485b1101617742f985f50c322e5c34186351dce1bd43b4424d8802173c1b385bf049600ec003888503d606fc27e953d098209344058813248a1e243528d950886057c7c18e1b108e3b02352c05d011513f6080872b0e5214a4393853709b63afc83184c31c1a2ea449e863b0b6218645d3440186ce092c01d8101000e22140f585290e4e14dc20085d909b613f42f186a51d7e130c5d48b910c7648aa352d30723ae1b3227eceb71d9e11542618b9088030d9c2df824b0076001c44283cb03d61cac3948727037e100427e8eb708aa2e64499893124922e5c31a85b110161a0c2ee86791d961da493285fb1cb63b4c381918289fb10041b38007110a13f422a8687172d13f62f183670b7e092c01d8007110a0f2c0f5872b0e521c9c0df879709fa3724340845b1c123af45cc89331262202c31a85b10ed217ec37a8ec088030d9c2df824b0076001c0f587290e4e19fc35285e30c2e48ac43084c1098647ac98384008d4b19fc1b385bf049600ec003888507f207ac75b8ed508aa2e049248445101e010c43581db045611ec34f8eca89fb16fc2f1861710c247ac9838e091b910d9e1258007110a07ac39587290e4e0d9c75d85d50cb619fc3528eb70bc648ac26084c308031b9c75f43678496001c44281eb06ce100427e80e91032130c5c2893d16e635dc7644b738e561ca439381bf135617546e685b10c32196a27ec007110a0d9c200824b0bc613f422b8d7117221a142618ee52a523b7227ec24b000e22141b384010bc607ac40c84c31722125491544018e521c9ca8d436784960404003888503d614a429b84db0bb22ee41b3840109fa2e0a200c4010f7f1bec5ce44018bb21cac39384010c6f092433144019d92423c004436789821cac39385e3245619fc342865b1dc639dc76c875d0e3213ec978800884971004074840106ce18dc003888503d6092c22a850917011b362f186872421092e1258b73058a175478b82471ba1092e12588190f7e2e4c4d586cc972739dc38d8ec890333b744d58dd68f7f01343df85cf03d61cac3948727037e11545c0893309fa14142d88b930bea186437d875d1ded100631b8007110a07ac0df84011d6e173c92c8ebb1032116c3cb8dc890331cac3948727170224cc28285b11d8a18643ae440186ce092c0038ebf0c6e22140f588191d7610046e481651c29100622d8b810a0a1004762871b078a39c292cc5cf23eb1cac39386a50cb5418e3938b851fbb1b4c5c64e15800e22141fc81eb0e4e1e5c12385cf088a2e345c08641169118de31b8367009a001c4428e151b923a9e12381d71cff046405e4e158c6e001c442836710323aec1258ebf0e4e116c706cb990da62e42704c0372a6d20661258ebf0e561c9c2ea865b16e639c4352871b1d6d1a963518ec48c6f0d9c31b845508ae20643524dfd8d4637626bbc5cf17f71e5c6e84819809a1efe2e7879712823742352c45708aa092c35286cd049626ac73b950f1d911b366df8dd70e363732352c24b000e0fe40f5872716e60b142ea8edd0d4a496a31bc367000e22141fc81eb17022e4431b91f50d4b058c2224637800e22143938b990da60d9c00388850e4e07ac125872b0c6e3b3c2f186a51dba26ac2ea865b1bae19fc6b846a58b72178c343861710c2217c8f592452a0918de73e89330e561ca41af8365037e173c2d885f90bea0c447328eed05be2da21b3c007110a3814366863706ce2e443938b991772496231bc0071c0a1b3444281eb0a5214dc26d85d90d4a18dc70346cd88aa115c70489ab1b651a965c084fd1726423c37d8e0c8c6f1cac39385e30f2e36cc6b8867f0d0e196c7044367800e221470283670e52)))) (q (q (ReplayFast.packedGroup 6 0x15e01b8d8d08aa199c245888506d20d7c3cb95430b2a17646b98da500ae102c03e8d8504f6502a02bc4ef0bb500ee02b824b0086076c1238007037e018c02181db045616d401b84550c8a21b440891f1260e00ec0b28db28497010c01b86830c4e07ac74685bf08aa015c0ed8797045610046e6405780e216541f0403780ae00dc003824b06023a921b5c5dd0be617d42fc8eab1d5e394c31386bb03721da2180c0071c2d0b1639386b51bb5092e02b94a104a200da02bc037000e015c1258e851d2649c434e8e9c8497015c01b82c50e560c041258da10bfa19cc34e8dac8603001c09a8d90858b015c01b82c5000e3aacab195391d650b1602b803706d607ac1628bb92ada3b94180867f2a723ba2180c7270602398c1038d8310c247ac2148fdd22e10c069a283012a99108e103805b03f10b1602b80372ada10a430481eb06be0d9473d820f058a4184a02830f1c422d9c17087b8858b1804a884057806e0b1402b84b70bbe0dac34085b503d61c9c215848923d610a424f820f171a2e2c35a953b0062382421186411692091c6ec449f86d616d40f5853106be39b40188e09084636fc22695430c1912262ef86810b6a07ac43086171b06083c24f8e4e88570dac2da81eb1b1210ac43086170e361c649a88da4885736341b585b503d647ac7048d6f08561e5a162c05702125574ab7410997721824a07878e80af12dc1b586810b6a001c0f58e851b22015c08491eb10c2360c7298e132a9504260f58e091b8a091c98086eb1d5a0b140848e0080af00c42ef86810b6a07ac737820f2422218443191eb25b238242118dc5089a550c6f28057091112de003824b087e010c33381eb06d20d7c82392611ca6379413d825b186d127e302807d0852481a215c4290f850fee93f8eaa87eb3b7438a955d00110daeaa0940f1dc5092e215904a80c754cca9f4037800e3a84a508eb70056001c75094a11d6e0f4c395853b06d614c429481bf0bb249445dc952680573afc38a955d1d81001e0038885049600ac01b80631d6e0fd475f824d07f6127c6e480490dd6076c25b82c51c0a556c405924503d6550c6f4919b1d7a471434f8ec4896f01240ed86eb06ae0d9473f9446893f001c442824b005600dc0318eb707ea3afc12683fb1d76178c1e581eb093e3c5c16292bc893f16e4704881108b63afc29487270a6e381426d84c317de272469f86390d9621021fdc22b0056001c01b80631d6e16e40f58ebb07f63af43138681048e372422d8401a0da38221fdc037000e018c75b824b0e560fe472b8207040a36540b48e7087eb16e40f5872b0bb209343cb8ebb1b92116c704880f10d60fec11586451d7a0fe472b8207040a0fd21fdc5d903b625640218e71041e36521facd95246639c2031c007006e22142e791f50b9e00dc015800703d61cac39481bf1d76018c75e85e90c4e0fd42d885f50bf23b0472b83fb1d4637221fdc1b90b7e0f2c704880b248a1da437b926e87eb00dc0038ebb0056173c44287971b92116c4e34063806e001c03186971d89018e395927e806f1cac01b80630be61a6c3394063806e00ac1fa845508ae0fec1258007110a07ac395824d0d3e0fe47648dd11cbe091c3cb9543040a1bac2ec8df11cee0b1470c806287f7001c44283dd1ba247143cb43f5806e00ac003888507ea0fec1ee8ec924ea396c2df81eb238a456c3cb88171b9a47ac70443fb800e0fd44428d35006e0fd493a8007110a0f7412587270d0e397c77182051bb639da1fac0370d3e0fd401b824b000e221439583f91daa038c1fd95431b76081c1028d6f02d236fa1fdc36906be37746d88205048e378437593fd01790fd633f80370d3e3b54395803707f200ac8f8880b23d6491443083f487f309bc2ff867c87eb07ac3948e6b24de13741fc83f52a410fe601585b90bc607ac8d14067910a093201bc007110a00dc033824d1db1019e1fc80370056092c0f585bf08aa019c6d080312492202c92283fb0d623ba21fdcda11d96178c1078207282239ec73186fb1c263b9a033c02b08aa0fe401b8007110a14ec29885290a6e0fec03380e32431019e765804304960d7c0b4806700d639ec2ca820503b60774731827f02be506a1fdc67f03d61cac39481bf0b9e10021fcc03707f23b2c2e787971baa0fec0738da087f7173c3cb8dd50a7614c4294853707f6037490c43fb88860b021fcc02b006e001c44283dd1db211543438d3480cf092c0b489db1cf608147314037800e00ac442803700ce17541ee8ec90d0a34d400388850056019c2ea83dd0a52115c6e8804907bf091c0eb918b01790f7639587272985019e0038885049a19fc003888500560fe401b81eb0e4e1adc1ee85950f2e019c7648dd108ae47c4685880f088a20a4021849f03b61604141876080cf00ac003888507f207ac2df84551a16270c222804300ce076c40b822b0cee11ea1eec67f0bd200ac003888507f20f2c0f5872b0e5206fc1ef85bf08aa189c68589c3138e11142d885d900ce205c8f5924907ba00ec36881651c15019e31385bf0bd20f2ca82927307f6202c033857310de1da43388701096e0ea432c43df8056001c44283f903d63b241ef8dd108ae47c4685880b088a4914031915b1be2276c72f43df800e221402482472532038c6f843679ba2115c4e340378e561ca40df85cf006e) (ReplayFast.packedGroup 6 0xf4486f8f5d083e443a3fac3d307a2436416391008f87209442747b988062d423c4c64f27211da60b8856723391d1619983c68da31d5c9c8865129e215a41ca86d08e07166c2d686e9024a1b9a380c6d3095a449a37bc6e927551bd636c91988dc715a41ca939124f61b8a2dfc5650b7d1b8e32887728da300843b9469b8d3642b479f46cd8eae1b2e3288c388d770cb430890c28d5f0e540c646a58ac6136a2f9c3830be511866e7863b112e2094230469b9e72106420f90aa8d0f1b4c8c646838eca024a33bc0c70e8919ce19381e3211119c61968d668cb30dec9ba46438e4e05c42b4919c8bff1b4c2ff46378506230231ad0ed08b63f022f9c29706660b4a1efc2970666068e1d6830e8157230c4da80ab129d018e1e883df233a3a6c1e98eb106aa05c41ae81730be6068c0b281671b560f1c20980630c33142c17241a387a23a6c1aa817106c605cc1eb82d31c1e136c19c84c3119e268c0d189068be70f7c8ce83550e860f4474d83d70be6383c26d84c313fa17fe36a897e8be70f4474d83d31d6205c41ae8025002605940ad81271b561424209950287bf0d941ab80070bfa17cc0038e4b07a23a741eb8e1109b60f7a2f9c0071c960f4c759835f07a205940ad81672a5a3a0415595030a0617ca2fec2d702ce0b422f9c5a30b5a1c24aa389808bd30f541eb8ef11de614fa2edc8bd0ece234a2eac5a90b360f541e8847f0902093c32e45cf8e9e170e91785828b7f0f541e8917887ff156c39383d507ae0ffa2dcc0db01be3c0227ecf0d01ca3e32276d1d51b5e48da25bc0b50cb9127e2cd85a30c390ffe0b983fe88f7024478e445788ae006c01080cf13e2004c01080b908f618ec47d81a1118d1226335896888f73f3406d901088af245c0d088dc885727c421589d30c82256a215c63b0c7a2542214c29129bd1006393875e87ff15ec29f43fb876e4fca1fcc52322ad0fd62d1859b0c410f864fe86d913110f7e26182af12fd0f76396875c86d71564371424d89da0932180c5a30b36186a163c41f1ea909461db819a849b168c2d68708849743a42c790fc848316342c3919c83d715b44ef4109938e12444f5405980b204220cac5bb0c2d042601782090115039e3728f4281bb0dfc31e85470e69020693694b480cf18543078ac280c7235c47b404380862ebc3078b888087184430a8d288077156ca7b4007800e01441ab83650076010c21894a6807700ec003951300a20b1c031860300ce4974003940f2a26018c3018ef70212019e003951300c617e4033406380c6001c02882c70102019c06e940f01ce04d60b48dac81cf001c031808100ce00eca8983d901ce54ec30340e7800e014416380630102019c06e940f1cd6020403386a1000e10c40f58207171604246fd40dd80764972040c007086e1e1c3fa4067800e53fc01d8eb71b9a04d40728d9880c7001c01d95130bea018c1288eb680c7001c6cd95130bf61804021940f1cd63ba40dc800708623f8402882c72a261774997822b00c6001c21881eb0e4e2e3410383fe80c711347598ef31dc60f2c2db86270c8a51344334043800e1fd4ab980428077001c2459573000e00ec021c5090f2900ee24587f5000d00de72e82e4800f001c01b860500fa065490040378086001ca50803b006e122c44280e101ce37b4aa18dcc8087010caab8006808700dc0218687000e00ec0f5956123d621846c18063041e399c727406383d600ec02180370d0e55848f588611b0611542458885172e48442ef8e6b0d3e398a021c067006e010c74884571ba200ec245888501c2550c6f84043806e122c4428043049a3a42021c007294200dc245888500c600ec0188037247a202c33c80670086001c01d80811cbe179402d92fd05b61bf4a1580088103001c0df8f3b0bb20fd2021c007007600dc2458885041e093473b8bb907e9001e01b848b110a001c021824d1d51010e0038e8500863a942dc8037091600ec0408445079222140f5872b0e4e1154ab08d1113662e04405820f040e39bc7298bb907f23ab475586270bbe5132021c03b000e3a140188037091622140f581bf0b9e010c75485bf08aa4924407886b048208ac1258eab01ba19fc926424b8d0611ea120c0071d0a00dc0218ea908aa00ec01881eb0b7e492440586790b9e0f243958729037e3b843bb80130b6217d42fc836b1d5e394c75686af058e39ba06ec72b0e5217cc2d889d30d2e3aca021c007294200dc245888507ba1a8c759403b8076001ca508d9104e208ac74285cf006e122c44281eb0e5606fc12687971d5237142df84551c12203c43580430cfe1a0c1fd40438e561ca423d8eab0be61a6c4e985b0807700dc003803b1b22010c0748dc48087010c01b848b110a14a41ef403b806e122c442803b01ba09346ce4067806e122c03340dd83d614c41af842f2841018e1268ec8807707ac01d806301ba090476540dd83d614c41af824b01ba3a4a125c35f06ca092c9a2831702be05a4189424b806e1154245888503d6092c731842f170208140b48e7a849707ac120c53106be037621782410c19018e01d83d30e561ca40df8d991b4217f42d885d900af369438a956a807700dc3138683007636646c685b50bbe115402b8d6f1ae247c4405880f10d6190c06e8d7300c6361413682f680c736341e481b9040a1da46c486cb2ab1)) (q (ReplayFast.packedGroup 6 0x8bc05d8fba86d70674340824d833a09044ad822f03d2004c01083c501763eac1058942833b16a42cd82410cbe07a4198911d0cf60d9c031819d224e1cec8ce83c5216e1c64126800886cf09040f480370eba0d9a0cec71b078a42da05fc01307a200849c8912b017e18d40ce8fc086cf16a42cd865f115d0cc624f8241848200dc4f283d307a20cc41c4875706ce11140b4941310290d9e0f480130b36076c00183310eae103412583d300360084140922701a2110c8849131212a402c1b38e4886630cc4221824b0b52166c33180130042090405f81e9004a006c2d686b705020f1417c850908b61b9c88e91270e3642da198c24107a60f4422286b10026008405f8a7e848300dc4f281e90b360f4c00d801307a21b44198844503b6000c120836785021ac4913835d9ed207fc84a43318026008405d838702ca0612120c56f10dd07a601b87b913c9035e4da894f0c822702031c53101ae122c2948727006e27944f889550ade151c2c1884b11220374a6b89eb0d921ad403140d78a520f441ea80d7090200dc4f283570a620d7c294947d22ae06a4912890081af1c9c2d4859b00260f4401086630176035c74883671d75035e39380d6833b08bc4a840d793e2271c3208954806f16a42cd80370eb61d642c685870b1e035c32e836b085619ec8ce8ebb11a627aa06bc3d3006e163c2c687590eb616a42d1859b00260f442ea865b0c3a035c12092851b82309428589b481af09f400d80250026008417c80370b46166c3ad861d0eb216a42c6858f0baa196c1e2838506d2001c12a80b922ae059400383d307a23c741988445125d00de12580370b1615742ac855b0b52168c2cd80d7006e06742ad85570b3616b437385a305060e1430e83c7075a1c2c45e419d806e15742ac855b0b52166c00d8021077a07a4141827d0cb6067422b41e9849600dc2c5855d0ab2156c2d485a30b36035e33180d70d6e142c31040d78b52166c3318021002602e42158fcd01d244aa01bc0370ea6168c2cd932d0a1607a42bc835d10ce168c2d6870901ae00dc1ff801b00260b9404883d110161fd420b840f082a3d321aeca6d006d0b2620a84211e9107a62c880d7806e1d4c319838907fe1c9c2c2919d06ba0f1c285878705ca05a41e983d1006607a47454037859212dc25380370036004c0484037859212dc06b80210026129405c8585094e006c01b84ed233900de010835f09120a0401b44b78592035c34885910af223344f8890113be46d428389d889130f4c1e8878706610b262d1859b0b5a1404283850b0e121b9c30d80630b0a15ec34a82e481af16a42cd838722ae17fc24480d7096e196a06bc5e90c8615e401283ff0036166c2d6803b05924ef41d681550b461c4c06b45e98b52166c2d683af04fa4ef432e82c9007512261c391571dbe166c00985ad004217a42ff89eb00360084068885d0912008400d80d1049625a448080c7202917a61d7827d277a02ec16485e906d517fe14185fe81af219c00d85a323fa008406b824b22a6411480c8ec7215117fe0b885ff233a3b7c0098021017615e4368838722ae168c1ea85ad1b1e18dc1de83ad0e261c0c45e463782ce4ef22ffcedf0026008429882830b22129405d424b8b52168ca0a8637049516fe8d993b0849716fc4f2824b0a02141c54490290d421a5c3fb85ff136227f4500869d131117fe2ff86a1849616fc4f28a890a16141c2808993137625d44de869d8df615cc64045ff8b7e2794283824b151240a42ae86970bfe17a62c2806380c617a234bc24b0b7e27942ae8171282a0f4c1e8869704820d5c198816522ad17fe2df89e50a0e092c544902907a60f442ff90fd226a103c88c469587a2211c42081691179092ea0a824b0b7e2794252869506d5092ea0a869d0496267222dc0130b36076c00183d10d422214117895108b6423410090e2910b3e941008fb68d4324cc4a286411241092e2df89e5049606b4463850b091e230a125c5bf13ca166c2d683d112220ffc0d688c70a0e142ca5486e7119e230c1ed824a8ccf15cc3698325268d16fe0d986a10b7e06bc46045bf8b7e0f5e1eb811b10a21c0a2dfc5bf139a1a84442856f0cce160a45dc1af117522de4e3848d137122162df87b98926271a3a8d52b059d1a96876910908263da2333c667109245743a8839f13391a86a0a869d8b52168c31b467d8b46006c99585ad0e160f4c1e8914521fa44648aa90a720f61044433820112710f5e1e883d702361a9231bc2810cf916fea0a83d507a216fc31b8695252518de35094148b7f505431b85bf0d3a1ee231bc1af0b52168c31b88d7110a51f433e81b304fa230231bc8e10a8e50542b7891d126218dc3198653116e0dfc9af8734926350542c085a90b46128c40a867d076e4fcc2864637a82a0f44241947d036618da48ec3d507a2122c46b929311ef06bc46648d78d2a5052469c495138d22f645e88d3228e1c5c86448d38e2a1c6c86b48bda1aa455438c914487c317fc1f048af885644aa442c3d507a253f2437c9211266119c4a2486d83522472414c1e91051219e37e898e908f0f4c1e890ed221210448924841a7a24eca414ce8b28490cc6198950a903316a42cd83d507a251f424084830aca197240ac1af035222ba409c5490a86233a3fac3d307a21fd49ed8411101f10647a5480b87a6) (q (ReplayFast.packedGroup 6 0x1ebc33c810d2652388c03984f31bf21c4c12d85fb1dd10f5e393862525864d742608e9d2aaa3b521eace6b00aa3a040038e4b00d236b4104802f24fa1ef43e087b110364d2477983d700f63acc1ea915a87af3a040038e4b00d236b4104802f1cd6015493e87bd0f624d2477987c125b20b7c1b4835f1c4601641ea8eb300ee37e40708ec52ada55a477443d5a58654b21e9c0070e520d5c39383650b961d44a4943d196b20c945ad4331a55a135c167406d800e392c39382a305560aa47798f2d1c2101a61e88e6b00d23a04298835f06ca0cc4035806d1bf2388c187819f26a50cc60348e81000e392c1ab852906ca4b24198809087a301a474080071c960d5c294836528e64b3c198cdd900823844167818d055205ec512406980d23a040038e4b06d214ec1ab852906ca0dac9bc81fd1c220b3c73582a928e601bc30f8dd9086a3b8c12a848729f63a72034c00707a201a49bc8ed52a42004c762872b0e520f4c73581c128e64afc30185b11bb20cc477485d30bbe1a146b88e9c87a7001c72585bb062e3acc02f8ee90bf65522034c3d11d02001c72583d51cd607f47358e8107a63acc1eb80691ded0f5e1af83650de60c4492043d5a8e6187c19843d39d020d7c1b28857062e388c1898ef705c22d9a1e8cec51d02001c725853b06be14a41b283d11cd607f41e983d51d3a103c7598857062e38ec71183131dee3b8c23f82e108aa2da21eacec507a20f4c74080071c9639ac0fe85cd1d02001c725835706be0d942f692e902be3e0c167902d1c460c4c77b82e116b10f4e76a84151d660c5ca9043d19d8a0d7c1b2947307a23b5420a8eb302be50121e8cdd91d8a001c72583690a760d5c294861f1dc60954242822f08b22fb21b5c0071c960dac740820903fa36b47358041259d0dae00980071c961cac39481631b5a08340ff8ed51cd607043c985f90b6217341b3d3431d3a14c41af8ec5083a540a198cee31d8a001c72583690a760d5c29484851bb2095422c822f17c10c061b08353059d092e33085d3090107ae0e482348027168c2d681eb02e20f5c12585010aba2a248148709002649b42bd83ff10ce46741f08eec802707ac1eb89d9049614044ef83010aee004c12581eb15121bec640897a8603092c0f58a890a020f5c0098907121a1a7447742f98df63202126c6d32299092e4f281b3002507ae47b89e50a02277c47b89e5119a004c1cf850726e62284448891113b20ffc8a789f0821320bc41140378da615349ca4021814608d200dc4970b86344a009c99d006e279400d81a907e60424291918b20520084a0f803703d640a401083850b46166c00983e10eba0b2c30e81dd0cf90426010827d016a0fcc0f580370c861c0c08483b103361d740b090cc821307ac2d4859b0cb600dc4f2810910da241c47d89170c761c020cec3ad033907de199922083d315bc689401b804209f412585a3003607dc0f486f30f220be4433424b806e279412588150b4616b43c887088497008401b89e504fa22ec01b89e503d6168c2cd861d049a092c30883008497092c335913e849b07ac01b89e5035e23720f5c2830041076e2e1939a833b0ccc3cc40259e1607fc106909c8043168c00d819d004209340fb4021833a1e442d185ad00421c2417c4021833a1e442d180130b36076c012803713ca006c01081eb07e60c04284862108f50c060d788b283d727940f5848b0a1a10fc21e8f1d125224f413cd39b006348bc9dc402186720094009859b03b6168c2d6819d0f221c4c4338301066240a401b89e503d6122c1e9816902ce05842868279081a00841f088511026160c424915d035e176a010c3d300360f440108f7d21f6445c83c90a5006207fc44f43318042006c06880370a120a04257430182c249da17cc33702820c52126c5a30036534c995419d8026166c0ed8025091600dc4f281e907e60674381824107c221b42a3824d29ae226441982f90ae2160a17cc9070ade4ee2126c1a911cd090619c936a83d300dc40a89e4833b0fcc1c38025002600848e98569112602ec23c90290e8d03762a380d7a6be474205fc56f187902ae2a38063a6be0372012c0ab004a168c2cd83d307a2018c40c8567070e455c0b280be80c700dc4f283d1004a018ca3e83d50902148c010881507620a0472e4063815600dc4f2802529e2018c2b383870ed214248c5915712f6276408081a90a8627c448093a30afa12d44ef40bf8c3a1112055c9b90156035c18080bf0fe9035e01280ab1032059498640bf806e279424b89ea815702fc4dc802500260f4401080b7090600dc4f2801b0026126404880aa817f00944dc83d507a24a4c1c38567006e27948ab8165093202ae1e983d10fea1a8c3524025806e279405f88b7017e168c2cd8621017e16a42cd80250036004c01080d70cc6197c14086d1128202ec04882f900061fd449780ab1109035e06b80bf07a60f4488190e5223a10444da894f0026008405d92a881af07a405f824b0c66035c126819d0036004c120424d8eae1ada06bc1e9017e006c00980d7048302443fa41e9817e0fd20cec94f136a18fc4df40bf8b36004c0f480bf03b6000a05fc5a90b36090432f81e906ce02fc19881e9033a09344aa8013004208bc05d8fb6849b067419885a90b36090432f81e90496004c010836b078a0934952820b1242) (ReplayFast.packedGroup 6 0x391a0cfc05b000e50ac38684dd24de38c40cac02f011500162f28727000a185a0a8c07b00ae000409a86fd00c1052e0758e56826b001c103820d1c5101860008057005600f403d8135000e1c9c0308e411cc60f142f2805b25fa19e43af885f0cfe0652030c00100ae00ac01e80070e4e177c0a5805b25fa018433c800310be0f143428d830ebe1aac71e414b80f6395c075800080c3177c97e867910be1c9c0ca80058cfe376a000c013033e015c015803d00f604d418d80071b2a36146d08d7f1ad60f140dc85e50d0a16ec100819500be218442f8d9123d61ec433c80611ae601dc0e780a3012e07c4002800100ca07444228d7b06ee08ac27b8da903f2079412c824b04ae4a6c14481510d5610246ce85a5130a052c0258d8c849732cc3a4866d07764cc440086bd05f907e61bb800503720b9c148954f0c52189c99d41f1800e35fc10085e5032a21843d881cf00ee16ec93181f8839f001c6bf872b0a7614a43938d6f006a073c4228d9d04561aac125865c833f00ac0cf406184b601840fc419f8a620d7c0ae950280af01a402b402b80d200ac02bceb702d203ac6cc402b82d200ac0a980570842106c6c64057aaa23652015c2dd00ae108401541538e521c9c2eb9534826b0f1434f840081e3001c2dd85b71c8901ee078867f00f600f2078c03d00d20f14078831b026a1eec2204135807a001c1b4853b06ae14a43938d1b1a3233a435585ef17d60e7c2428be30776342c8bd880281e303c4900810daa3a559a078d201012a0114967409585ba3adc6cc84171d4901ee1e2840080db0744260809480d346b401e4059989219ac6a8403d80f600f40348ed500b2001c725806d1b5a07fc735879306cd01ee01e80691daa01640038e4b267e17e473581ff026900f65c180691daa00f4759805900f617d4078407b970601a476a803d1d6614c429b807b09f2057c6d68417021901ee02c803d1d6601a476a8b8300f63bdc0a9835f06ca1bf45b783190bf203c699f80f082a7058402c40f182d254b203dc0691daa1374aa387290bea1c22034c06900da36b2034c05900f6384c7358069007a3acc2f180071c9614c41af802f083255242ca85fb1dd203c4a0884dd0e1a0c0ca8140f1800e392c3958727102e206c3d88863108a0654115867f0d021974771407b80d200f475985310a6e3bdc0368dad083201ec71184f909be2e1a03dc03d1d6601b46d684191dee01a403d8e6b01e20b6caa240f1807a3acc20c80071c9600bc2f185bb01e2551437f81532822491c91f4153845618243c78419000e392c01785e30b760f2c0db87270dfe1be4a08881710361ec4998886303a218e40ca82a31dc619fc8fb40f18e4e1bf4665407b807a3acc02c82ff08321bf45b3406d82d20162034c059000e392c1068134807b001c725803d00da3b54100806880db00f41b58e112aba3bdc0038e4b06ae0d7c29483650a6e17dc96a8ef305ae0abc99f8e9d09b6130c42b86fd2aca31a201ec03d00da109c76a406d807a557477b860900f601b476284211b5a4ba43c7406d807a001c72585bb00da384407887b310d6557477b956d1dd2067c23b81531bb1067e304888d0f1d054e0038e4b0b76113423a8ee3045e1912036c0071c9616ec01e853b0a52207426a85d320d63b8c226806d1bb2121411781cf0f6621ac322956d1dd101b601e84d520d620742ca807b08ee3b14210806c81e3001c72580390e521c9c0e880f105464aac779407b80b214c41af81612a0500f603d803d02a641a471141538a620d7c0949502807b3b1403d8e9d2aba3bdc395872702a6376401e8b8108aa3b8c12786631c76067a01ec07b02a637640038e4b1d3a171c01e955d1dee1cac29d85290e4e113423f824f1c763b542f093370e2a19fc4448ef2833f17443c741539d8a3a7429d85290146120499c407b9d3a016403d8ed5083e04d203dce9d00f636b420e810d8f0e3b1203dc5f71d3a001c72583570a520d9429b816525aa384416b8ef309b60f92036c4071b5901a69008e6a80b30164740806926ba3bdc38b83d31de501a674080070e520d5c39383651daa1c6ca908ef30e1618942ca833080b3043402c8eb30f6e01a476a84ef2a4101a608680591d66181403d835f06ca48a4a4b831280b3004c08681c10e561ca402c8ed50bf20f5c2d840599d02001c72580691b5a082401784190b76054c71180590f0a1ec403681d082a704341869520821b0b6c74080071c9601a46d68209005e0d7c1b28e6b06220c3c27b8eb323061ef43d893491de601b427981d1211e16ec76a407b9d02001c72580691b5a0824017835f06ca043416d83d5033e39ac187815300f63acc8c187bd0f624d24779908f00da522c76a419f821a3a040038e4b00d236b4104872b0e5214c41af807500fa01e40f881ed1bf2067c7598e2707ae3b5420c8b53018e2ada1ebce81000e392c0348dad04120d5c1b285cb0b9a4ed4779952d05562d721eac35f06ca0c4403c8312821b3a040038e4b00d236b410485310a6e043403e80791d66388c1ea8ef709f20b8426f8b6e87ab1ca49b3410d87aa3bdc086942b1d6504361ea8ef71cd63a040038e4b00d236b4104872b0be20f5c3e0810d2652095c71180731bf2096ca8a8ee887af39ac2f883d51dee3a040038e4b00d236b4104802f0e5220441eb8ef32692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1594a7444738aee1f520c1c473030512de0038e3c893f001c7224497800e3902244c0071c9512161be877484c70e84131439d86b20e7217ac3a105e911ee1c493d485370d8c14d447986ee531a19fc011290d0a9619f82a48577001c15d445b853a04ec95344598e4e531222bc5ab0b4a4a1a22ac5ab0b4a19d42ce81c10b5e06fc385861d08aa1bf483e90a90402451a22ac9630cd64fa221ac923124e19ac21a4441864a40aa21ac70b22950ffe220843486530ffc1948998888326b424e83b708810ffe1ff81b313c10da618e829129a10ca61ff801f06d20ca422b845511a9115e3ab94f1071215a43658e8e86530ffc1b48457062e11641d783970ad20e242ce85af035223a4489856f0cd612740c48893239a18cc1944459877e024a22bc36907fe23541b48455835e06a4455444192ca02fc4d643298dda1d1a191c32912e20c8c4b743ff803e156c220839507fe4d843aa927b0ee50ffe22b83b908820e5418b845507fe0edca0f828887ff115c1ff83b905150ffe22083170766115c2208a89072a062422c83ff034e240a22cc1a711d50ffe22b844115120ffc1ca84550ab61d1c31988510202474c05186d9034e4eb4a0f88e488af115c3ac899888af11041ca87f708ab16742d78a891a39110622088fd088f0684464444188560da60b9872706d110d621a88f30366243a21ac1a9034e269a219c8b90cd62362215c4051331101e344916c87eb0ce41fa4405835a2322200c32b12f90ffe195832512dd0fd60e281bf059e04848c743e58252138a1f0c5690d5d0f5e2a394d687ab18f49b643d3899e11c21d1c6d511d50dae36a8976861b128c71b4303861a1b54181436987620da2198c1c1037e0cc21b4c38923550d9e44b889b0fa2201ca44834707750416094810486cb18f447243578b7213f2198cf1d12490ca618f832913150c66a59827a862f05c4393839523550c4e47e80c712cd0c46008801f016e4b3405d430f92921b544ae430d930e1b644fc43038da625f217fc91f014a22c2179c4ad095e10cc24340b9802a002c05c42e7825a0c8437f83a323090b8614b833505a50b7e22f851d098d0b761db91a0844f089c22342c5816a0a22009c3b700250aa636c939484b74acc8f293b884570e1c2ae86990456455a125c6d9099108ae98a81f110b9004e2bd91a10026066a0fdc5f50d8e01120fcc08f011a009a0f8c097008e004a0f2c55b0af60e548ab869927fe46840cd80970025073e03b920883733c3ca52419f890617040014195809639641fb85d70e8d060e316809b0895004e009818282f7004c36f415380263c820a8c0130975053e0098fd28297004c75a413580261a4a086c013029d022e00991f880c3004c323405d80264a0202dc0130e95011600985b0804f004c013402f8bca016c104802f008a4bf404585bb1fca1e12022c05b041200bc965403d900a0eea002c75d0125000601e8001000a011402e940f00c2547c030835f06ca0c3ca15810d02a604d4760841b1d3104d609a841b2a4904d60a99522821b01841af8365061e50aca86406996e206a4559406186ca0b74304810d25d20d7c0af830f2a1a1ca4385870d0b2a13fc929405d80020014022805d0a620d7ca81806102b614a41ab806880c30d7c298950305ca001c1ab872706ca056c2838081059e1994a8640458002052c09a8045000a0544030955f2a190546003836506ae0b3c394853106be1c9c374859522b2540a0a5c135008a000400383570a620d7c393836502960b4426b91bf02a201d430641518a6247f48c082e4829700040028045026a1c9c796853106be0b949e081fb2a1904d6022803d000200149008135281e0b7209ac35f06ca01bc0af806c808b00f40029201038218241b4853b06ca14dc136940f026a01bca39816508820284022810c826b0b7422040458026057c022931281e312d404ac54d274501ee02283f080db4c5c18981f280d3455c514405d800e01a402e8e2c80d3001c10582051c510186298835f2a05017610582011c9d015e0038e7d1c8a07f473240418082015c5de863b1785015e320863d1925010664a8bc50c7e32c2002c069000900ae593837f159900160038e39000239d401e835f06ca00ac6cc8209000a396c02b804100ba3b4c18882df16d50176394835f06ca13dc300830f0e15015e0008e750056001c71c8d9904122e0a002c53106be015ca818d9900ae01040028e8d083a503c75b400586be0d940028eb701c237b4179826d1cd1015e02b84f10f6d015e0038e391b3200bc73a82090e4e3a9402e804101161e148f587b126923b3c02b8e8d0b8e01b498d4057800e1ca41ab872706ca4d542eb82cf0dd10106a0780948057057c01e8001281e3adc0038e391cea14ec1ab852906ca00ac3558ec900ae49840208045007e0b3c70391571d1a11fc6e682a902f6115452e40579d6e038c6f6402b800200f4a07853106be066ca81802b1d1a011470f80071c7239d41ab836502ca0b3c70382a924c237b40c88af48057387c75b80071c7239d41ab835f06ca0f64086831702ca3b4c18982cf1c0e0b84154849b18dd001606f80e51bda373416c85950809000601e82c5007a001c02b80010b7616d40788d871c790006000803d00f600ac02b813500c2052c02d82db000e0544002885f10c6491496c819f032a) (ReplayFast.packedGroup 6 0x177c0be847d07e6122448245538912246a0bec47d02fa14044688489115911f60be85a50bbd05fe468822b121505f62d8899b02fa17a40b6817f080110ae307871c82ff0f2c23a88fe82fb17a437d855302da4c54094842b0aaa0ec498a83c9010205fc0be850702b627ec4e58f97203e11f43a9455382da154c2f48401879e0f2c1e68573080110ae2b9842a8bd314044ee45e58a96042622f8109098d178e25285908bc30dac446873e8bb70f241e783cd0aa2176a2efc5b11335176e31d87fc8bab05b4465442b879e0f2c21545bd809645f22dcc0010a7d16de24d89b680270e443d180ad22ae02c400945b587920f3c95986db24ad16c628085ad13b916be98784c68a3b14741f845ad873e16ae1e783cb0df64dcc2b9883c885710ac41c84e28b53225c41284648b4f15541e483cf229e1b4c92b45a58456232a2cec8db050622d229dc57b0aba1642298c837105514463ac838907624c540b083c6899726849d788be896f15444e2445782de27d42bb8456893f0f241e786d30a9a495c2de447588ea101224bc16f0aea0f3c1e583cd08031fe420044578a9a115a244c575079e0f2c37d84e108eb477c45190ca88af0f241e783cd0da6427c290440190721002223c4cb0a22133221ad0c91ee6080c84e443387424f12215c3cd079e1fe2202c5110a1e100637d84e087ff192402243f58d1a46f48b643bf960206a465e43a38ab61d1a1b5c475269d0d962a3921727350cc61ca93ce86533dec867820321450c4e1c8818a83e30d648d74011802207c20fcc01103f1004e008801284570044115417b802205ea0a9c01102a505460088150829f00440a7410d80220432045c011011501860088060826b004409a405b8022016a022c0110089009e008802680cb0194988430da6661d0a181c1c90f050bfe291819a849b15949f041c3875245d20e0c52d09b506fe9b281bf212e07fc7b541bf841a080479940cd8d621a9c9c8405f843250ca02bd3b31082449420f8f68804b3ca4845905d03fe3d1a011c1fd2139007e864908b0402417200cc0251e164144103907280230ca42ce81c10b5e007c0e18023050600641e286b107860efc34f86ab0d6a00440b891ab0a5214ec0008e8f081a0c348c786ef060639f47678ebf093e399402b8ee5005e16ec02f8da5085e3ab200cc0cd00230ca40e18023003216bc2ce8935050600440df801f016e111c48c88e51156029412688eb074607243748f9c849b008c19482fe819b070c01180190b5e16742d582810b4a033449a8283037e0e1c126894711d206a44b68a8905960c4c4b0870b12c6072437e8fe8849b006447e8023038600642d7859d0b560a042d280cd126a031c1c38171038206fc7f88feb1bf207f48d583bd1fed006601181c305020ec40b98019003e034472e91a10a6246ac1c389e1035e2322011c365004627820fdc32f0d0d008e1268023151210aa011c9990a02008c198850703f50cc618c81a712110c662de888f22ba4e7a188d1292195008e1948507060649b4280802312e2262c4d2830f864215cc9a34023804610120fdc99f08020dd41884023a4da15ec0b9859d0b5e0ca437481c30382004401181bf0aba141c285850100024cd425f853f061e1644358831922ae0d3c0cd918902be3c740fd892d060642bc862841b21750c660e081bf02b6059c0b2819b1e3a0e5c0fd892b127619641984311933e40ac4f9430f80220064011801f094a35f217fc38307e9070e4f381c3049b0ca44f641c38652070c3af81c308560ca40e182ff0b5616740b88391016a196c12680930366024c4ca863b1dc60ffc8d5424d8b3a16ac32d8a89049a15748ab859d0b5e1ba4187863b12ee0dac195816721a90c3e2ce85af0dd245340c48302849b16742d789950c7609340928434849b16742d7899f0dce093217fc1c306520a2417f831908660c3c4a5863d0b3a16ac32e85af062210d637b8970861f10d431e83110b3a16bc4a486e9061e0cac86a81a711ca0edc22ac57b231110d62ce85ab0cba16bc18886e9229a141c18144338632070c04983658366266218cc1c306521d7a17fc42b0387070c1c2838707860f0419485ab0b3a1974008801f016e07040df82ff08aa41da17fc91f05fe18f47e641c3886a0d948d585310632070c00f8e5d11d2238c24b83c509110d962d7859d0b560c642d28173019a070c21a8365078a0c4c6fb436582e6238c24b88e88633070c19485ab0b3a09f432e831902e60d9433d4319865216742d5827d0cba10d40e091ab063224d421984558c7a254a219c4b71cbe07f473b4319865216742d5827d0cba0f142448ee30c7a247a0e1c433086a063c00c801f019e07040e183188867063c21a85ab0b4a16742d780cd12ce16ac2d28675018e068422a91ab02e210cc6f944558cd637d221ac5af0b4a0ebc1d68457077e115421a44898b4a16740e08e6b0912080430e8ed4892f16ac2d281c1037e19d43358497235639e473081fd1c7d125e24b8e7b03fa398a188c38d02320c448dd45a386564632185c5650e8d0c16185830506d90fe61fc819a8b37169c32f451d8016482227ec5470daa220c8e844f7872a514226bc3370e190c8e0808180862f5124425430d8abe0c32163c41b058d07ee1919500838b07140fd41e5862e07920fbc3ad03ed039e1c780e68977)) (q (ReplayFast.packedGroup 6 0x175605a8283097a12b43ae80d500b244c22a7c0ad0a9d174e64c836519a917262b391dd030e4b84057810f02a6132a298c531165509161078f36847708ec122836c8b6f1bf4a9745b58dfa333a2d8c5231d0d16be36d943a8b5b16b405480a7148516b65f880a5151d16ae5738b2110b62b4a2d4c49d252d169e31d863d17e1045e08b80b12a0d169639492228027157400945a3834e2caa2cec49b1a2905f60be86ce820705f4081459382fa164a2b1c17d107d154e0be8770868319ac31d849522ca1a2c1a0833d22d514c60638c488a37053c92f44e385224522263c4931a6112f624e84931a8512de5fb8b9d039232621ebd1b307ad127e37e8b06892f45dc0f24489852e51ba23ec6fd03c642a2232c6d50b45117e14b8f3088bb4fac0f9807924ed101630893df065a4f8a1f4d25f004d0046428801123a50f962b486cc879f45a48d9939a879b224423c43cb8ab2129434843c98bae0fba0bec17d035e11721a4c6fd236d01b61d8833727ee0504165816b06a20a04035806d0c5508e62fa814d85fe1872027c395009e08e40a683e0811b02348e980b3815e02cc01342ff8b96172427b418b83120d3c9f9417f8432070a0bec17d119611740bf89dd0ade06a40c5879127e60d3c0c481b30a8e0f241e689a1093e25cc8dd92f301460bfc24b899685ff124c4cb418b8a8e0f241e681b311ea0fcc482849f11da4bcc8dd88f90146154a027c04f26aa4e2427b417f82fe1174465817d13ba15bc0c5810102360bfc1a4879113350d261e483cf123624142a184c7105a212c2c1849308f90bfe0c5811b020215bc0b7848913ad062e42889ee82ff06cc22e414d9cb213da08ac4bd029a0454906417d91960d240c582ff02fa4ebc202417d82fa27441f4856902fa0f241e683f325c2476c4fb81010796028c418817f104a12542328a030c6614c21e5c17d07920f3c080811b098e27da17fc349138a0d242b6818b07920f34249854523a6028c24b418b83160bfc1e583e50ada12dc1e483cd0366265c249858308ce212c4a688210722349c22f43e587960bfc0c584b702fa27440be89a907ca27dc2b184e30a3619048fd89568a370f241e685a90a35138e0be80a3015206341c88956879705f44f182ff031612dc4e2856d2a0e028c1e483cd0aa50bfe0c584b707920f34080811b02320f2c17f80a308ba15b427189cb0aa7124c24b44e388ba15b425b83c9079e131c416884b0b6a160c24989788797046408d817d0796046c08c84e3020212dc2a981b31341154e2b683c9079e131c416884b0926160a17fc1190236062c17f84e39396127c4bc42ff8232046c0be82ff0797154c4fb42ffa3b6148c08d849305fe06a41a1890485ff0ec4912418b82fa0f241e783cb13aa2814249856d0a8a1674080811b13f6131c0bf882b014602a441b895f09c60e4409481b30352062c4d782ff123516760be8a050b3a541c0d989ae8b3b05f450285450ada124c1e483cf07960f34051845f103e20dc2718129036606a44d78457123510160be840513ee152c4e84553893e260a2a7c15308ad14c63ab9390880b150c2a289ca869310144f785310a8e0d22298c17d140a05f49798983093e27dc1f983e889970edc0a78196893f15342da4405880a132a244c3c9079e0f342a185ae880b0fcc2b3918b10a2040420283490b5612242a183a50752127a202c17d07920f2c4fb89830db20d242028531088d132e0be83e90b5a132c2a18348893f2634482815112d5125e24b858285ff0ec417f44978f86117a23ec8f911ea53c424e891487ef1d8c04943e98b5a26a20cac3950ad206541f0804f07d20fdc2e984f688bb05f44f1445787620bfc97044019c6a160a1f2c17d093e26a20bfc3c9079e0f342f2417d82fa115c2f4417d919605f42ac84970bd215cc20083e50bbd05f624b85e90ae610040bf85df0a9e154c0be88c50aba0f9611585d482fb125c2f485730bbe05f41e483cf08fa05bc22e881f104620dc41783e50aba4b8408084c687cb177c1e783cb115a0f9498a445d82fe177c1e483cd08ba117c31d859c88fb125c2f4857302fe177c1e483cd08fa176c40f845d08be167632080a31dbe16722a9c5df07920f344ea88df1dbe08ac051891b08be05bc23e881e8a9f17a40bf85df00761b243a986330ae605f41e483cf07960f34262882b106220dc23e882509c605bc22e8129262a23e224bc17d0a9a152c200817f0bbe130428583c913de2714465838900761f9411c90ec8803177c0be85010eb210042d884010bbe1d640be8457092e237a22bc17d0a9e0d22200c5df0456154c200817d0982140422b890a8aa705f420084978a9a0d22200c5df0eb214042a989fe82ff177c0be850102fe153c2a684010eb2237c4ff822b0aa510060be817f0a9a27bc0bf817d0a9e232c2ef803b0d920e240bf854102fa152c280850b07920f2c9708101088e20ac41b8401080a273a200d27b0b6e27a20bfc4970bbe1d640be84c10a020d244ff85a708ae05fa1a4c401069216aa24bc48b0b4a16442bd856b0bd2175424b816d0801125e24b88ac8bab177c0be83c9079e0f2c970838702020b2c263882b106e11f4270816f0e0a23c22d2c17d0a02156c2ae85a50b6323442d389fe8b4b15742ea840088fb0f3c1e685730ff505f628085df02fa11f41f989f488fb) (ReplayFast.packedGroup 6 0x93c11e824727f2216436186751c4e1c2417f831500ea01bc2c481a918b219dc5d54589967a2afc5738af90cd61aea2a9c01d092e15a43ac918b01ee09f42a98ca918b22eac59d8ce10aee53722a9c56f03522afc5838ae729ba2be225ec1830afd11662d484bd1ac903de00e8569092e0e241d892e127fe03d407b815b099503de07b8553050d03e68e4825309ed03de24b801d0e4e15a41d892e127fe0e2407a81892316476c0b880ad052a054c07b9277078a507c11e807527f2403c36194ce81ef009c07b80f92706087c22c4553803a15a424b92e107620e24a7887570d9a0cc4298c3c702b249da24bc4970b4633e2263d3811fa1125e2a985d3003a474c26380af092e1d543714497803a174c2988496898f00742e9853103ca131c14445318a62154e67c81ad153114c600e85d3016a474c056941f052a21442bd81730ab61c9c39c8859021e112c91c853f275e12fa261cfbd1f66130c7c944c7a6c22144198815b256912de36c872483cb0edc0f244a18aa61f02232c5430a8a34e2230c0b1004d0fe6308936f29461c7a07ec6c501fa12fa1eac6fd19750d2637e8ce284f306a40d78a1883b71bf45b741d58ade076a0cfc3b7043e0e4418480f50996053c0a9940922cd03d609c810f07f101161e2907a8053124c018401d9aa609e41a48281005209e41a4846501ea011425b8507003a14c40d08ad3157e08cc57c401d875e0e0c19c93ed03aa00743649053112a22643bc877d033e04040d09305167a2afc14b94f5160d00762ac817928a602dc00e8177044a112474184bf08c2128423f94ff05aa04040cf91c307a912862ac8589094216e2230c6331356509c16a889902021df40cf41d583aa1b248f4905311321df40cf81010b1e120c99785d7270d07560ea83d511321df40cf810105aa4cbc2c7848287ab16ac8a78d5c83ab15643199441284e22643be81d5033e040416a932f28b218b4240419f870215540cf41d58ab216241ea419f830206842f4404580521194298838103422c848e38abe805309e407a802907961752014cd5101ea141c07a834904f215ec014850b0b3a119498a84eb04fa00041d7808110ba03240a9817302f209cc134826d0c46181c8c4815f173a3c740e38e9f265e01142638665278e067c2c79151086a1a048a640458ab20e0c9f68e8303aa0db42c78045053618b4241402981ea09e42328349262a21740648153005249b41d78179010212dc05e86611aa205e42d680c304ae0e042d394271f9a002444b83c504e609b42da878b1f5a3f247d38e03092a11840768669083e21c225bc27904fa0d2623280f504f212dc1a483cb0b6d0d2623283490b6d17a60528ad28b6f0684595434981ea11941a48d510a1601642ce887917ed16ae8a7919317fd0d2607a8279096e142c0009315025249b442e83b108ca0e142f485b7098e414c44787eb0b56316c6718cab07520d222dbd26d0af605cc2ac8e5d013e0274a5e853e8b57131c829888f112e45743f5877b0b56308460a85b7237116ae33585ab10aa469c24d8cc68bd315ec2ac885d0a0e0e141d881731cba027c04e829b06d916ae5d18b6f229e46cc42a44b788ca09e425b85d5050606842d545d581ea09e43ad846502f20ec4141850727da02f42d684c70cca3f3a25bc4650baa14c425b849503422c822eac27901ea0ec442e926d0102175462d8ce30dfa4fac5d6832703c642a42f2c3c521111756232838100b24a34698453183422cf225bc38103422b9c9488b2088cb03d413c8465096e2a641f98a8920ea0a0405a84c7020214c46558d5d18122eb41bd92bb22d114c62638bf706fe18f439888950fc632649ef8b9c896f09e423284b7151e14c41408aa48a6309f45218a3106fe471a25bc0f504f21194544828104fa32645fb8d5104662e721fac66b07e9119607a827908ca2a6407a827907e62a243328a8907e6131c0698531202e1d6c06a8059202511961158a9884f333e40d68cf901ea175423284b715320e7c54480b5034e0dd457c8ad306561b5432c83bb1666200c8d487cd0fc2028c13c8782896f15ec1db9167033603240a98187153111962d1839f153249b45448507096e11922eaccf9035a33e407a8a990b462a241cf857b24da1754232854d1a911196263918d08ca0c9463545d5831246a42e4c34f22c112de2a685511a710f56235829a86070cb418140f58ba60ee407a8281000a06bc54c85d3077206bc0d480f5096e0a041ea44b78ba60ee407a8281096d131e36a86d3194112de2e983b901ea17241c383af04fa12b499184c71c5612dc00143d594322afc1f98b330da6151c59e827d093a18441ea8ad28ba7353c0d98cf887d70fac241430987220c222d8c3870b6103d667c8d4f035e2a640d483f30baa03d45738ad316660dfc10c91690b56225c8ee92f30fa2028c57c823104f3072455f40f5835217541f983b104f2159c8ee818725e64b84057866522c2040408781530ad602cc93b806b00ea01dc06185d3093203ac6248bf71a92326410c86d3012a070c78d8f5b01ea19bc43d45d38ba6314412d8c148ba7151c1d485d3066e0c5437985ce84f30e1c1f982790b6346042d893f684f317945f8849304f117961bf85e50c82216c6288d751841179669c83cf199d09e65ff8bcf0ade09e22efc0b323b9176e249863b017d))) (q (q (ReplayFast.packedGroup 6 0xc42343c5730df62fa48cb46858df644da340c55b0eb2164233ec3ab0b7d19de3328fbc8b7f16fc9b9432f865e0eea33ad38f276119be9b9889d293d19a686586fb11461de421546638a960aa232fc5510c760d0406d887484c722943ec88a30fde098a1a9c353044a3a3a32ec54b0de9093e3a9824f1dbd0fe645188a50ef21dec1fc465b8dfe13f232cc8490de6461a32bc0a51791194e199931c821b2b5c0868ad08ac7089431241bd837a158a328c34b05610a9615294c88c974a8c27b46478d920c4a322c31b0df613f2321d15d2679187630e884e8c732c049c688488c5b1d9c31646358ece4cf4525462da67a2b72315c37f079d18a644c81012775189e56b8641168518961d9926a8c3f02a451e461d8ef64dba30dc4910c7e4dba30bd4f30b0518362a288330ffe4f0a302c49303a9180e31f91388c030ea478445ff81524dc22fdc63b0c7e2b622fcc0a7015228e22fac0a701522902219c3a508650d9e1b8836687270e4c328874687c333049d88bc687370dc41cd404d83be013402483e08b7342042dc86f08be30eb43a245ef85fe186a2f6c3ad0b4917a6155901c8b9b07bc2e645d58ca64a522e9c6d91671174629191c08b9b1c1c18a443589263232104c0c7189d008e00180231e7a07fc83f402384123cba00fc01f004608141059050848b10d41228f47040e422a110c0030442082c0fe9090844342d4100907e8047008c83940a1844202822dcc37b06f22a022dbc49919d115de2bb8b0e8b6b14946ef40bf893a02fa2d5c49d09262a4a2d4c543152d05ee2b2817a8b4f124c54545a38a8e15245404577818e30b22b5c499093a34622a9cfe10b9a3c7225ec0c7188d10b6325842d09ed119660c8321181d118e95b8c7f0da631e2150c2a10b424caa122c2450869118624e84931a6911669ed82c7101e436209ec14702790f76056846086b7195c37643138fee13dc328876485c74e6c65b405d86b64f0402e42d7892633b2160c5430a8a2c7a131c6fd04c500c6193914880531604014803104ca09f401880290b02099412ac1af0352282c1418a1d093a07a433588a50ef61a343088a06848705240ce41838b020f72018c03104fa06a40d981830722062405a8029162e2c44586849d021a2c6442891d3112604040518aef0db2150c2c0856f0eca4ee49c8884b0c664f720c1c27f006104f609e8026821b12442a286d30c76492c44a8897113220bc41288330b06146428b8463277e35e2038c6d900df4e6c37e8321222500c60868031272e04940d480b5072200a42c084dd2316224c08c8339245a46ec2928523015a140c01382e5028e12640b5806f00e213e485f835927da0a0c12391ad0962019c0019101212240ec85a902103fa508a018c1a9021a02d401483f303060f940188ae1163e2c942b7855303d100c61f981a9092600c459b8ae50cd607a4452877b0d1a184455e4031892606a4597824315b615bc01881e884871514249885102021b642b793b9109620b426683db0317140c1724183816a04341f990f7035200a40c18aeb164e124c2b78583109245740f482831685060e08683f3035202d4014818315e62c7c2b7825b093a0a0c5924183805206a408683f3092615bc594825b15e90436014802d835206cc587402982e615f49fd8243072202d401483b7043e459c0cd80c9002204340589397030a0c4c026852904aa0db413f8c110059045628b809480531e4401440a1815a0284293831280534fd49f983590286090c1c881b3022a0b0408a93f527f64fac061818b0afa160416b80290ec2474c3588247253a01ac78e8b78805302d40c18028822b4fcc1ac830927ea050c0c5839127f615f408a40298cca15bc0148cb519723184660849304b500a62b782e3273631d40148c7885af02d43b281830cca0b5c22c82e3a56e0b8a22ccc19197e32d41a08cc085af31d463e8c7f0682303a08ac33b022a224c8c5811923761494056802700ee13e4312824705ad0b0608c816b059e140c160418382e615a48e993910fee060c32b921a84870fec12144338dfa4a249cd42bf835e094e0d98a7a84871e449fa80c320864fec0d981af14d6293437e939b064e228c45287ef0fb245241a5843281f3125c00e87591a9e03dc0d78a9881ef007424b83890e4e05c42b483f32316476c42880f718721fdc16582530ba20afc9fc86ed0d7e03e414094f10d9a090c19881f506da0ef435686a702ca3c740ed81b881f3007407b84970712214407c8167190903e600e829501ef007424b8851021e15a48ed918b07e603dc0b887270eb215dc19b85a301f202cc11ec1452742393414f8709097e4fe425e84f681f3007424b838901ee0fcc2b4918b23b61d643ab823d0aee0eb419b93ff01f221440878101014605c43938e8f08b2026404d85a5097e14fc2b584651aca32a45d58c071ab6350419681c90db218fc82b873920b111960d48465167a2afc5698af916662c842c1832d0db218fc9d3884a8b47125c00e823d0b131d5c1434577803a125c3ab87590ad2462c1f980f70b1235946548bab167633846ad83210c2215dc7f1459d9d1e02641b6859b857e00b427b85990b3516262b781a9167a52e45998553893a00c211ec01d092e1d5c3ac8851021e4ffc2b491db23160fcc07b81710e4e02b40138553075a0cdc13e8145283e) (ReplayFast.packedGroup 6 0x1814509402b835253e401581ef01ce16c20f7c1af142d00ae1438727067206a4a7c802b04f212d42b7838326f6321430e85b110020a5c318833f0d3a516c0b5930503de04a41f581f70cb2160a015c1a9054600ac2d88339070618c419f814909e64b8a2d8c1af093a16c2400c1af1425066619c838305461ffc1d8801127e6504c14080f90ada12240cc88a7106616a42c14199835e06623ffc1a9159d1ff68f184e4862f0dfc18b85828ff7220ca6b47f58fea4ee234cc3390d31158e19c83830502158c642461d8c7e124430e85828feb53cc34747878b521e1c54e463186720e0c14b833f28d517fe2ff8f2315990f5e5eb83d705c5158ea328760867f0a5ca0b85630d2d09be0d78a3083df0e3c393829703de09bc90582670c620cfa2b1c1770ac5031694985d101891fce8dd92f328ce51fc0aa47e589a61f92388d167044a1c422d3c1af0b4d1a16386868487d7122c1f5856a8caf029c32b47eba9e203020bdc5950b2e05ea1f4c26d03da0fa23f2d32f09aa0b523ead32f08fd1f060cb819b255e479a3d7d1e7009617423a8c07926551d2689b903f09be4422316c56d093a170c97f45f1a37e4c2c0ce4529870617c2086d15d0c5900ae294823b002200ac08681a9002200a4567823b00221d2442d8b308e930e0c4498757059606bc302c5450c0a283a315d15d0e9104360d48029021a06bc315410d87e6224c01483831662216c086462b941228741d48750805706a4294823b002200aa1e7cacf160a18ac594402b80520ce41c187af159a06bc10c8a1311260fcc08c91bb164e00ac58f80a322d2225c3e88231038e0f3c98e8b028f5f4bcc3c24799835e287a3c2c1af14291dd63358b2e8a5306a40d985288b630754507452980222c3a203c21927890d762a38549143d09263358406847700440d48ae28357462c294811902e20ce41c183ad052e08ec98e41a5985a06ac571417f82fe06bc505417f834a29420b1c5c30ecd00460d980111826058c0d7878514a1058e0b18c2b092615140bf81d518320cd405881af149905fe0d787751499058e0d792f314a10566335817e802309240ac801102c60d741d4856f0df61d3c45281af0ef6299c512849d27c9058e01481af14c500460ac81b3049200a41ae8c7701420ec41c280f501ee02d48fd80d50b0212b40b191d307ba01dc03a88510f2600440ca82950f32327433590e7207a3d948499105078a091c20990b9004648c21aec159049206cc1418c7682c702d48fd8435193e32341a18c968143045c050815324ed02ae2b68a3b14ce29a424e80aa82b30a1c0ac82490f5d057635a86b1044105663e083b1070e057442887570dc6474ca09801502b24e0a0aec7c107e609243ea85b102ba124c64a8bbd18ca18ac647415d8b620e1c3f58e2b0fca11740ae83c506b905760ae816308ad0d7600c835d0d66000a3f5c38729ce1ad43588e2b0fca117411047e5968a2d9442d8b5e8fab1f043c880f707e609242b392e10202327c3e18c9686bb0064359835c8f870ea401b47c184921ee60d98c768f671b4c53047af835e297a3ccc49d19391e4e0ab878fa69649da122c0251dc209123c3ca4101562a7a2e7c6130d1916a60d7873a88bf06bc54b43d58df60f52124c1b3035e173c3c283b127da1e4407c83390b02117c141875d0b521b94a3c824925b516a699e88a7106615b439d85a888bf0ec49f6858908bd16a62d4858288bf1e141d893ed0f2203e419c845f0c6a2284453889110661e1c284856d0e4a2a0c2a384990b051e1e5208725287e2a5a3c2c3b12316148c8c845cf94f6224c97992790ade0ea43ba8029092e0b5c37d85ce8eeb04646cb85232302224c979877523751e0e07580e31f024b5c80c47758ade49e416b872b27ea125c2c1884910964574448876707c30f8465a47738d924e523b8c1e915391da605a82868ea315bc335863f27b11d2e05a8bbe8e9321244398583234e5302362c3b50d890d2637d83488e8b1274626473f8dfe2dfa39dc49d15391cc62a485a881830e3c372948f01811cae43f92988e4b06bc54f41998ece28f2058c1192376365c05880ad0a46054c0cc949102d51c7e979943123750bf6148837710060bf43f094b68e270b9c3f994be8e170a441d0949885fb200440182fd1122517a383d2b30db6041c8e54703865a3f6a09dc13b295507fe0ff8f2720e2081c82740ff86a203fa380c00f0016055237cc59503b107fe0ff8201041a3cd20ffd09903fe3dba102c6f9040a082c0fe9096840b41bc102904c8df3430482b820121051bde37b86f9040a083c79946f9a12e080c7b546f7a1823d0410390828d8f1b1c56a46ef95aa1b1c57d46df9e3a1b7a374ca8521a91b9e25a883b09c900c61488030853b4e9425b4113853a044c9bb40318ede1fb401846df8d362e22368cb6305222dc2367c3ab0cc51b2e3358c4a8d8f072456046c5866a117a0bdc65502f501361ca8569104e013235fc4e5246a40da35dc6fb22264cf235bd3f9261513ce279816a8d5f467c9ef46a183922dc2326c7e110060e6a2c9c3b51e610a4e32686ec82fb0cd434c41038206164c0be82930565098e335826310a91a7e1cf88428d3b1ce4a204699852e51b234bc111023a009a34ac56923164ebc9c893d30fed1a4e2b986fb232e478c8b4468b875600da344c6d506f6)) (q (ReplayFast.packedGroup 6 0x45749b980f6815f01bc0c3824b012a474c05781530531039e5fa8cf7188e039c66942998ade06cc5fa8cf7188e0864a7892771a96030c8b9424b812a01bc012836f0ade092c87b8c970532035c14fc4931a5d0a6604a806f004a3534125c36f076e05cc39388510ad205441ca810f1d1e089407fc36d201e0da204ac06f012a03fc008824b053203dc3c893fb053e4acc447915d03660b8a14fc1b319fd0a66008829909260c7461f42998ade150c2c1825b1092190c627424b80de025419893f501ee4fdc428810101fe004422f8493187e0a6466640ff812a01bc1fd80f701fe092c15384931a6e2e3c37d829e854f15bc2a1858304b621343bc86fb17421b641968720849715bc2a18025086a160c424884b22ba22449b9833d22d2327a07fc06f10a24ffc0ad80fe812b092c04a879127f600940d9846307ae33fa04ac24b00de0dbc00885670a8603dc25a82a725c2040404a8481189d0a9e1cd80250cca16043b08463185a119c77783a9267a1aec1538bd729922282125c06f06de00440c3856f0a86009442891d3072a040408780af0166054c1f580f70afa1e449fa93fb00ee092c36c82892872526c27c8503096616dc20084c8849701bc1f580f710a2043c8e980b327ea01dc9fd87910afa061c057815302020e541b780110ade150c012824b0b06122c144864f2872526c28192c30189092e2a188491096457441694810de613e4259824a87d72144080836f0022150c1f5846729e2117c240874488cf150c36c9395075230b222fc56f0a8607ba1f5c36f00220e6e2b782f886df061c07f81390a36054a07fc3b70996066c08780f50a5a03fa0f7c1ef0b050da63fb84f70d56166a18ec3a91a6e5254959429f865a13f20f7ce350de9039e10c836f063a19341cd836910061b243e6864a817f1b642d1406f88be06bc0378a8d036602fc53d8791003a03e4547849307120a7a05fc0e7036601bc546856d14f62a2c05f81ef14822a7c2d3846683df0e242c482ca817f00441f584dd002202f43868a41017e18d437d875711423f4477a85f90c02187a073c56f036601bc0128a7b098a07bc07382810b56096c54f40e78ade2a3414085ab0c2e039a0f7c06f151a06cc0f78a7a898b009452f448187520aa2205d4ed14f50f3e78b800280df1cc40d7806e80c712740314199893a2aaa037c45f004a1604037879103320f3c8c093f7066e0504291852f050221fca5d92af024e05ac286843923c10f3ea788025079d0fae31a88a111224acc39243cf94be29c41b28a9e833301bc3c8819901f200745528389093a0a7e16581d514e50666037856d033216a42c1884f0ef61e1c012828701cf0cdc1c491810a4605049fb879128de09b414f83150e124fe43a38633153a4dbc51640bf8ada16a42e1863480df039c24b80bf27e60d3c9fd80250ac60f3c03781b186ca0faa037d4390d9201ba05fc0e7092e0fec05f40e7804a158c2b784b50816039c8c093f70282148c29781b107d6096c95986db012a122c44a8101105e13141ec8481012e02dc01f864502d5158e0d98a5a87d706cc54041b181ce0ed40a0856f0c9e122424583ea81cf039c1e7848b0ece1c1445088a31122477c3bc85c50252158c00892b30b6229640d88a808b63193c244834f28721b242d1c321297d158e2458025076e1224319864f0b721cd4392440b8ade16a41f5c5831092457437d948114f50f86190865a862f344c45287d900be2fd215dcd131ab10a6636c83210d7506c645088a91122201c95981b114ee0c741cd40c1839228b205fca7b00220e7c05f8f77115102fe3b88a50804b00942a285430a92151c2a082a30b02462c0d480c1047600445098a1f142e51e43f58633017e2872060c0250a82462c2a285491516160414c80c106720a042b181210dca1424a4184af0fca4b12060c0250a82462c0d980c0853300942a0918b0e6103062c080c10b4509e62c1884b112207541f041b1949206c45ef40e78ada058c1e7402b83662dda012c0e72316148c151827900220edc8c480e711260494151827900224bcc8dd918b0a460edc8b392990092048c96b93f30ade00ac8c085810ec251fc08c838d28d21c7c8df92d30a1a102c995945d004a11142458583109622440d98b4684f300ac073889325e604940d4856f062e06cc16b4183807e3c72073c2a30056284400881f70056410c50882a300220edc9f984970df61c342c080e70ec215b40c19215079e1d9c45388330b06122c2d38279076e05840b4819709121a9c824826d05760062073c2a3005628440088581071e0fac19a814101ce0a621f5c02b03060a8c5088011076e4fcc24b86fb005615b41518a1100220edc2c083cf0ece229c41985830916169c3278489018204a41f5448983361ebc3e0432f86e20cba1f5c7671146477c2e2845e879f06cc78f4299876e4fcc0cb80c901961a5c0b5850d28d60a640fc431783662c645658317162107de19a848883070a34015c38305460ce401581f70022504c140818284f30c9c86b41f783ee049401581a90d320f3a0fbc1a90f0900ae19c82a30b0200ac44981f700225194a7341f7805606a444992f3164e124c0ea8699161500ae19c82a30056004424481ef850206660cc8cd90b5207520ccc1af093a0754538402b83320e0c0d4879900561d5ca7882cb035e) (q (ReplayFast.packedGroup 6 0x124c30687e727be2aea0e6cab1047611f45764115804a0a72033c01b005a00640128039009a21448e98101021e019c08a81a906ee028c2a186d90ade07bc2498b250166015428180f7096a1bd437d9395105620c441a882d068e457441b87d10efe2204118851309c20c0c38e81cd07c507be36c93b910961f343f083031585045624e8025003200b400d8039009a019c428810108be042628180f6811b08c4319834b295e13da033cc9d093a06a4428810f23a64ffc2a1856f03aa4ee45768849109e0cdc8ae877b012a2ac413c80b3011a0fa472682391e39006e00c82e50352009400d8499005a00e400c8af50db2019c08092e12a0e159c051856f0a86160c12d884b03de2c9a033c1b1158a045412d401b835200b401c88510202474c05181090032009400d94f104ea2bca00dc02d0072009424c854300320acc2b785830a86214408091d3014604240d88ab90db221343bc8851021e474c24c80b303aa019c5618ab30e3a006c19b86f31c9a2aba159c8510202474c0518109021e12642a18afd15e6183c2b7801b03aa02cc3fa858304762bb4319884d03da0cdc0a284f70ef20c5436486f3085500e60d781a900710aae30f8a6e854f06a43cc42a1835253e214ec1a9053306bc506427995fa2ac430d8af284ef0dfc9d89169191d01c658f8071160509d60d88ab8803715bc00d82e484df0cb40e4861120b23b848624253864210a2125c32d0d7507be1ed9442805b006401641e783522c3a0efc1a91619070687e85c120f506c636c832d0c2a0a749ef41878db20c84389412f8a8a04bc5778b13162e2c4424881ee82c706a4588414b83522c62097c56d0ae22c4a055c2190155047e328823082270c94638410b85660d1419741098a8a12341ed810b1096160c28c85170211042e410882d05bd03fe417844f0a4103be25f857e81bb2bfc0e48ac4819707241969202819345a457f40bb8db64acc92a84cc815f05ac284812681570a4418f82ea80df0064037409595fa07a411d408b85220c849be406f804a2bd202dc019159d00e600c8a14805705047d8401980de00ac00c803907e61e4405e801d01f216b41c482cb0e1a06bc2634019804a00e4015879101f200741c494f1050e01bc2af8c39278e504c1f9850902c205a4137862324ee09b400c403980de00ac27f8496805700ac01c806f2352016ca3f818906a2487c1a783f3275e13742c0808b0ec20254055814127ee4e0c26592d70096142425492090d4a06cc5e940ab807201bc9d783f300b600ac04580950b021d8426e870d0df644dc28484a8811701bc1f9802503662eea015c06f00720fcc9d7858100b61d848d4947f03120d4490f834f09ba00943dc8095011605049fb938309964b5c02580490a1212a490480030d4a0724015409589260b5c37d832b09fa34da045c56d036649e413c405b80de00e41f9836f050900e604585a7035e022c01c856d00de094c02d809526d2035c54f409589ba15843ab838918720b2c3568684811706bc037808b09321424541408b857e00e42b6805b01ba53c454f405b8502004201cc06f0b0200e402d93af07e619843b184ad011602540d98bdc812b19840458095092644ac0d986411a1102560d98cf28117127489581b301162f5431d8bde81171274895863f093a44ac0d9863d19e9016e0d7803908c2160425680bd153a29041298025151618fc0548fb91f82198439c83c51f7a3eac52f82ad05560f3c7c9403980de00e41f9836f051100e60d7805b050e00e4037855f0b0229c40a0918127ee0cdc089852f01960324265808b07da05ac28490a109b1016e012840b0ac500e601c806f0a1215242b6856b02c500e601284dd05b600e402d85810eba1c34037809524ee1424257856b039e1d2204ac039012a137416d85810eba1c340b080af063e1bfc86b4095804a02aa02dc1b10ac500e6143802509ba0b6c04a86c901fe0e2452f8705076201bc37086dd0e4e1c342af84c102e6160412b93b7017649dc0cd80cb019214bc045811f001e03bc05b83e70c921ce402d904520fa40bc2ee826d025e00e408590a90f1a19e40f381c91481047e807836d0296142413b8275039e188c30340bb804a0b6c04a86c901fe0e241d8872700de05cc2c081390176403c1f6836d023e09a48b3411f871214240b084af28261ce42e840ff861e158a04ac4dd05b61c3403780250b0203fc008809508160ec41c492770e0a3b6c08f84bb255e077c0c3855f0a12135426c41878b021424257856b2046000c1579132812b03fc00882db09ba1c34094809507620e2425d811f03be1c140ad85810a1212bc2b58161000617a4899411f8abe003408f83ed0382397207fc55f0b020edc07f819b032e14b406580c90116142426d83ed029e487c1a887430eca49841e2816a81ff0edc39382db02e604a409f8139012a0e2407f814f02a608941b682a121a103fe1db855f02e6047c1f684db0a5a12e4073d2dd22cd025604a856281770edc0b9813902a6053c8078710815f0f8451b409586420a44219406f812a02bc037829f17ea34bc9d48d4c80df02bc0378173004a1c9c42893ff23a60cc41ca810f01764fdc04c80e7076203fa073c06f012a092c057833110a204049fb801123a6028c07340af8496004404a806f015e311c6a683a906ca3314669888f27f6) (ReplayFast.packedGroup 6 0x3a1c08080a307e6031c0978bcb06ee086411b87cf105e333432e8cd2825f04b43828fd6821b1a845e840ed8ed203fc1f980ed20ea0404086812f18ae2bac3678c44825f03fc076810d20ea04041f98d4d07521b649ca86bb0a960cb45cc410d8eb20a5434a40ed802203fc1f98573021a351c6b48b4118ba35842a5866b092a05bc1d580c7096a45b41fa91cd114222943fc878b0fb2114c0768261040e2ec2086c01107e62144080810f021a310c57486cf18a50436008885102020ea40868b230cc62cd2086c8510202031c09780110ae605fc0868d4502b22fca0bfc0111abe0564600412f8022031c1d488510202474c05183dd00aa04bc69d8d450cd6021c8b786d9030e0aa420688a50d7611d43ec832d23fe0982097c3a910a2040433180111abe12541fa8611174903fe07f82c5025e33fc0b1c7550f1104be00880ff058a02d458a8d0718622f6c0b783ab072a474ca1c80a321961b2435d88a102571f3415240ff851633fc9d78851032a040409593610eaa0cc43fb9391161e15dc15184dd27f24c2c6768cf702de15cc25a854b0df61bd480080ff03dd04ae008885102022c5467886cf1a0104362a58480810f031c335915f010d035e67986631a05021e06383ab0ae645bc33588a5114e070c172878b0fb21dec3d581bb0436126c2e780ed04c21a340c9808725a204ac250409599ce00be06386be8053004467d40198c8e1aea008c1b3035e006404a827d012a0064017810d05061cec00c812f0a8e1cb4014801d01ae0042097c01904fa095400c410d812a00bc3968019005200748fd8309016a043416f8011025e0404078829f0a8e1cb400c8029054d04be2a79506821b02541598019016a025401781a9021a0a0c11c410d8352006405a91fb0e5a00a400e856d0a8e04bc58f825b0b062bcc42481ab021904be0d4801923f604bc57285db05062cda097c0190e5a00a41a1801c812b00bc53d872d003200a400e856d0a8e47ec05a8095033e058c0ef81a9092604ba04ac019016a47ec3968029003a079c00882d70129052e228872e825f096c2c182c10c71025612d8cf6805f00bc00c8283005e29ec04a8019050633fa04ac851020206a400c91fb112602d41f2802901ee02540cf8b0d02c62bbc249845e812b006401480f723f60f9405a88510202025400882d708be33da04ac2db034900be01780951502006413e8a3703322aac52c81e90cd61e0204ac56f003247ec05a802921ee03dc04a82b308c2160c424812f22ba0aec62f412f8c5a313a04ac019005203dc05a91fb21ee34240a582df0c5a30d2017c12f005e006404a827d003200a4008817f0806203407c86c914a21aec1968a2c82ff0064014856f0b5605fc52b8aa515264cf42a285c282ff15bc52881e90cd618aa04ac0190542025413e817e812b127433581e9114a1dec8d3937a805f04bc00c827d003200a407b91d310a2043c1ee82ab07e606544498101012a028414a87930022118406a807500ee00bca1e82bf08be075460f42bf8032474c428810f07ba028403a93ff015a054c449824787e60cdc18a86b7283d00be2c084ad08c200bc22f8d4a805f07a433588a51eca439c88290930ef6104c12383c50d1a000c01790b8812b006401480f7035215bc11c82bf0b0621248ae8095267a117c572412f94f6214408081a9003247ec44980b5005203dc09782df289633f43168c2c825f0064014812f16190b7e0cf801885b70ea44288101072a15a40c481630a86006401483930ee603da160c19f043e0e440b8827d15de046419a931d000e189215fc54505820fcc58642b384fa006212dc56d04b50aae05a8018854f035c00e429d989e0a660638b3084f31bec9c04275870e0b2a0c6c6eb1e2e063211dcd811fbe389211cc49d09262c920f7c6ad2011076e32b82aa832f0c7c2714115852208640e4831f069902ae1bb80aa81bb48242758077032d035e2b680d681931bec0ed40bb8a9a02ea037c335067d019e1bc870680c70a84927405b8742101a022c573187500b611d8c16804b10c42f0401b8e520c3200cc01b00321ffa00dc1a90036142400c8b1b004a0064016801b07e60a6402d835d0f321b548e888950ef201149bd405b80b600b400d83f3003200941c4875729e2535405e8f231f4207240d78a0680b7006c016806f07e60064150937b04660a9c1c480250ac24edc02d85090c45016e30881c918c641ca00dc1a90036016a022c32d2361006e00d801903522ca201ccca703922ea200dc01b0a06011401c802d0032009400e856d00c6019c06480f104b606a4080849325c2159c58e40c986fe06a42b6854301921b4c44a8899105e20cc8cc85830202124c970856715e5019e03381a90db20a04575824b1589019e0d48afe80c700e400e856d003206bc15381150db64acc12d8895112e06a407487e30fa20c0c5034045835200b4033803900360064012804515ea018c06e8503003903762b680f104b6040424992e10ace2c92031c0450a86006c01c8503003a15b4031404580720094332802d00ce00645a18aff0db22bfc1c38e2b158a0374022826e80e31dd457140678072150c00c82a1054e15bc0314039805a00641c480670eae53c401c885123a60a041658101014651fc0f981a900e107360e48b5480e31fdc012939129361b2431981cd00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fb419c85230eba02c4a1786b127d64b5caa18f1d172a16fc5a741d580220fcc097872d18da2a1435d832716c5073602a8095025e00640e6802906ea0a1405880bb06361a7a0e6c01118da527463d83750d3d00660088055012a04bc26e81590e1a00640e1811911260ce422b8ce7279619cc5d841c38022326a00cc055012a04bc00c889301fd006600881b518da32bca4e869f06e200645e0412f80224604291918b193502560088055038604bc1f981cd23760ce49798119012a1cb426e870d02b2001414187f322c6028411192ef0ce62b020e6c011039a328a097c09503d205fc09740958022081c0e68893012a2d020e1c01100aa07bc39681c3070e0fcc165875d050605f457d8ca3150a2f042a6837f0621070e008805503de07541c68119066a0b8498e81e70d9201540ea83a90a9a070ca4a92de838701541c581c283df07bc10481ab835605f2104c01103de0e1c16583f30752137457d8caf19461bec9b98575018e1d5c45188a5195a477c3ec866b232e017c13081291782078412341e9802207a2103c01103de0fcc65188931ac107be0da80610022069c4498b4083d307541c681e783be069c0c48b3483bf00447cd41d58022018463d41cd802231b40178afa838700445ed8c7b04321b4c8ec41b58022341c4498c7a82ff00440d38b0920361cfa097c011162a00bc65e406180223bf202ac05502fe018204ccc030c7a18ec5f7405580aa0264115812f0352046c67b41b397b216fc677412f80aa0264030812f035106be1a78e86835315742bd91950b92455a0bfc37b29d505e603580b28177004466b40a18022334442d8bd0813353b4008806101420dec3968055031e0a8c26e817900520e1c1f98665150a0264386815922aa06d43d6867905061ac41e2845d1c56450c86990a520f207f497c86931749026600883f3070e0a8c0a093f70596460414186ab0d621ad422b85231c5604048ed8e870f1e1eec2e881ff07b202ec5d2406180aa0184115809902fe53b461a417f80aa0184115926d01320a8c9d781a529da0a8c6178c1908ca30cc36c85731b16183c2858c2880c3004404c805518ba15cc9d78c5305f230c4050875700c10266a76809900aa08ac151817f19fe06962ae857b02e24ebc8e993ff0eaa4d8429d87f708da4e420bfc055013249b411586fb09ba1c3415181a5058a05fa0d2c75f0a0e1994231915482ff0154115828910a2043c8e993af0aba1c9c26e857b054605c421680ad02ab112c29f84bf0d82507a07fc0111aad0266a76809881eb0044341409980aa03d4050406180220a8c0b88569072a4ebc8e986e30fee4e4404c93f900c2006c1d88cfa81eb004415180f51a0e0fcc0aa40f5802203d407f94f119f503fe4288101275e0e542b48e87075203fc1d887570a6103fe0088d010cc633c207ac0110ad21b3467d40a180aa0a8c26e80a1050d03b68e983950ad205c42ce40a18022024c9f7800501aa52b41ca80f527fe474c4288765016a02b41ee80a1095a054c3c98075048e1c340ac8f7b01d644ba043c85b159d0156a76817f07e601540438b2880ab03fc0bf805507e60a8c076872d0cca034c04384bd0daa1d6c80b408781da05fc04380fe82ff2c3c07f850719ee03b4095c54d0d1103fe02a80ff00220a8c076828307e61cb4542812b15d22cd456a82191b3e2c8c2b3812f25c104ae00883f3054603b43968665150a0a0c0bf812b0022314c60d8cdc82570664008812b0d7e308a095c3870546137438681591c5641e4095810d802204320ccc011018e312a0bfc01107e60a8c3968665150a0e1c19b8e2b2726223c9598c010ce22e920acc01127e104ae1d3816f06f604b41488705206e457c3d287a90f4e1dbc3ec87ef04b20bd207fc01118622c541d3816f01da0dec36a9373062222842a68d01235247ec0518bdb02561aea02ac0ed01fe01540ac8adf07e641d40978ae482b3015407f80ed02b20fcc83a8101033205fc076907502020fcc1d580f1176e4dcc8d9847882ff05fc07641998d1631520bfc0b507e60dec04381991881056602a80ff01da0a248fd8159185d015607f80ed00aa05fc1f99075020206a40d2907502020fcc07685731a2603c445083cd15a1069683a810107e603b40d281a98f862cda0d2c0b501da41d408083f306f615cc1d48f13006e2c7a0bfcb0f00ab03fc0bf83f301da01540438d4a80ab03b402a907502020fcc063857501e20c5a02ac3f306f602d402a80871a7a066636a81938aa20c42043c12f20e9015609a80551dbe028c285808682ff03fc0768289074e15741c891fb22ae04040bf80371a0505fe05a91fb02b2197c67741598aba0e448ab812f820203c207fc01101da1cb400240eda9da004407f838707e603b4097815918ba315c575875b04120b2c35f8c2682b303fc076812f02b22cc41c3875b05960ea40b782090506336c148903729962ff20acc01107e60a8c0aaca850d760cb45d8412f870e0a8c26e94f123a621449ff875707ca028c080810f27220b2c0eb947f0c660554097815915ba2abc9e48ac682b313743868bb5183a04b438281cd206904be42883870eae0b2c8e9939129e20f94a3f810f09ba0554319810101460fcc0978acf06ee086411b87cf105e2c7432e8b28825f0e1c3ab82cb09ba1c3442891d3272218cc2b494f107ca) (ReplayFast.packedGroup 6 0x3d433f81590e1a1d843c1913721fe3e0483e84a90b8e1034359826d228e108c8544039802200dc010801315120a8c01692f3024a05f401c81a703be33c45ed83bf0da61ff439b403980222c540bf8b34806f00840098a89003209fc00883f68043224c009c01900d20084009822b05020fcc76f9075014604040468039016a010457f8afd15922bdc01b86d3068e214a020c08d20ea04041f980b1193d00e600c80690026023483a810107e60a0411580210072026457a804101630eac01b8c96808301046588c950c22125486591bd0d1d02665588b4516ca19f45af4039803209f4009c0130072008400c836f025d004e0108069002600e404c86f1034e15cc05886fb273a228444891690a0e09dc5df40b195fe49b4089902a81330064034802103ca4ebc42881010a1602c201cc02118ed004e01c802100d2157400c8013072247ec8ab8101013202c60d38af315ee2bc41cf83db0a9619ba04ccc7515de31cc63c83db0a960eac33740398a1601a2010c02107e60064034808d20ea0404140822b007202641bd86d501e202fc190937f0162143c59b9475157902fe66c8b6d046609f45e640b185220c843ef82e6813302645a18b39158a2c2c2b986d90c220cb46c54099a196228c3f7877905ce33645ba8cdf0c220cb425b403987e60234332907502020a04115827d066e00e404c86d501e22cdc568826f157902665a18b39158a046c56c408da0ea0ebc3ac8636807305bc83a810f02023b7c1f9828114da09f419b803906f61b5407890cb075622843f08891247602642ef9417051e0adc3b782b5045a0cb45a640398146432c45087cd0fc202346028ba906ee00e4196811e811b432c4518779114220b41d586fb0aea1b649ca84470e3a4f3423a832d0822142c5c64021a9da006403480bf004202340588507162232e40cf836f074a06ca046d0cb11461fbc1738cb6804300640348021017e1bec26e870d01ae02346608b1905220c842bd83b7020a066a046c01900d200840f293af10a2058c0468b1102022c341cb866281af035c1298cc081af15741ca936110a2058c3aa8e8703524e4205fd4ed00d249b458780bf00d2141c344854d19ed02fe00c806900420ecc67f808d8aba05c41ca93af26c2058c3aa835300361fdc149939080431bec03484dd00421c34046872d0ebe1b548aa85070cc90236a7680210df601a400c8cff03ca4ebc05f8b11011a2c0205fc253275e32e466c86d90cd2142c65940b186f645a444a8779017e32da010d4ed00d2035c058872d0cca1d7c231837b24da1574077812b162e2c4456586fb01e215348b4863d0ff6040444b902d232a1f44010412b826a04ac6814135a4da19a430c40ef86f60e4405a9157020203c4588819319dd035e8fd828c816353b405893af19fd02c6146806924da157400c8391026a02d48ab810101622c5c1d580d681630e448ab8101016a02c45888b0d156a1bec36c854b065a34b444386f481630e448ab80b5016234146778b7b092a1bec865832d07f102c608080b50db202c43678cf4816315d426e817107660e4410f85a5283e4fe43848e4d06360552034c1c301620064140806881db00445b88675172901a6008814b01de006405883af07e603b41b7856723ba4b84051810102a2061c0348004830f004426e815916122cd4046c3210db215cc9764069802201a466e8ba5065a10a2034c37709ba05643b688a10f9a1f8403481c9011a07aa034c18700d1054600881ab15a903b6008809326421d7407688508297006413e80b081df006405880ef0e5a0e1ca3282ca81df0044058801905020cdc13e83f30296214408080ef02a22cfc56a8b3502362b02077c0b110a2043c8e983370ad20e1c165801905024c841f984dd02e2063c077823d0bbd03be05883f300320e1c13e82cb031e474c428810f0ad20a0499084dd02e20d4c74785ed013603ba0d5c0110aea2d3c60086d9065a055637d83ab2799052e0088bb1181a35a4542866504dd046e36c840482170dec1dd918d0a2a0bf2058d4ed0051017e32080a906ce4ec202ac32b0392042a00cc05500322a24609802f80320154058802f20ea04041f9822b1512017c1d49373006e229c57b8c690f56031c81b405fa0ea04041f9838704562a24165875b07524dcc01b88a515ee32943ec80c70682017c3a58c8e805f015400c80b102360fcc1158a8902962bfc638802f194d052e26e80190162015408d870d0df641d43a9814b02aa058c19881a98d5a06960b281b882ab006401d875307e62a243b493d28297006412780b082372a245368c9e816300645448055029649b40aa80b1034a046c0d441a586ea0c64815832518d1055605880550032052c9368a8902aa069463886f10881069600c8a89034a0a220aac05500322a2464f8019026a052c2bd87a3015a4f041af801723f602d426e855d151205c421681548163006402a80b08297006402a80b100322a2402a812f834e2bd2058ca8918ed02569c78732805b00445a081a7036900660088055003200b444991bb2316049462e852318a6025457491811846199ca278c30812b00444498c5d024a314c369918b0a824bcc62191bb014605bc2ba81a7186206ac61186bf0dce13940718839288622440a540198022015404a812f00321cb41d481cd0762075497991bb2316)) (q (ReplayFast.packedGroup 6 0x49e57081a1149d021651f863d152901fe2fd8acd0c7a2c9a03bc627164901465238603152500ce0b9803300fe0ce4042826d0502188c05f91d505ca01dc0358050810b38cc0b9803305ca021403f82810c460cdc19c812723aa002c1aa85010a0e4b0c99a9389074639cc02487bf1dd5049e0b48828810b09b403f80330502188c19c850102d237ac028827d00ee1be420440519bd60144414407f86aa0ebc03f83c70b1e0a0403f8033095d01fe8ea828100d601dc03a8073006605c403f827d216101fe1b1800b02ea0d540b885330a5609f403f80bf0a0e16440b58623024e04b416892c323d20212096d32f27ae02169218c251b822e02019c17502ee05c4136827304fa0a046f38027255e01cc01983c50a1601f2019c17702ea009c140827d06c6095ca0b803280ff01fc3bb8dc6806705d40bb81f906aa05cc64285030a1603e417e82ff00660394042812d1b690bfe20682fd0066039417f40338a7a14ac0198d930c6612b4218848685ff36e46de8dd30bd621c217ec48b01d203ac6b680330c6650b20b3c16710a10be6141807c85eb1e4417342ef81ca3ee2176cf0101d23d8a175c85b040d0b9e00980f685c70f1403e42e184fa035400890b8854f4a840bf42438de61bec37e80f90486091a027c029054e00a4170804f035a0cac0d542e180520c6c0d6816305bf0a5c0098119071a049444980f7263a42fc0a4831502d6140c82342db852e07dc2c9412d838204b40e642d7871e0a5c39c876506665212008c01129590b1600886ca8583004436842bf80221b1a002c0110009010e008804285770044a6d42b780222a1215ac01110110ace008899085570044a3042a980220e62153c01120610a960088d6885430044554429f802234ca14ac01114e90a4e0088c6c85130044673427f8022347a13bc0111a7509c60088b3484b7004466e42598022358212ac0111a49094e0088d64849f004450d424d80222c8a123c011161108f60088afa84730044678423780222f02119c011192108b60088ca284570044657421f80222f42106c011181908260088ad4840f00445fc41ef80222fca0f5c01117b507a60088c0a83cf004460041e580222d8a0efc01116ad07560088b4e839b004456041c180222dc20dcc011176106d60088a448367004454341af80222a420d5c01114c906a60088aa0833700445d24195802228ca0c9c011172906260088bae830f00445c4417f802235520b1c011153505560088a5482a30044625414b80222a9a0a1c0111abd04d60088ce4825f00445a0412b802234aa091c0111a51046e0088d0e82270044643410b80222f9a084c5050f2903c62ae918b00ad03be45292fe818b462c01040a7814e28840548a2a814f02940538b4a816700443a0409b802251c204cc01128f5024e0088bd10e0a301a048c64f049a17442de91e680d3004c07b93f5035e4fca030c06115ee1b4c57f40618daa174a02bc01301ee1404027c041002603dc02780690122018427f801100ae4feca4e833b01e1015e00882710cca2a1402b409182ca2142034c04f002603dc034806109fe004403e8665150a3dfc0088a850cca03ac359913480d3013c9d780b100d21fdc9fc80cd0bdd01a6027806909ee1a8c3b24069809e02c49d793f90d6217ba030d48d009f01a40b4801301ee13fc0088061016201a418d804f0082004c07b8665150a3dfc8a2809127f64fcc1cb80e501d63f3c89a811321fa107c0858cea812345147bf82e5083e38bc10681c080af015c83d406980c2013c00980f709fe02640784061809e1d8202bc0d7034e03ba027c85102ce21440b2804100c21fdc9c88633275e4fe436480b1009e474c0518851020201f43c4947f0952481c048805700d10246008869b19d62f9c9d68c8680fb00440494061a75e02c40278851021e01048e98395002603dc03093fb27ea050c3b283310c9e50e4059949b00ee1ad406240618162474c428810127fe0104026839500fa055c3b280990122498408d947f073e0184a1c407d802603dc0208851021e02c49d7804f27fe01348e985690e4e05c404c82e50d3604c404d802700fa3c7471740b180260422030c011016202643648e2f00c2069c1dd86af15a9046e0088b1501de3222089c4771fa9042e0088be7190e34ac0858cc881e3004433286e881df00445ed82ef18f5035e00886ee817f00445cf40b18022533204cc01105da31ec1968b7c811b004468b4069802233ac1958c868083008413e801301ee1404020404980922ea436a8b6080931b4c36c8b648083004401083f300922a14332801301ee140c1418117016a004c07b879107e60102024c01100420f9405a801301ee214428184b102ca010c31194ad01aa3db4075911e808300441f884b10086188c89090f105ca103c20e910d28c63dba01cc013006f140407b4021802603dc2808011072206240108665150a004c07b80290ec2069c00c93fb293a0cec86a4021a3a602b41c88189085a004c07b80b50052112c01081a700310086008831310a2043c8e983dd016a0e440c481950ad205c49fd857d27ea527491c807700ea01ac28186ed02ce0bfc2ec86de803300445964013802600640108281075e4fb44498a890eb900860098a890032095c26e8021006e00e497991bb076e462c0be852322ce4a6496b81230092) (q (ReplayFast.packedGroup 6 0x2ac0c1803d032607aa055c75707120a0400294d50156504c3c8845d09ae05647d48f9f03c6043414940ab836a0ad40fb81af049e0a5405581aa835f08640d0837d048e08f40ccc23120661f2a0bdc89302f61d5c141828127da0ce405e813b076200140c281990342091c0f183271f46417ca2a4199849e0a5406381e3064e3e1c9f58fa2832305fc07f94f10332015c0c84199a9e205ea0c9c1ad14810646a78818b805206260d681628033066400c4183847206b40d7417b805206b4449816282070a840d0812e81070de41488327296e0ac410982110dae182c041810282f340ac24b413b8bea04ec0f7417784120bd4520417586c2515a0a8c87f24c1053619a82de8297052c7fe840f2009052e20d84151ff1032e37d849e81671b6455140a98b32545a02ac6d50db2358a01ec0570166015402b804f005206b40ca81c906ee02a436c81a9029a032c11887c9068e00f202ac057005206b40ca837702961f3c3e687e3100601520a5c057005206b40ca81c906ee02a4a1b814b02a905363e787c7005206b4065c057032a032c28481b28297015c014826507f653b424b411f86ee047c0c041498472069c1264143a376015a09dc0a9014a06ba00dc74323da006c1ad413582261b5409541318caa0ffa091c67f01e9042621792b0816f02dc22c82c7059103ee0848fe081cf04c497540d78a9a07ea05bc459016e10742078f56816f3d3420b90da812f4e241f8917d0615023e29392e480cf16547e540638c1e473a01fc5790eb615642f1401f848a3f7c00f40338cc20aac09291bb048251b4a3f91bf25a6172c9958204805715543b3809511421b243ce832305a9008e12381a1052900160a8802305020012011c151017e001e09180230502001c033807d07861c9c19680e70385008e091828100fa0f0c033800704fa018c140807d0e4e0f0c033800704fa0ebc07380d7004600ac019813527ee09b40a78f1d011e010c04d81928067019c14086230066023c21e8a2e80670a0403e8623075e019c1e187270056001c073827d0066011c112803e808f009c0fc8145015d00fe03e872701ce0ebc0bb836d261207c40a7809f007e159402382270caa071418a81490295011e179876a807f0a9c25681f7000500ce1368ed72832099c0f685cb283a009a015c17508b60c1c09d4023850201f400380670e4e0f0c07380d704fa050c98f828100fa188c13e80bd0aca1c9c1e18067000e0ebc0158023016e05dc112844900660ba421d847f1dae501a019c62301ce02bc182930904f5008e9fb80bd01ce011c01f816b087a008c76b82671d720c12011c02303ee038c7ed402b800e019c393828100fa0f0c073827d075e09a40198097255e17b41b681f9008e05ac281802b01f6052e07c81f718cd050e09a93f704da060c95741358c2207dc82a40d780ce001c140827d05ea2144009810f01ee05242e6814d0c5e035c3089039026a06447f94135a3a609b419881791e39018e39381e901ce0aec64e806305ea21441f980130202050c12981b10315018e0f4814b00c602949fb81411f324abc023932682470a04033800704fa05ec0f48135064e1bf41d2812305ea0feca58814b0e1a1d3c052905b11463ebc3f7877921621c8c10082f1211204a4136826a824707a4031885111260fcc0098c9d0202050c12985030362048a0bdc611000e09f4140806700fa062439383c3075e079c17a83fb01f21c340ac90c72612416c308820702c602eca5881c9014a0e943b38d8b03863ebc45186c90fde0b44a29817b0739079e1408067031218440f38228842f06ac0d0823c836b08240d081b483ef035c0d081b5039206aa0f3c01301ee140c17286230936064e25790b483130c9c05d4107832a0bd40e640e780de4c72033c28105c5001e14082e3050209f407393c70dd63b8478b8fdf1fb201f41e18e2b000e062403381e90296327405281f7020e050c29a94770555019e9e38fd903123f7c78b8ee1038e064c31e82b3036a08dc29a81e700ce1b6c49f8107041e40920c9d3c71fb206247708193041a08dc3a385611a1a079a0c9d3c71fb206247ef8f171dc21bac31f819304560aac1508535014a096408381f79f2a3e441078efa83270c2c3a382330ac209dc36c826e831306240ea863f0c7a064c18581b8800f0a0413e80e71fbe3b8437593c703ee0624140807d04fa039c37593c707863f7c0038ee103ee3f6411a81b90616085c0c941f783ee1bda003d3c70cf63f7c78b8ee1000e075437b816b288a099c18242358e5a38ac7ef8ee1278e071c15e86f7046a065215ed3c71fbe1bac0fbc26d06ad06160ca81a10399039e14080e7000905ee0b982692632053a073c185070609f49978281075e0b340bd818903d2052c03180a501ce12b405e82a703ee3eac193813482f70b340bd844d017a081c10bc495089a18fc054821682f74cbc16b829f01cf05cc003817b0aca0c2c3cb8487057a14bc07342d7859a08a2152c24d034206ba114c163034200620c2c3831b9626ac0c2827d27ae08a431981c705020b5c152820702c608d605282350fa2225c8c980fe854b07a4152814b014a5394a1342d7875e0e0c1e3828105ae0e0c0c2827d017e058c10380bb014a0c9c37e8faf09e61c3208fc7a10f3e1f443f1811e84e70b2c19b83510b2504b62fc80a5149d) (ReplayFast.packedGroup 6 0x2260448044823b123c022411b8936011208cc41d0089044e20d804482231064022410b882e0112082c415008903f6209804481e7104402240f1881e0112076c4210089037e30a804480ff10dc03f402f84ae00ba05dc4f501f902be2a685550351029e053900701be3d82053c0eb24cd028658681a114f1027e0399204810f1d943b0867f017501fe283906480ef2aec0638b5480cf01fc03b404f80262a2405e83390eb60e0c14083c70596504c1ac804f00ce049c04380a70d5a2ed43a98f15189d021e043809f155e0c9c56e409f813e0c9c0d08a4a813f0684511408781a63e1a033c12d0bea2eca027c0130eb6142c1c18339078e0d6404f804528260b2c1408a8900ce1d4c35386ad01a6021c02782f7015d021e0098a89018e17fc053406780260e0c19c875b078e0d64a0982cb05022a2403380a1009e031c14c80871639029e0098a89017a029c0b2946a814f038c06f8efe81431d6c1c1833928260a04069404f817a3e3c0ed80a703c6013a033c1f504460484033404f817a3e147f68327014d004e03580ed237604640a68013009e0ce4002825722c6028411180bf003250a2050c0a10511017e1bf82d3059e1b240e38733257208c2027c0ed002601ac1518029034e00b40a48209009e017a009c06b002600748dd93f507f61caa076c18b00d6081c07682a5000a03be42d810281db0ce4103806b0f220074002825701fe1b1422e80a10e1a056433980ec81874fe490340bb8e5a013205bc279035a0f52057c14b1ff6400c2089006813f4cbca6c4095888a02dc022406b871e1c9c04a806b066a0ed470e93f702820274947817501a101ae03580050e5a048c026406b8e5a013409182570e5a013433f806b050d0256449822880870f6c022403382ce05ea003c0bf03fa0c6c0e38011000e0254104809f11264bcc0be812f049a00cc123885b0502010a04fc01104120e0c002824f06fa029404f812f0aaa0c9c01181550c5204f204fc75702fe090c0c14095800e004405f81fd04160c6c0e381a1013e29040028219074e031c12e87d9114a02543ab916f02fd025618d8007038e02fc10581fd013e00140d08011148208641d380c704ba1f6445287db0f561f5c0e5816f012a06dc150837f0ede11cc3b6916d064e03cc35e85e70cda06f204fc01111264bcc8dd817d013e51fc14081f32536057435880e31fdd027e008809f25e605f4019409f82fe06840088a41054218f41248004800f0254008823d000e026e0fb80be800f004405f809b0eae001c143409b87e608b40088237017e07f4115854d000a08641d380c704ba1f5c15b94e0812b0cb405f408d82aa0a5c088811d0b26053c9fb407d843e07540cb8236808b026c0228ce880bb133c2da4045808a1e44172404580ba02ec0228cc305220c8402e82e50a224c54082801c808b0b9402e8045015e2a0c1d88511262a141c9f6801d0252320c3438c8a80bb0b94022807d0cfe0174036c72d07120b2c026405d81de02bc54180a5008a01f41d893ed02260df40b6812b0aaa001410c8187065a072408f943702021f2c03690331985011602287590119011617280af1506030c022875b0cfe01342aa838101de004466183b10f22095433a809502361b2409a86d306720a0413f86b50d563b6c2af87d525b501160618cc305ca1e4400e805d02564c5409487671146477c02285071a4501761728791003a030c66180af15060e042aa80f1262a04a41d280950d0e042c04f805d0a0e4d8a04fc50717c9017619c83830d924c5409c83b110ba15ec3c881730002074c0a9805d013e0db42c685070535042e0578a8326e61a1c45088912326141c69040f1815e2a0c3c880c3198605fc07794e304a903be008810a8187023405dd26d05c902be04d82e505ea33a204dc08d0a020234172926d1986026c541832506e60ee40bc409b877203c4046409995ca0684529404789be4402010ca890041009e0dc832d0455004605f802700d60be41c280990f2203e404d80bb066e09f49fb80050506030c0bf8011008e078413087d901dd011e9fb887f2976011c00a8141015e0c540b5928b087e110c2ea813a82d702a40ee413b854e088205dc27d0176026422e816b063e001417c81e3078a0a0c008813a8137026c0b5c06b0385026e04c82f902d60cdc13e93f705060354008887f24c205fc257809b235a0b847b2820f223d05ae04c82f90f2202ec18f800504ae078c22e870d02b2179204cc027045101ae05f816b004e0ce413e8099032219fc16280d504521e4422e813f0e1a056493b806b0651064604c802704fa1b140a28005050606141ef819d02fe07843798183875219ac3a688a50fb21dec13080e3234d0266013827d01321b14114413d834204bc829914f0d923d0c1384099804e09f409e8791030a0264011826302d70a0c0bf413d8e1a0564002827d03e60ce405d8673017d045e36981a880870c9c0ef4027822e0bd405a82f90082004c08c91bb067209f407b80ad245a04f4281802702d601ac14191ad095a010c1538019200d05ee1c4943482ab0e0c329413b81aa4212066c1c9040d015602a8c9c81570a540f18154809b03fc0bf8191007a0a0c0bf80ff032200f40bd8041031500f605f817b007a15a402b91db10a20134066828128fe059c0f981651e3900f60bd80bd0276)))) (q (q (ReplayFast.packedGroup 6 0xa04285850100720074069850700062ca400c8b310da61bec80b9019237e4c2a00cca15053a01dc06f86d30df621a2001c2810066001c3ad83cb094a1404141808f004e000c06994f1003a00e400c81a10045009e99792f713561fa2011c1c714be0e0c19c852927da1c3437d8359034a0b3a00cc033000e12941e5828305020a8c79580190a0200e400181a101822902001c0d30005006600c80330506001c25282a31e560f2ca788281007e007406980030daa008c556824b158d008e0e48aba8007000c09b80eb01c63c1a00cc033000e0f2c3ad94f1050200fc00e829d166206840458019184e09d452c4019805e2a7a003c0330506001401582a3000e013400c81bb0432086c10e8023031e1e4401e81770126087c03e81e30fda1fc43f087c90105008e002801904320a0c0da80050506006410c8209018e0a04019802b05460134027800729e20fcc33282b7006d00661408283006600ac151804d004600f40278337000e034c00c8702804701340038027005600cca7882830062016c011404f9e563f7c0eb86b5094621fc04480191e21008e141803329e20014013802b000e013c02681b50daa0dec01183a10229016e002804f06f6159c1f992e123ba0404051805b065a1c2c15c9087043d016e15182b6809f0a8c15a8567070e0fcc0c68665056e390a018c04d000e00ac151828305020bd422e803102da02ac11d8e2501ca1bac6db40318f220134013802b06f60014141804f043e024c1d08030809f0bd40268007004e00ac1bd80050502013c055829507420a4418f903329921f143e587d7042250dc06c805a809f00141d4802b004e0dec0028007014a08c43e590330fa61df412f825b0aaa1f3c3e3804d090a142404480df04290136003802700560dec00280330506075410c804d031e00f408381c102da02940cc404d804e0a0c0e68005018e001c01582a3006653c414086d5030a159c1c383f3031a199401bc0d31fcd001e01582a3000a0a0c01b81d5009a0afc0b783a7000e0cdc08682c1299222849c24007804e00dc14181d50056013415f8005018e0e9c10c837b054600cca7886d5030a159c1c3802f07e64b8408780f70336199408085df0a9a051c003851f1fea0a3c16080750345001e003832105960702026c005050600dc0ea8219004e00ac1bd8033031e00f4083810d02da155405290330f36223c0c082af29ad00f61d882f505060a0401e403785060334015c02b00664bcc0e1402b838600ac1d8822880570ce41c1802705060504002803329e20a049f686b50d621aac0268219006e071c027802b04520ce41c181410f220b6c244801d02b20ea422e8f1d0ae6055c3a782d5059e2284364828f11221dbc28a873280570ce40c28195011a1e440e0802b0039013e074822f014a447485b820b032900de01b80a301d2120c9978002809b0ce40ea81b50f220b6c22e81590e1a19cc10f40378282086411887d1006e01342aa8162809b225c10c81410e66017c364828f05aa0ea499787dd0906174415a8e9f22cd00de3e888970fa61df40808121015e060408b8732804f00cca78802704564bcc0264027850600cca78820d0372001415181c906ee00dca1b87cf0fc601341f9930d004e0adc9c5404d85020a0c01994f10cfe01341d68103007b46049fb82731db621fc29192af0d6a419a01bc0a3014a47741504033806e00cc002814905060bac01980fe806f00cc33f875700d900ce01b83b10506052401985f5017a1d6c288809b0d22155c01e850b023a4fb404c403d806e026c0a48283006602f42fa804f007a3bfc285811c813700dc288875b07624fb428386650eb60ec4359857b2312020445e404f82be4c5201bc033013603bc3ad8283029200cc2fa80bd007a3c1414180371fbe0a0c0274037806e0a0c0a480330bea02f4077875b1f4103be0028283029200cc01b82b50bea06d40098219042e0ddca1b87cb2066008c1d6833702f603ba04dca2d03422aea04cc0490ced00de01b8283029200cc2fa828101a601dc05f8283017a1d6c7c74037813600dc01e8283029200cc2fa80bd0502142c08e814b0d661a9c77f87530a0e059403f804f01321994261414b829200dc3ad850b00660a0c2fa80bd01be3f1a04dc037007a0a0c0a480330bea02f4140850b01361acc069814b018e3be47c5816904163e1a0a5c0370a0e00dc1408149050600cc05e85f5007a142c04d86ad0ea61acc1418149006617d405e804f01be01843328fc48137047477f8507269a01ec7c48fb3018e010c594403d8a16022201bc2830026026c019c03300720012019c38702920a0c33f803707e6004c01981d5033607942d7804d03721d5c1654033870e0a0c01b80131c560fcc0a4803d075a0cdc01982b70cca081c42d822b004e359a01ec2830026052433f804d007a0adca1d820682930a7c5c781490eb600dc141814b24da141c28883b127da2a2c5f68ccd1a5e34dc646816d06fa0e8436d811482972c740a4803703422a2a01bc02f006d05261408c3e82830e041bf8a40827b368c146412f825e281a091c1a1024502860d680a0827702840d38a12826b29f40d38a16825b04b406f81a1025f069c513412d81be2ad40d68a068257069c0d08a7a82532c3c0d68a14824f037c0318ac2824706b458840458c26011208fc41f0089) (ReplayFast.packedGroup 6 0x1341808da7009e0a1406c870d04da3c74064804524d23dc2027c0df07620e0c9a0404d8cca038c39e80ab0279010601f800f011e012c01b815f015a04cc0b0815b05aa01341f89389266a01042ca806b009d013605680370266056c0b082d5007e003c047815f00161c040268113009e3c749e5805b84da0362027c04f0e1a0172027c03b101a02ac146404d811e04cc28e83ef0b2a39cc9958f1d0192017402280ab00ce448a01fc03702be02b403480570a3a0fc41f783c900161c042cc859502c2013c387932b0aa60172007c001006e02b4007917d0e0205cc052887c801f00dc0008161009a056c173815f015a04cc16a800f00761c34064803f02e6029409f81390a7e4bac02d804507a2450c1569026801f058405680370266056c16a8001009a057c00785951ce6525c02e400f80024cd4007800b0e0205cc052853f01764bac02e404d82be02b409982fb1e3a01e499585a10b2a13a499a853f014a1c02025c03702be02b4099804b10ca3f542de93350b32165427494970002001c0268471016639cc078816102b60b5402e806b8ea23c7202ec0490192041a026c0ad266a057c099817306c605c41aa8def012e17f403c81611e3a01240518ecc806f057ca8f8094806b0304064403181120122015d4ef243a0132014c0ff01290066017808d0061003600c8103001a042c7b94019a24a44240888f68801b04140814009806a0064004800d005619ec02e810b1d7600a4059803705dd00a600680090051017601a8009001a03ac881403780964b9c9cc805d08e100d601a8f79001200346ce8019005619ec05982ed009600da01ac009001a00ac03f8019801a002400c8f591ec604147b54019803203b4085910a803344740889102801b002433d8019006a03cc006847700d603947da406b822203947e14065813e003604280b1000e02b41f783f10b32165c006800f089612fc01c4035801201b400c80e526ae02347e64019811a3de2004c009003200d40468f79023e023489d40358032002403b807c803346b4a7780b50bee0b64907867b06ae006427380930c46006400a8039013e112c2cb8620803301ac02b80b88013044c00490ef006a043400490ef0bee0b647ff801901c2439201ac009021e43bc00394ee803300247a784271ed500260808f4f021e006405781331e4a16ec2788f1909de002427380b51b3a182433d84711e02480401a8f33037e01943de87b103a20a8c38a8f752586030a00cc01909a604547ba41018226040208ac88b2aa5044e00380ad0033034490485950031043e05680070a39005e90492c7002e4a7a080c0ed21ca023487c40f381e643bc7a7811121b903ce080811f01e63d6203dc43900f501ce03980f302223d42022c0451eba03b4883410d813e188a018d0ff223603f47c0402f805e00c408c810b21bd041e88b80452285040e88880ed1ebd01b6046806c8203442c07e8f6a81ff023407bc0f72222438408f8f5e81f714e429b80fa81ef03dc07981111ea503ee268887c807300e429f40f79ee603f487a4071834201c207aca9d03422cba051c12d000600ca002c0a3000903c697d8004809f013c00240238046001203fc07f000903be22a800481c71444002408f811e001206fc6810009036616e80048103020400240d7a62a001201dc03b0009034e42e800481a33b0c00240cd94da0012063c7530009031623d8004818349b400240bfa56a001205ac579000902ce2c380048163161400240af89f60012056c507000902ae3aa8004814b15ec00240a18eb2001204fc4a50009024e2c88004811b163c00240878b1a0012042c58b000901ae2ae800480d3156c00240578ab20012026c04d00ae3d9c0898f7080af047c08c9122809b43cc7a880ed21d5011608281111ecd01062128482807f04bc0d68b78807b142c0024039800a142c000402d80720012014cf792256042c88a4021814204ea008c049008a0152003c501000b001c008800480270214026400580060012003c18b000e004c02b826480270994151800700d60494979814d00260044717802d0052069c15480d71651001e00382f525e6015a003c2f5000e00842ae8068805702340494007800e0bd40154007814a02ac05a82f500820b9c0cf8143018a4fd40a6857d015a149407a8087007a034404f85030d7200fc00340ab817e029617a8020814715643b5409b8136028c88580f12239028e08980f32205026e87790dd020a4392033c11b023a34d2028c0510342019a045c08b1ec9013602690ec8127024c872408b8116439a04cc1230269024e88180fd1ec5023604680f102163d3a046d0dd02323d62045c0fd02324412042c08501e2042c7a940859ebe0464870408387661edc9f392a680fb447408c8f6a80ef044c08f8f6280eb02cc53440739eba047c86f406d9ef2445407e90f880bf443c87980fd1ee1014e02980c91da1013e2bd80952802013c8c4405ba17a3d1408590b280a30144520863f0109013e07d83ef26b2175c992404d9ed203f48844005a606001201ec03d095100fe354829e807b000c05884a70052129c0c4403787a64e62019c12701be018c0d08a3480633d440788f5c805f43ac88380fd1ecd00ae02b92f30025009e09581288047034c0688073262900660059334800f037c89240038066001c1e5875b29e2)) (q (ReplayFast.packedGroup 5 0xcc004836d0042029c058846b007100263868052800b00641d7803d015a001c0018009000a02349f686650022030419b80230106505c00e92c900510046002808d015a0ebc9f6866504fa002400c803d0022035c00f90a10053469400b803d000600cc7e280db2019007e0568665007a001c001801d01a2222c1fe859503b2005c01981ff0192450a00ec665003a11dc00b80331f8a03947b7401d8cca005c019910d21e203f47b74011800a023401e951f02be02b41d793ed0cca001c00e801900061c34008801f0df6028c8a180311ee1007e0b0815f075e4fb413e8019000e016c014801f006900a605686650052431c8a1909b1ee2080c0244029807a018a008c70d0cca0d2402a91431efa044488b400580320ebc01e800700060014008870d0016046c06b80dd0692057c0204011800a0304005c003007a046c07a40058016006401e80ad000e001400885f10cc9004600580c1007a000400c80ad00220e0c03785f28023028c00b9120801700641d7803d015a000c005802b005205a40778037009200441e280891ee500de0199120803300f400c4029801600f400380288057002c003803d00060ce43118029800a035c38680a32242448c38b90b48017001c386801d007a02b400191bf22fe001406880d7014640ec0239122801309f4001803d0956001c00e83af015a02f400480d70102057c00540098cc212ac0288009021201ec311809a80470d44a064021813a09a4011400b8df6002a00cc0030c45005e03081a100ea1b543d9401580e22a743358a50801f1bec02c400b80163efc781400b81d203947b34003808a000c04f80370156003a001c045007a02b400380190006125c00a801707e20fbc7ea800b0df602a402084ed00c9005e01e8028802b001c24b82e7007a02b4a8f80d10226482490e81cf002e167c00a80bf0df6112c01080990056010c05880851d2e00e2025c07300bd00fe01e80f68033000c00384970df600f4a77807f008a0b9c01f803d0031003e022803d015a015c0078036804f001c1738026807f00fc3864045807a001c173800302be009c052825102a202fa01bc007003a1bec04f802b006d00fe0608026805700f40038113005500de01680370006009a01bc007007a027c02b80a50182024c38686b10081003e0488092800b003c0a280c1015a00dc0af8045000a0304173803e800b21dc94180cf27120012022c04501f202b401b951f02be0fbc05486fb00810116a8f815f0019010602291231ee2042c887400f800e003a01fc0a3014d003e025803702be02b4099803f001e14bc29e808f00824d541e4917d0bae11bc380811302c2) (q (ReplayFast.packedGroup 4 0x15c04980a5004d0036007800b007a02b4006906500250036007800b007a0032007c009007a547a005c15f0013002400280a504a100260008003051500160138001800a00f405680070006002c06b80d3076204fc09c815f0102002404680870002004403380d510fe073c1f8800e802302940b98edb0a7e13a407385990c4621fc99a80948013000c002800b00124332005c03d0006188c005808d0021002e00f801b001200b400280030016035400a911f0e3242e2008c01d015a00b40088529002e1994002800301aa00548a8401f803a0044004802d000a00f4056800700060b0c31180a923de002c00a801f011a14a400b9150803f447c85c871b225900760168007003a001c386801b805a0014001800b01aa0054897808d22a500460168005007a001c00180cd0032004401680e301420014001801a803b09e40d080ca8037035400a91408023028407180110e1a035400a91528023018c1a44009805a001401e80ad000e000c19c833702c2188c06b83c5077a0f04143801100d2031c11f801b00660022008c339015a000c002803d005a058406b86650c46035400a8033002e44f2007c08b001e00ba002c00705ce00641d7803d015a001c00180050e4e01a405080cd0076031c1c480e304fa4fb49fc83c7018a04c40b486c10d86) (ReplayFast.packedGroup 3 0x9001600f40038001092e0064001808d0df60014060870d2a3e0102001c00300d2003404980a5000900360018009007a02b4003800d0022003c0024011816201a41b587b508d203ec078400f800e00f400480c10e1a547c00c8001000e125c005803d0df6012a006c0190012056c001885100d200f4000800b015a001c01280050182547c05b870d0095000e00080030ebe000c006803d095600340588085001202b40078469002201e400281730182016c01c85b323f90046056803d001e04cc00c8001000e125c004816100163c7400280c116d62e845cd866716f1003e00c800f001600fa006c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34064 : (runProg 6 (evenMask 217) (s34064,get4 s34064 0) p34064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7135,(R u1 Z3 1)⟩,⟨Z993,Z4688,Z993,Z993⟩,⟨(R Z1791 u39 39),Z5489,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2615 113),Z6200,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z141,Z3859,Z7582,Z141⟩,⟨(R u88 Z1236 88),Z5146,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1972,(R (R Z5609 u39 39) u103 103),Z1972,Z1972⟩,⟨Z2841,(R Z6532 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z459,(R (R Z4224 u39 39) u103 103),Z7770,Z459⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5733,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3011 63),Z6726,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z696,Z4448,Z696,Z696⟩,⟨(R u29 Z1510 29),(R Z5373 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z5977,Z2435,Z2435⟩,⟨Z3341,(R Z6883 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,Z7266,(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z5073 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R (R Z2678 u84 84) u124 124),Z6280,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z244,Z3882,(R Z7626 u64 64),Z244⟩,⟨Z1304,Z5173,Z1304,Z1304⟩,⟨Z2067,Z5632,Z2067,Z2067⟩,⟨(R u88 Z2876 88),Z6572,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4256 u84 84),Z7805,(R u76 Z501 76)⟩,⟨(R u60 Z1417 60),Z5279,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5770,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6798,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4527,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6016,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z6958 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7390,(R u65 Z63 65)⟩,⟨Z1127,(R (R Z5094 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1863,Z5552,Z1863,Z1863⟩,⟨Z2754,Z6388,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),Z4148,Z7718,(R Z299 u72 72)⟩,⟨Z1344,(R Z5203 u84 84),Z1344,Z1344⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6624,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4298 u84 84),(R Z7839 u64 64),(R u76 Z544 76)⟩,⟨(R u29 Z1470 29),Z5305,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z5802,Z2329,Z2329⟩,⟨Z3206,Z6834,Z3206,Z3206⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),Z5438,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2529 49),Z6062,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R Z7015 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7531,(R u1 Z100 1)⟩,⟨(R Z1171 u24 24),Z5120,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1947,Z5587,Z1947,Z1947⟩,⟨Z2784,Z6434,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z360 8),Z4184,(R Z7740 u64 64),(R u8 Z360 8)⟩,⟨Z1370,Z5226,Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z5693,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2989,Z6684,Z2989,Z2989⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4370,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1493 93),(R Z5345 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z5845,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6857,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z936,(R (R Z4630 u39 39) u103 103),Z936,Z936⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6128,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,Z7087,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7150,(R u1 Z18 1)⟩,⟨Z1003,Z5058,Z1003,Z1003⟩,⟨Z1815,Z5495,Z1815,Z1815⟩,⟨Z2628,Z6216,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z160 8),Z3864,Z7586,(R u8 Z160 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5155,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1976,Z5613,Z1976,Z1976⟩,⟨(R (R Z2862 u24 24) u64 64),Z6540,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z480 u12 12),Z4230,(R Z7775 u64 64),(R Z480 u12 12)⟩,⟨Z1402,Z5253,Z1402,Z1402⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5748,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6737,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4464,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5377 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2469,Z5988,Z2469,Z2469⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7285,Z35⟩,⟨Z1091,(R Z5078 u84 84),Z1091,Z1091⟩,⟨(R u108 Z1849 108),Z5532,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2694 49),Z6352,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3886,(R Z7632 u64 64),(R u8 Z263 8)⟩,⟨Z1321,Z5185,Z1321,Z1321⟩,⟨(R (R Z2078 u72 72) u103 103),Z5638,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2880,Z6584,Z2880,Z2880⟩⟩,⟨⟨Z512,(R Z4268 u84 84),Z7810,Z512⟩,⟨Z1424,(R (R Z5285 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u109 Z2316 109),Z5779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4535,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5401 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),Z6024,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z6969,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7493,(R u65 Z67 65)⟩,⟨(R u88 Z1134 88),Z5100,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),(R (R Z5560 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6398 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z340,(R (R Z4158 u39 39) u103 103),(R Z7722 u64 64),Z340⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5667,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4318,Z7844,(R u76 Z548 76)⟩,⟨(R u29 Z1475 29),(R Z5317 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u63 Z3229 63),Z6839,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z894,Z4593,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5445,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6072,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3512,Z7027,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,Z7543,(R u1 Z104 1)⟩,⟨(R u88 Z1177 88),Z5125,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,Z5591,Z1951,Z1951⟩,⟨(R u63 Z2792 63),(R Z6446 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4198,Z7745,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u108 Z2219 108),(R (R Z5709 u39 39) u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2994 u124 124),(R Z6700 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4392 u39 39) u103 103),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1497 93),(R Z5354 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z5864,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,(R Z6862 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z960,(R (R Z4635 u39 39) u103 103),Z960,Z960⟩,⟨Z1750,Z5469,Z1750,Z1750⟩,⟨(R u49 Z2587 49),Z6140,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3570,Z7093,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7166 u64 64),(R u65 Z22 65)⟩,⟨(R Z1010 u24 24),Z5062,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨(R u60 Z2646 60),(R Z6232 u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3874,Z7606,(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),Z5160,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5620,Z2044,Z2044⟩,⟨Z2867,Z6552,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z488 76),Z4236,(R Z7786 u64 64),(R u76 Z488 76)⟩,⟨Z1408,Z5261,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z5759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6747 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4496,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1534 93),(R Z5383 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2485 u80 80),Z5996,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3417,Z6906,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,Z7309,(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R Z5082 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1855 108),Z5537,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,Z6368,Z2731,Z2731⟩⟩,⟨⟨Z290,(R Z4126 u84 84),Z7699,Z290⟩,⟨Z1328,(R Z5195 u84 84),Z1328,Z1328⟩,⟨(R Z2082 u72 72),Z5648,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u88 Z2884 88),(R Z6598 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4277 u84 84),(R Z7814 u64 64),(R Z533 u12 12)⟩,⟨(R Z1434 u12 12),(R (R Z5290 u39 39) u103 103),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2320 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6812,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4548,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1582 93),(R Z5410 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R Z6991 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7500 u64 64),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z5107 u39 39) u103 103),Z1138,Z1138⟩,⟨Z1930,Z5566,Z1930,Z1930⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4167,(R Z7729 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨(R u108 Z2165 108),Z5675,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2952,Z6666,Z2952,Z2952⟩⟩,⟨⟨Z557,Z4336,(R Z7850 u64 64),Z557⟩,⟨(R u93 Z1485 93),(R Z5328 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R (R Z5824 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6846,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z907,Z4603,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5449,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6084,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3531,(R Z7036 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7554,(R u65 Z118 65)⟩,⟨(R u88 Z1182 88),(R (R Z5130 u39 39) u103 103),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1957,Z5596,Z1957,Z1957⟩,⟨(R Z2810 u39 39),Z6504,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4207,Z7756,(R u1 Z408 1)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨(R u108 Z2224 108),Z5720,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2998 u124 124),(R Z6706 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4426,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5358 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z5958,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩,⟨⟨Z982,(R (R Z4644 u39 39) u103 103),Z982,Z982⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z6152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3577,(R Z7106 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7172 u64 64),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5067,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2660,Z6260,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3878,Z7620,(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2048 8),(R (R Z5626 u39 39) u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2872,Z6564,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z497 76),Z4246,(R Z7795 u64 64),(R u76 Z497 76)⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3061 60),Z6774,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4522 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5388 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6008,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z6948,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7347,(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),Z5088,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1859 108),Z5545,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2743,Z6380,Z2743,Z2743⟩⟩,⟨⟨(R Z295 u72 72),Z4134,Z7708,(R Z295 u72 72)⟩,⟨Z1333,(R Z5199 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,Z6610,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z539 76),(R Z4285 u84 84),Z7835,(R u76 Z539 76)⟩,⟨(R u76 Z1451 76),Z5296,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2324 109),Z5796,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,Z6829,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4560 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6050,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3496,Z7011,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,Z7519,(R u1 Z90 1)⟩,⟨Z1161,Z5113,Z1161,Z1161⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨Z2780,Z6426,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z354 8),Z4174,Z7733,(R u8 Z354 8)⟩,⟨Z1359,Z5220,Z1359,Z1359⟩,⟨Z2182,(R (R Z5683 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z6676,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z594 76),Z4354,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1489 93),(R Z5340 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3306,Z6851,Z3306,Z3306⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4624 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6100 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7082,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7564,(R u65 Z128 65)⟩,⟨Z1193,Z5139,Z1193,Z1193⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u127 127),Z6518,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4219,(R Z7762 u64 64),(R u65 Z440 65)⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨Z2241,(R (R Z5726 u39 39) u103 103),Z2241,Z2241⟩,⟨(R u60 Z3003 60),Z6713,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z5966,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R Z6877 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z986 u84 84),Z4666,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R (R Z5483 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R Z6168 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3591,Z7128,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7137,(R u1 Z5 1)⟩,⟨Z997,Z4695,Z997,Z997⟩,⟨(R Z1812 u103 103),Z5490,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2616 113),Z6202,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3860,Z7583,(R u8 Z147 8)⟩,⟨(R u88 Z1242 88),(R (R Z5149 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1973,Z5610,Z1973,Z1973⟩,⟨Z2843,Z6534,Z2843,Z2843⟩⟩,⟨⟨Z465,Z4226,Z7771,Z465⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5734,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u63 Z3012 63),Z6729,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z714,Z4451,Z714,Z714⟩,⟨(R u93 Z1527 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5978,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,Z7270,(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z5074 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5527,Z1845,Z1845⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6292 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z3883,Z7628,Z247⟩,⟨Z1307,Z5176,Z1307,Z1307⟩,⟨Z2068,Z5633,Z2068,Z2068⟩,⟨Z2877,Z6578,Z2877,Z2877⟩⟩,⟨⟨Z502,(R Z4258 u84 84),Z7806,Z502⟩,⟨Z1418,Z5280,Z1418,Z1418⟩,⟨(R u109 Z2313 109),Z5772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6800,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z4528,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1565 29),(R Z5397 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6018,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7395,(R u65 Z64 65)⟩,⟨Z1131,Z5096,Z1131,Z1131⟩,⟨(R u108 Z1864 108),Z5554,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2755,Z6389,Z2755,Z2755⟩⟩,⟨⟨Z300,Z4152,Z7719,Z300⟩,⟨Z1346,(R Z5204 u84 84),Z1346,Z1346⟩,⟨Z2156,(R (R Z5664 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z6626 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4300 u84 84),Z7840,(R u76 Z545 76)⟩,⟨(R u29 Z1471 29),Z5308,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z5803,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3207,Z6836,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4589 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),Z5439,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7022,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,Z7540,(R u1 Z101 1)⟩,⟨(R Z1172 u24 24),Z5121,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z5588,Z1948,Z1948⟩,⟨Z2785,Z6436,Z2785,Z2785⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4190 u84 84),Z7742,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1375,(R (R Z5227 u39 39) u103 103),Z1375,Z1375⟩,⟨(R Z2211 u44 44),Z5694,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2990,(R Z6688 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z605 76),Z4374,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1494 93),(R Z5347 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),Z5848,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3314 u127 127),Z6858,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z941,(R (R Z4631 u39 39) u103 103),Z941,Z941⟩,⟨Z1736,(R (R Z5465 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6132,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,Z7089,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7151 u64 64),(R u65 Z19 65)⟩,⟨Z1004,Z5059,Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5499,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 Z2637 60),Z6224,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3866,(R Z7587 u64 64),(R Z165 u12 12)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5157 u39 39) u103 103),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨(R (R Z2864 u24 24) u64 64),Z6546,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z481 u12 12),Z4231,Z7782,(R Z481 u12 12)⟩,⟨Z1403,Z5256,Z1403,Z1403⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5753 u39 39) u103 103),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6742,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4470,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5378 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2472 108),Z5990,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3395,Z6895,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7289 u64 64),(R u1 Z36 1)⟩,⟨Z1095,(R Z5079 u84 84),Z1095,Z1095⟩,⟨Z1851,Z5533,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z4122,Z7688,Z267⟩,⟨Z1322,Z5188,Z1322,Z1322⟩,⟨(R (R Z2079 u72 72) u103 103),Z5639,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u88 Z2881 88),Z6588,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z525,(R Z4270 u84 84),(R Z7811 u64 64),Z525⟩,⟨(R u60 Z1426 60),(R (R Z5286 u39 39) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z5781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6807,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z787 16),Z4536,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5403 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6026 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,Z6984,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7495,(R u65 Z68 65)⟩,⟨(R u88 Z1135 88),Z5103,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1920 u103 103),(R (R Z5561 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z6400 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z343,(R (R Z4159 u39 39) u103 103),Z7725,Z343⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨(R Z2160 u44 44),Z5670,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z2947 60),Z6660,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z550,Z4326,Z7846,Z550⟩,⟨(R u29 Z1477 29),(R Z5318 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6840,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z896,Z4595,Z896,Z896⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5446 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6078,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3527,Z7029,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7544,(R u65 Z115 65)⟩,⟨(R u88 Z1179 88),Z5127,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,Z5592,Z1953,Z1953⟩,⟨(R u63 Z2796 63),(R Z6448 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4202,Z7746,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1381,Z5233,Z1381,Z1381⟩,⟨(R u108 Z2220 108),Z5712,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2995 u124 124),Z6702,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4395,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z5874,Z2382,Z2382⟩,⟨Z3319,Z6869,Z3319,Z3319⟩⟩,⟨⟨Z962,(R (R Z4636 u39 39) u103 103),Z962,Z962⟩,⟨Z1751,Z5471,Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6146,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3572,(R Z7094 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7167,(R u65 Z23 65)⟩,⟨(R Z1011 u24 24),Z5064,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,(R (R Z5513 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2647,Z6244,Z2647,Z2647⟩⟩,⟨⟨Z194,Z3875,Z7608,Z194⟩,⟨(R u29 Z1261 29),Z5161,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2045 8),Z5621,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2868,Z6556,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z489 76),Z4238,Z7789,(R u76 Z489 76)⟩,⟨Z1409,Z5262,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3051 u127 127),Z6761,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z750,Z4516,Z750,Z750⟩,⟨(R u93 Z1535 93),(R Z5384 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5998,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3418,Z6909,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7312,(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),(R Z5083 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1856,Z5538,Z1856,Z1856⟩,⟨Z2734,Z6370,Z2734,Z2734⟩⟩,⟨⟨Z291,(R Z4128 u84 84),Z7703,Z291⟩,⟨Z1329,(R Z5196 u84 84),Z1329,Z1329⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u88 Z2885 88),(R Z6600 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4280 u84 84),Z7815,(R Z534 u12 12)⟩,⟨Z1440,Z5292,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R (R Z5791 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6813,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4553,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1590 93),Z5422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6036,Z2522,Z2522⟩,⟨Z3491,Z6993,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z7514,Z87⟩,⟨Z1140,Z5108,Z1140,Z1140⟩,⟨Z1934,Z5567,Z1934,Z1934⟩,⟨Z2776,Z6416,Z2776,Z2776⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4168,Z7730,(R (R Z350 u72 72) u103 103)⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨(R u108 Z2176 108),(R (R Z5680 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u60 Z2958 60),Z6668,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z558,(R (R Z4338 u39 39) u103 103),(R Z7851 u64 64),Z558⟩,⟨(R u93 Z1486 93),(R Z5330 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6847 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6086,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3533,Z7039,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R Z7556 u64 64),(R u65 Z125 65)⟩,⟨(R u88 Z1184 88),Z5132,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,Z5598,Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),Z6510,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4210,Z7757,(R u1 Z420 1)⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨(R u108 Z2225 108),Z5721,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4427,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5359 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5960,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3326,(R Z6873 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z983 u84 84),Z4650,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z6154,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3579,Z7122,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7207,(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),Z5068,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,Z5522,Z1830,Z1830⟩,⟨(R Z2675 u124 124),Z6264,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,Z7621,(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2049 8),(R (R Z5627 u39 39) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u88 Z2873 88),(R Z6566 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z498 76),Z4247,(R Z7796 u64 64),(R u76 Z498 76)⟩,⟨Z1413,(R (R Z5269 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2305 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3067 60),Z6776,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4523 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6010,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z6951,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7371,(R u1 Z44 1)⟩,⟨(R u88 Z1122 88),Z5089,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1860,Z5546,Z1860,Z1860⟩,⟨Z2748,Z6382,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),Z4136,Z7709,(R Z296 u72 72)⟩,⟨Z1335,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z5657,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z6612,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4286 u84 84),(R Z7836 u64 64),(R u76 Z541 76)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5298,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z5797,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,Z6830,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4564,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5432,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6052,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3498,Z7012,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z7520,(R u1 Z91 1)⟩,⟨Z1167,Z5116,Z1167,Z1167⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨Z2781,Z6428,Z2781,Z2781⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4175,Z7735,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1360,Z5222,Z1360,Z1360⟩,⟨Z2187,(R (R Z5685 u39 39) u103 103),Z2187,Z2187⟩,⟨Z2965,Z6678,Z2965,Z2965⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4356,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1490 93),(R Z5341 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z5838,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3310,Z6853,Z3310,Z3310⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4625 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,Z7084,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨Z1200,(R (R Z5140 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u127 127),Z6520,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4220,Z7766,(R u65 Z446 65)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨(R u108 Z2269 108),(R (R Z5727 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6714,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4440 u39 39) u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1507 29),(R Z5366 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z5968,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,Z6879,Z3335,Z3335⟩⟩,⟨⟨Z988,Z4667,Z988,Z988⟩,⟨(R Z1786 u39 39),(R (R Z5484 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z6184,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3593,Z7129,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3617,Z7139,(R u1 Z11 1)⟩,⟨Z998,Z4703,Z998,Z998⟩,⟨(R Z1813 u103 103),Z5492,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2617 113),Z6204,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z153 8),Z3861,Z7584,(R u8 Z153 8)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5151,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1974,Z5611,Z1974,Z1974⟩,⟨Z2846,Z6536,Z2846,Z2846⟩⟩,⟨⟨Z476,Z4227,Z7772,Z476⟩,⟨Z1400,(R (R Z5250 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u108 Z2279 108),Z5736,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u63 Z3018 63),(R Z6730 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4454,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5375 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2466 108),Z5980,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7280,(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R Z5075 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1846 108),Z5528,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6349,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z261 8),Z3884,Z7630,(R u8 Z261 8)⟩,⟨Z1309,Z5179,Z1309,Z1309⟩,⟨Z2070,Z5634,Z2070,Z2070⟩,⟨Z2878,Z6580,Z2878,Z2878⟩⟩,⟨⟨Z504,(R Z4262 u84 84),(R Z7807 u64 64),Z504⟩,⟨(R u60 Z1420 60),Z5281,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z5774,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6801,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z4530,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5398 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),Z6020,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z6963,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7397 u64 64),(R u65 Z65 65)⟩,⟨(R u88 Z1132 88),Z5097,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1867,Z5557,Z1867,Z1867⟩,⟨Z2757,Z6392,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z302 8),Z4155,Z7720,(R u8 Z302 8)⟩,⟨Z1347,(R Z5206 u84 84),Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z5665,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6628 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4308 u84 84),(R Z7841 u64 64),(R u76 Z546 76)⟩,⟨(R u29 Z1473 29),(R Z5314 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z5807,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3208,Z6837,Z3208,Z3208⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),Z5441,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),Z6068,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3508,Z7024,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,Z7541,(R u1 Z102 1)⟩,⟨(R Z1173 u24 24),Z5122,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,Z5589,Z1949,Z1949⟩,⟨Z2786,Z6440,Z2786,Z2786⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4194,Z7743,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1376,Z5228,Z1376,Z1376⟩,⟨(R Z2212 u44 44),Z5698,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z6692,Z2991,Z2991⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4378,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1495 93),(R Z5350 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z5853,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6859,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z958,(R (R Z4632 u39 39) u103 103),Z958,Z958⟩,⟨Z1737,Z5466,Z1737,Z1737⟩,⟨(R u49 Z2579 49),Z6136,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3568,Z7091,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7160,(R u65 Z20 65)⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z6228,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u76 Z176 76),Z3868,Z7589,(R u76 Z176 76)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5158,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z2041,(R (R Z5617 u39 39) u103 103),Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),Z6548,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4232,Z7784,(R Z483 u12 12)⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨(R (R u108 Z2289 108) u124 124),Z5754,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6743,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z722,Z4487,Z722,Z722⟩,⟨(R u93 Z1532 93),(R Z5380 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2473 108),Z5992,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7291 u64 64),(R u1 Z37 1)⟩,⟨Z1102,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1102,Z1102⟩,⟨(R u108 Z1852 108),(R (R Z5534 u39 39) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2713 113),Z6360,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4123,Z7691,Z281⟩,⟨Z1323,(R Z5193 u84 84),Z1323,Z1323⟩,⟨(R (R Z2080 u72 72) u103 103),Z5643,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u88 Z2882 88),Z6592,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z531,(R Z4274 u84 84),Z7812,Z531⟩,⟨(R u60 Z1428 60),(R (R Z5287 u39 39) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),Z5784,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z6809,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4538,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1580 93),(R Z5404 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z6028 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3469,Z6987,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7496,(R u65 Z69 65)⟩,⟨(R u88 Z1136 88),Z5104,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,(R (R Z5562 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2771,Z6406,Z2771,Z2771⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4160 u39 39) u103 103),(R Z7726 u64 64),(R Z347 u72 72)⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R (R Z5672 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z2949 60),Z6662,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z551,Z4327,(R Z7847 u64 64),Z551⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5320 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2335 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6842,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z901,Z4596,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5447,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6080,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3528,(R Z7030 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R Z7545 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1180 88),Z5128,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z5593,Z1954,Z1954⟩,⟨(R u63 Z2802 63),Z6496,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4203,(R Z7747 u64 64),(R (R u8 Z376 8) u24 24)⟩,⟨Z1382,Z5235,Z1382,Z1382⟩,⟨(R u108 Z2221 108),(R (R Z5717 u39 39) u103 103),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R Z2996 u124 124),Z6704,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4402,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5356 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z5954,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,Z6870,Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R Z4642 u39 39) u103 103),Z979,Z979⟩,⟨Z1756,(R (R Z5473 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6148,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3574,Z7096,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7169 u64 64),(R u65 Z24 65)⟩,⟨(R Z1015 u24 24),(R (R Z5065 u39 39) u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5515,Z1824,Z1824⟩,⟨(R u60 Z2648 60),Z6252,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7611 u64 64),(R u1 Z195 1)⟩,⟨Z1278,Z5163,Z1278,Z1278⟩,⟨(R u8 Z2046 8),Z5623,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u88 Z2870 88),Z6560,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z491,Z4239,(R Z7790 u64 64),Z491⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R u45 Z2301 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3054 60),Z6766,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z767,Z4518,Z767,Z767⟩,⟨(R u93 Z1536 93),(R Z5385 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6000,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3422,Z6911,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,Z7318,(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R Z5084 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1857,Z5540,Z1857,Z1857⟩,⟨Z2736,Z6372,Z2736,Z2736⟩⟩,⟨⟨Z293,Z4131,Z7706,Z293⟩,⟨Z1330,(R Z5197 u84 84),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2886 88),Z6606,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7816 u64 64),(R Z536 u12 12)⟩,⟨(R u76 Z1442 76),Z5293,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2322 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z6815,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z4556,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u93 Z1591 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6038,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3493,Z7004,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7516,Z88⟩,⟨Z1146,Z5110,Z1146,Z1146⟩,⟨Z1936,Z5568,Z1936,Z1936⟩,⟨Z2777,Z6418,Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4170,(R Z7731 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1357,Z5217,Z1357,Z1357⟩,⟨(R u108 Z2177 108),(R (R Z5681 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u60 Z2959 60),(R Z6672 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z564,(R (R Z4340 u39 39) u103 103),(R Z7852 u64 64),Z564⟩,⟨(R u93 Z1487 93),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R (R Z5828 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3304,Z6848,Z3304,Z3304⟩⟩,⟨⟨Z929,Z4615,Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6088,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3536,Z7054,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z7559,(R u65 Z126 65)⟩,⟨Z1186,Z5133,Z1186,Z1186⟩,⟨Z1962,Z5599,Z1962,Z1962⟩,⟨(R Z2835 u127 127),Z6512,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4211,(R Z7758 u64 64),(R u1 Z421 1)⟩,⟨Z1386,(R (R Z5239 u39 39) u103 103),Z1386,Z1386⟩,⟨Z2231,Z5723,Z2231,Z2231⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6709 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4432,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5361 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z5962,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,Z6875,Z3327,Z3327⟩⟩,⟨⟨(R Z984 u84 84),Z4651,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1762,(R (R Z5481 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z6156,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3585,Z7125,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7240,(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),Z5069,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R (R Z5524 u39 39) u103 103),Z1831,Z1831⟩,⟨(R (R Z2676 u84 84) u124 124),Z6270,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7622 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2050 8),(R (R Z5628 u39 39) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2874,(R Z6568 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z499 76),Z4248,Z7803,(R u76 Z499 76)⟩,⟨Z1414,(R (R Z5277 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z5768,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6793,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4524 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6012,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z6956,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7373,(R u1 Z45 1)⟩,⟨(R u88 Z1124 88),Z5090,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1861 108),Z5547,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2749,Z6384,Z2749,Z2749⟩⟩,⟨⟨(R Z297 u72 72),Z4144,Z7710,(R Z297 u72 72)⟩,⟨Z1342,(R Z5201 u84 84),Z1342,Z1342⟩,⟨(R u109 Z2122 109),Z5658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z6616,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4288 u84 84),Z7837,(R u76 Z542 76)⟩,⟨(R u29 Z1468 29),Z5299,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z5798,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3197,Z6831,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4568,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1637 88),Z5434,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2527 49),Z6058,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3500,Z7013,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7521 u64 64),(R u1 Z92 1)⟩,⟨(R Z1169 u24 24),Z5118,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1945,Z5579,Z1945,Z1945⟩,⟨Z2782,Z6430,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z357 8),Z4176,Z7736,(R u8 Z357 8)⟩,⟨Z1368,Z5223,Z1368,Z1368⟩,⟨Z2189,Z5688,Z2189,Z2189⟩,⟨Z2978,Z6680,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z599 76),Z4362,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1491 93),(R Z5342 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),Z5839,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6854,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4627 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5460,Z1733,Z1733⟩,⟨Z2575,Z6120,Z2575,Z2575⟩,⟨Z3559,Z7085,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7566 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1229 88),Z5141,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1969,Z5604,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z6524,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4222 u39 39) u103 103),(R Z7767 u64 64),(R u65 Z447 65)⟩,⟨Z1393,Z5243,Z1393,Z1393⟩,⟨(R u108 Z2270 108),(R (R Z5728 u39 39) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6720,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z684 16),Z4442,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1508 29),(R Z5368 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5974,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,Z6881,Z3337,Z3337⟩⟩,⟨⟨Z991,Z4668,Z991,Z991⟩,⟨(R Z1788 u39 39),(R (R Z5486 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2613 113),Z6192,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3594,Z7131,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z7146,(R u1 Z15 1)⟩,⟨Z999,(R Z5057 u84 84),Z999,Z999⟩,⟨(R Z1814 u103 103),Z5494,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2626,Z6212,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z154 8),Z3863,Z7585,(R u8 Z154 8)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z5152,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1975,Z5612,Z1975,Z1975⟩,⟨Z2852,Z6538,Z2852,Z2852⟩⟩,⟨⟨Z478,Z4228,Z7774,Z478⟩,⟨Z1401,Z5252,Z1401,Z1401⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5745,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3045,Z6734,Z3045,Z3045⟩⟩,⟨⟨(R Z719 u80 80),Z4462,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5376 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u108 Z2467 108),Z5986,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7281,(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z5077 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z5530,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3885,(R Z7631 u64 64),(R u8 Z262 8)⟩,⟨Z1310,Z5183,Z1310,Z1310⟩,⟨Z2073,Z5636,Z2073,Z2073⟩,⟨(R u88 Z2879 88),Z6582,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z510,(R Z4266 u84 84),Z7809,Z510⟩,⟨(R u60 Z1422 60),Z5283,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),Z5777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4534,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5399 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,Z6966,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7490,(R u65 Z66 65)⟩,⟨(R u88 Z1133 88),Z5098,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1905 109),(R (R Z5559 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z6396,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z308 8),Z4156,Z7721,(R u8 Z308 8)⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R Z2158 u44 44),Z5666,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2934 113),Z6654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4314,(R Z7842 u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1474 29),(R Z5316 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z5809,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,(R Z6838 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z883,(R (R Z4592 u39 39) u103 103),Z883,Z883⟩,⟨(R Z1655 u80 80),Z5443,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6070,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3510,(R Z7026 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,Z7542,(R u1 Z103 1)⟩,⟨(R u88 Z1175 88),Z5123,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,(R (R Z5590 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2787,Z6444,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z366 8),Z4196,Z7744,(R u8 Z366 8)⟩,⟨Z1378,Z5229,Z1378,Z1378⟩,⟨(R u108 Z2217 108),Z5700,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2993 u124 124),Z6696,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4390 u39 39) u103 103),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1496 93),(R Z5353 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z5855,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z6861,Z3317,Z3317⟩⟩,⟨⟨Z959,(R (R Z4634 u39 39) u103 103),Z959,Z959⟩,⟨Z1749,Z5468,Z1749,Z1749⟩,⟨(R u49 Z2586 49),Z6138,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3569,Z7092,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7165,(R u65 Z21 65)⟩,⟨Z1009,Z5061,Z1009,Z1009⟩,⟨Z1819,Z5510,Z1819,Z1819⟩,⟨(R u60 Z2645 60),(R Z6230 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u76 Z182 76),Z3873,Z7597,(R u76 Z182 76)⟩,⟨Z1254,Z5159,Z1254,Z1254⟩,⟨(R u8 Z2043 8),Z5618,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6550,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z486 76),Z4234,Z7785,(R u76 Z486 76)⟩,⟨Z1407,(R (R Z5260 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5756,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3049 u124 124),Z6746,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨(R u93 Z1533 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2478 108),Z5994,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3413,(R Z6900 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7292 u64 64),(R u1 Z38 1)⟩,⟨Z1114,(R Z5081 u84 84),Z1114,Z1114⟩,⟨(R u108 Z1853 108),Z5535,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z4124,Z7694,Z282⟩,⟨Z1327,(R Z5194 u84 84),Z1327,Z1327⟩,⟨(R (R Z2081 u72 72) u103 103),Z5645,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2883,Z6596,Z2883,Z2883⟩⟩,⟨⟨Z532,(R Z4276 u84 84),Z7813,Z532⟩,⟨(R u60 Z1431 60),(R (R Z5288 u39 39) u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6810,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4547,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1581 93),(R Z5408 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z6990,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7498,(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),Z5106,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1925,(R (R Z5564 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2774,Z6408,Z2774,Z2774⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4164,Z7728,(R (R Z348 u72 72) u103 103)⟩,⟨Z1354,(R (R Z5214 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2164 108),Z5674,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z2950 60),Z6664,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z556,Z4332,(R Z7848 u64 64),Z556⟩,⟨(R u93 Z1484 93),(R Z5322 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z5823 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6843,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z906,Z4599,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5448,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6082,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3530,(R Z7035 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,Z7552,(R u65 Z117 65)⟩,⟨(R u88 Z1181 88),Z5129,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,Z5594,Z1956,Z1956⟩,⟨(R u63 Z2805 63),Z6500,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z406,Z4204,Z7754,Z406⟩,⟨Z1383,Z5236,Z1383,Z1383⟩,⟨(R u108 Z2223 108),Z5718,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2997,(R Z6705 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5357 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5956,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3323,Z6871,Z3323,Z3323⟩⟩,⟨⟨Z980,(R (R Z4643 u39 39) u103 103),Z980,Z980⟩,⟨Z1759,Z5474,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6150,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,Z7101,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7171 u64 64),(R u65 Z25 65)⟩,⟨Z1042,Z5066,Z1042,Z1042⟩,⟨Z1825,Z5516,Z1825,Z1825⟩,⟨Z2651,Z6256,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3877,Z7618,(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,(R (R Z5625 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2871,Z6562,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z496 76),Z4240,Z7794,(R u76 Z496 76)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3056 60),Z6770,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z771 u80 80),Z4519,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,(R Z5386 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6006,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3424,Z6915,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7323,(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R Z5086 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1858 108),(R (R Z5543 u39 39) u103 103),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2737,Z6378,Z2737,Z2737⟩⟩,⟨⟨(R Z294 u72 72),Z4132,Z7707,(R Z294 u72 72)⟩,⟨Z1332,(R Z5198 u84 84),Z1332,Z1332⟩,⟨(R u45 Z2095 45),(R (R Z5655 u39 39) u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2887,Z6608,Z2887,Z2887⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z7817 u64 64),(R Z537 u12 12)⟩,⟨(R u76 Z1445 76),Z5294,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2323 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3183 u61 61),(R Z6817 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4559 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5424,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6049,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7010,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7517,(R u1 Z89 1)⟩,⟨Z1148,Z5111,Z1148,Z1148⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨Z2778,Z6420,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u103 103),Z4172,(R Z7732 u64 64),(R Z352 u103 103)⟩,⟨Z1358,Z5218,Z1358,Z1358⟩,⟨(R u108 Z2178 108),(R (R Z5682 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z2961 60),Z6674,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4351,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1488 93),(R Z5335 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3305,Z6850,Z3305,Z3305⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4623 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5456 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6092,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3538,Z7066,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7560 u64 64),(R u65 Z127 65)⟩,⟨Z1190,Z5136,Z1190,Z1190⟩,⟨Z1963,(R (R Z5600 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z2836 u103 103),Z6516,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4212,Z7761,(R u65 Z434 65)⟩,⟨Z1388,Z5240,Z1388,Z1388⟩,⟨Z2235,(R (R Z5725 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u60 Z3002 60),(R Z6712 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4434,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5363 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5964,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3328,Z6876,Z3328,Z3328⟩⟩,⟨⟨(R Z985 u84 84),Z4655,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1763,(R (R Z5482 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2604 113),(R Z6166 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3589,(R Z7127 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7255,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5071,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5525,Z1834,Z1834⟩,⟨(R Z2677 u84 84),Z6272,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7625,(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R (R Z5170 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2051 u39 39),(R (R Z5630 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2875 88),Z6570,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4254 u84 84),Z7804,(R u76 Z500 76)⟩,⟨Z1415,Z5278,Z1415,Z1415⟩,⟨(R u45 Z2308 45),Z5769,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6795,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z776,Z4526,Z776,Z776⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z6014,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3454,Z6957,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7376 u64 64),(R u65 Z62 65)⟩,⟨(R u88 Z1125 88),Z5093,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1862 108),(R (R Z5551 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2750,Z6386,Z2750,Z2750⟩⟩,⟨⟨Z298,Z4147,(R Z7711 u64 64),Z298⟩,⟨Z1343,(R Z5202 u84 84),Z1343,Z1343⟩,⟨Z2133,Z5659,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4296 u84 84),Z7838,(R u76 Z543 76)⟩,⟨(R u29 Z1469 29),Z5303,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z5800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3205,Z6833,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1641 88),Z5436,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2528 49),Z6060,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z7014,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,Z7523,(R u1 Z99 1)⟩,⟨(R Z1170 u24 24),(R (R Z5119 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1946,Z5582,Z1946,Z1946⟩,⟨Z2783,Z6432,Z2783,Z2783⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4183,Z7739,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨Z2209,Z5691,Z2209,Z2209⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4363,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1492 93),(R Z5343 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z5843,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z934,(R (R Z4628 u39 39) u103 103),Z934,Z934⟩,⟨Z1734,Z5462,Z1734,Z1734⟩,⟨(R u49 Z2576 49),Z6126,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3563,Z7086,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3858,Z7580,Z139⟩,⟨(R u88 Z1231 88),Z5143,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1971,Z5606,Z1971,Z1971⟩,⟨Z2840,Z6528,Z2840,Z2840⟩⟩,⟨⟨Z455,(R (R Z4223 u39 39) u103 103),(R Z7768 u64 64),Z455⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5730 u39 39) u103 103),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u60 Z3009 60),Z6723,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z686 16),Z4444,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1509 29),(R Z5371 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5976,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3339,(R Z6882 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z992,Z4687,Z992,Z992⟩,⟨Z1789,Z5488,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6196,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,Z7132,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34064 ok34064)
