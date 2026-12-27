import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8560172045895129923620) (lf 57349)) (node (lf 88255274414894044026257412) (lf 7084261378811794538524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 13690896460) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 129751499767816) (lf 876647) (lf 876647))) (node (node (lf 10268778631) (lf 774708756306296856) (lf 7969885253729721565240) (lf 10268778631)) (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 137998239399950) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 8560181039900245147660) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161207443) (lf 918829992434565166) (lf 140753863868496) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8265006130714777223212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 882795697320525860) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541484) (lf 140747421122580) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 48932092846089) (lf 6346382606463792283672) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548443) (lf 7379562419573154644020) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 972886381565771846) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 15838576688) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 1153030367398641702) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 7084333436405832597532) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 1130480481410842632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 7969876220142187741192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 10201096216) (lf 1153056756886061112) (lf 1155085)) (node (lf 131404458746023) (lf 8264952079822667284510) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 16845553686) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194637) (lf 118756785979406) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626117) (lf 900827140072210486) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 8855401020266358947884) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 137999850012710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443654372) (lf 135249997512726) (lf 16443654372) (lf 16443654372))) (node (node (lf 828746454143238280) (lf 7084324427007554584600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 123157382692916) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 138005084799056) (lf 1826971) (lf 1826971)) (node (lf 3490073) (lf 13153992772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 891820483057057840) (lf 10000375941)) (node (lf 15637880969) (lf 7379517370382741323804) (lf 15637880969) (lf 15637880969)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1153049057083326472) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 1080971123422527516) (lf 8781623064364780814404) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 112160789856286) (lf 7583834161) (lf 7583834161)) (node (lf 990904631520952460) (lf 11141341222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080994217999302828) (lf 675621311187435540) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 87421443301523) (lf 109956800512067) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 127553751547952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 1153049058022850582) (lf 7986913369) (lf 7986913369))) (node (node (lf 10478164998020038606860) (lf 7084360455804573614104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1130537662727225452) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 14496235600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1062968266563715120) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 8265060165114212745244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1130533258238197772) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 17181016076) (lf 7986798631) (lf 7986798631))) (node (node (lf 3288457225) (lf 10603749406) (lf 9076843028238220197958) (lf 3288457225)) (node (lf 64324987297813) (lf 8855220876281263800364) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 15838961772) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 828743699055116308) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6715326495144419672198) (lf 117660831105108) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 963865983540953134) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 140754334187576) (lf 5973385289) (lf 5973385289)) (node (lf 208914994659388) (lf 107763280150566) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 999886538786652302) (lf 7896107267041817853976) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 8265105220901695832128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 666607517010395144) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 134156257230956) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 8707836070477622345764) (lf 1204357)) (node (lf 12148056197) (lf 8855148809891132719132) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 7305658325498614562824) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 900803493190197272) (lf 1062950674377605176) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 8855211861385427648542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 1130533258372415502) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 1071933684510752780) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004497941) (lf 13087653934) (lf 1153051261475323992) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 900814489111822380) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 1130531060825522212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 9003056024455457079316) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 7379400274593406222360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 1130533262130511942) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 2097200) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 140748629082150) (lf 2483101701)) (node (lf 100617059360903) (lf 8264925057125391384604) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027664485213765386246) (lf 1130493675550572552) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258181) (lf 7969885227341442498568) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 9002902928456405270596) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 8855256897381701435422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947140) (lf 1130511268676403222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 135249460641806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810731505810817156) (lf 13087719478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 131952938975276) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 1130533259983028262) (lf 122610110881991) (lf 122610110881991)) (node (lf 134706416615604) (lf 828744798566744086) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 972878684850667656) (lf 8855211858086892765208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 864791189650931766) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 17181925456) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 130855037943876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 972886377069330480) (lf 13221666949)) (node (lf 1044936279761125512) (lf 7379562406379015110684) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 140754333794312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 90169349013516) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154370575) (lf 774708756708950046) (lf 1153049061109858372) (lf 3154370575)) (node (lf 12282405043) (lf 8265105202209998159902) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097415308) (lf 12349300792) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648379043718676526) (lf 101165002326036) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 100615985504407) (lf 13423108168) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7527136368864564609070) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 138004682096688) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 101166076067876) (lf 7986683961) (lf 7986683961))) (node (node (lf 846763051944411276) (lf 7084369463003828371480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 900825484228100160) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1130538762775740532) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 16375513168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 1099005860212703280) (lf 13355786375)) (node (lf 59926672416805) (lf 1008892084881096732) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 1130485979371716622) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 8560036924712169029644) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435924489) (lf 819749701120606252) (lf 1044953867785797712) (lf 5435924489)) (node (lf 101716973740181) (lf 7896017206044386557996) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 16375832692) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 1098959680723877908) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900678) (lf 688195) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 8265105211006091182126) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 138001863278660) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248944352) (lf 127554489745446) (lf 17248944352) (lf 17248944352))) (node (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 131954281152576) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348696) (lf 6124994647185017716744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 91264834207782) (lf 1204359)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 14362001492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 74772159791112) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 918841536568459288) (lf 9076770962947600744504) (lf 1006739467)) (node (lf 61026184060967) (lf 7084333437505344225310) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 1130494775867523092) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 82472901722126) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 98966985932852) (lf 1153055660595642472) (lf 83417800140907063963435012)) (node (lf 65424767508503) (lf 7896125292435443646508) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 1130538757407031332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 10066722838) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507029) (lf 6420178589958019465240) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056371) (lf 918833285667848244) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 140750777180230) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 118759604551736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 101160438923312) (lf 4630618117)) (node (lf 11208532105) (lf 7084360458003596869660) (lf 11208532105) (lf 11208532105)) (node (lf 14430052551) (lf 882790748243132424) (lf 14430052551) (lf 14430052551)) (node (lf 7315693605) (lf 1044909887320621064) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 918823944650850332) (lf 1044942872669454404) (lf 95118293049477)) (node (lf 3288719405) (lf 864777995511398430) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 1130522263792844822) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 828740400520232974) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 1008911880586788928) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 810743596075876398) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 138001057775664) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1098960780235505686) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286299) (lf 7379481339386699038744) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 8855337975369133785142) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130537661385048152) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 13288210502) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 118753162035248) (lf 1006706695)) (node (lf 3154485291) (lf 8265006121918684200988) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 918821190502998046) (lf 1062958370958999622) (lf 96217938911367)) (node (lf 16308953267) (lf 131951999451166) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 13288824902) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 118757188632596) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 112155823800387) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543157) (lf 8855301942174068244526) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 1130512370469748792) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 118758262374436) (lf 7047159865) (lf 7047159865))) (node (node (lf 8117414155484147122316) (lf 100065759117336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 918839882737614912) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 630578719991365640) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 129756868477016) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 7305793459875714990136) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 8855401011470265925660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502125765) (lf 747682759824424974) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225023080049508360) (lf 900814488306475052) (lf 1108004263508508752) (lf 1225023080049508360)) (node (lf 103916265447573) (lf 7527091331768779194412) (lf 103916265447573) (lf 103916265447573)) (node (lf 7584096337) (lf 2097179) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510992464) (lf 1153022669609173012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759301653) (lf 14362894422) (lf 31337759301653) (lf 31337759301653)) (node (lf 499739) (lf 123156980039726) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 1130531062973005892) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303352131776) (lf 135251071254566) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 10201235480) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 1080973869248577608) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345490649) (lf 91268592222216) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473729) (lf 17181884534) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 9076626837863919976486) (lf 1335435)) (node (lf 10847144907794593103878) (lf 8264916049926136627228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 8855446079352376918102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 963877532842246168) (lf 1153049060304551992) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 95668115193886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 85222083919892) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 9529851918) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626131) (lf 12080930868) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 1008900880974118956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 10066984982) (lf 958549) (lf 958549))) (node (node (lf 101715094446217) (lf 8855148807692109463576) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 12080283700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 138004279394384) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 134152767569976) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1071957873766367280) (lf 9463472261)) (node (lf 15637733513) (lf 8264952078723155656732) (lf 15637733513) (lf 15637733513)) (node (lf 15503909063) (lf 137997836746760) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 1107960283043332104) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 85767544659996) (lf 1107993268392165444) (lf 774704907278172292)) (node (lf 7583703087) (lf 105563719991326) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 1130537656955863062) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 972855590743834638) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 138001997414448) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 882787995705966614) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 8264925054926368129048) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 112162400469046) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 130855172161606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 134148203872304) (lf 2617368583)) (node (lf 15772000427) (lf 900805693018800156) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 882790748511567884) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 127552744914956) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 107212987596830) (lf 8560262136579375169606) (lf 783713206178758790)) (node (lf 64324987412517) (lf 7527055302971760164908) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855441318030) (lf 14496784472) (lf 130855441318030) (lf 130855441318030)) (node (lf 1080995317913796782) (lf 134150351650836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 1080976073842098252) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 109962840309806) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1130531062167699512) (lf 5973401625) (lf 5973401625)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 8265006119719660945432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 963875879145603136) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 666607514862911496) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 130857453863016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4899020807) (lf 3383707) (lf 8707746009480191049784) (lf 4899020807)) (node (lf 130303739125925) (lf 131951865233436) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 882790748645785614) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 882782498147827724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 11544059948) (lf 1108013059601662032) (lf 10134659219)) (node (lf 134702591025301) (lf 8855256905078282829868) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 8560181044298291658772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846103) (lf 16107462768) (lf 48932092846103) (lf 48932092846103)) (node (lf 11584834534455200006170) (lf 7527091336166825705524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159866687640) (lf 1130538759554515012) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260675) (lf 13288128560) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 131954818023496) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 108860778528776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 8707691955289546227748) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7969885242734605287460) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 7379409283991684235292) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 8265105227498765598796) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 810737553325326360) (lf 1153030368606601272) (lf 110511187370119)) (node (lf 1062952877763674276) (lf 774706002963824670) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906121) (lf 1130522263255973902) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175145191) (lf 972854491232206860) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161436819) (lf 963865983540641827) (lf 9003056061838852423768) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 8855301941074556616748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 891802896575283236) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663541480) (lf 8707836061681529323540) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10330428896601853558792) (lf 6420169582758764707864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056381) (lf 7527136372163099492404) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 1130522267014070342) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 15972810800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3391829) (lf 972868784883367974) (lf 1089541)) (node (lf 12282290311) (lf 7379481341585722294300) (lf 12282290311) (lf 12282290311)) (node (lf 1026932878448541828) (lf 1130485978969063432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 8560172030501967134728) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 13087473688) (lf 891820483728162884) (lf 3020136461)) (node (lf 131403384938639) (lf 98966650126366) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 127552879132686) (lf 7584194605) (lf 7584194605))) (node (node (lf 6641530511650192507012) (lf 1080963977066709046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 117659287601196) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1130522264866586662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 17181098006) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 972861642219094152) (lf 7527046284777389129752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 131953475846196) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 135250333057104) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 118760409858116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 107757508788272) (lf 11074117765)) (node (lf 101166211170440) (lf 7527091322972686172188) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453701) (lf 1130537656016338952) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 78074720927756) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707908) (lf 10940022812) (lf 9002983993249698086980) (lf 918828892453707908)) (node (lf 11216124835161333678124) (lf 963857187447930910) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062962225558880396) (lf 16845684774) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 109964249694280) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 8264961095818015064110) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 138004279394352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 1153055655092715542) (lf 7986913337) (lf 7986913337))) (node (node (lf 85837127663780156267462668) (lf 7379508360984463310872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 123157516910646) (lf 4362592287) (lf 4362592287)) (node (lf 761885) (lf 1130537662861443182) (lf 761885) (lf 761885)) (node (lf 3162407) (lf 15570108496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1098997064119550000) (lf 9597689991)) (node (lf 1417261) (lf 8855355975473992138780) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 1130534357749841932) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 6789140486433576091660) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435940873) (lf 13087522846) (lf 1153049061244076102) (lf 5435940873)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 16846258284) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 81369229557780) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 123158389325908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1008901980485746734) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 891820488761327684) (lf 48933972287513) (lf 48933972287513)) (node (lf 208914457788476) (lf 108862791794726) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 999903581552459926) (lf 8265042148516679974936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 117660629778496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 53332555800657) (lf 9002677715489687502856) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424567) (lf 135255768875116) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1153049058962374692) (lf 1335429)) (node (lf 15369412773) (lf 86871887822876) (lf 15369412773) (lf 15369412773)) (node (lf 42336097181701) (lf 131955086458956) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 747672310303211528) (lf 1876163) (lf 1876163))) (node (node (lf 13490004101) (lf 900827138058944536) (lf 1107986671322398776) (lf 13490004101)) (node (lf 1062952877763625100) (lf 94568603549726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258696) (lf 1130537656418992142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241481) (lf 8560262104693537964044) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 819754099167117364) (lf 9076897081329353392216) (lf 46731190542357)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1130533259848810532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1153049057888632852) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560971784) (lf 7526974227183351070744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056383) (lf 900818887158333492) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 1130534361642156102) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 9076770953051996094502) (lf 4630585349)) (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 1130494775062216712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 9076689904751377694788) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 100066161770526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 1130512368188047382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 17181032462) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 900825483422752832) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 6715425586424339398702) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653084887) (lf 1130537658029604902) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443539636) (lf 891795194289455126) (lf 16443539636) (lf 16443539636))) (node (node (lf 972878684850651272) (lf 94568200896536) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 8265006136212335362102) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1044953871208480856) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 134153572876356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 1098987168514752560) (lf 13221798021)) (node (lf 127555698213000) (lf 7527136358968959959068) (lf 127555698213000) (lf 127555698213000)) (node (lf 48933703852103) (lf 698139315498287116) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 9076897070334237114436) (lf 96217938911371)) (node (lf 12148170899) (lf 8855401012569777553438) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 16845832248) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 107762072190996) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543159) (lf 864786791604420654) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 138005084799024) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 107763145932836) (lf 7852597337) (lf 7852597337))) (node (node (lf 990878240020267148) (lf 819738700702728216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 123160135041180) (lf 140754334679156) (lf 123160135041180) (lf 123160135041180)) (node (lf 3326251) (lf 16509747280) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 1108013059601662000) (lf 10134610055)) (node (lf 59926672416781) (lf 1080949679992766492) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 10403037198) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 828739301008605196) (lf 15638257831) (lf 15638257831))) (node (node (lf 5436219405) (lf 864785697394393132) (lf 1062968266563715152) (lf 5436219405)) (node (lf 134702591025331) (lf 8264952087519248678956) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965261) (lf 16846323828) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 7231952420594004721684) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026205551422750854) (lf 1597524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 8855401021365870575662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 972885282054144068) (lf 6510288921) (lf 6510288921)) (node (lf 17248944320) (lf 129753513033766) (lf 17248944320) (lf 17248944320))) (node (node (lf 319523) (lf 963853888913047576) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 8855355999663247949896) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 17181818990) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1098969576328527910) (lf 1335431)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 1080987063388209236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 972852292208689160) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 89620398899224) (lf 1153040264211398712) (lf 2885787659)) (node (lf 61026184060943) (lf 783713202218582046) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 1130504671472320532) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 675618012652552206) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980840614172431630340) (lf 1008905283517022260) (lf 1153056760107286632) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 8265060173910305767468) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 137999849750566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16309182643) (lf 101165136543766) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 6715326495137909162008) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 8855355988668131672116) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 140754334302278) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 127555697705016) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 972878680487821360) (lf 2483200005)) (node (lf 15637733541) (lf 7379508363183486566428) (lf 15637733541) (lf 15637733541)) (node (lf 15503794375) (lf 1130511267736879112) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 1062924286098538504) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 918820090991370268) (lf 1062957271447371844) (lf 112710479093893)) (node (lf 62125695688749) (lf 7896071241543333707806) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 1130531059885998102) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 828740402130911246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 1008913531800387648) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 7896017207143898185774) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 107762541953072) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 1107967979624464406) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 7527055291976643887128) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130538760896692312) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 118760544075846) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3162479) (lf 127550328799280) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 137998104920076) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 108861046964236) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 918841536971112478) (lf 1098987168514834502) (lf 10671480967)) (node (lf 16308920467) (lf 6715398563727063498796) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 16845946950) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 127553281785876) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 112163272949836) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 105564793733166) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 101165472284728) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338862694456) (lf 129753378816036) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1302559) (lf 7379562404179991855128) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7896125303430559924288) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 134154915053656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 882806687403638840) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 85221681004558) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7231952416195958210572) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023082331226124) (lf 918828892922937388) (lf 140751984590928) (lf 1225023082331226124)) (node (lf 134702859493557) (lf 819749695819005996) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078755400) (lf 2097307) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510795824) (lf 7305793440084505690132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48929945346069) (lf 15033720928) (lf 48929945346069) (lf 48929945346069)) (node (lf 516147) (lf 131953073193006) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 1130533261996294212) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 17181229094) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 13422461000) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345474265) (lf 9127198728) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506497) (lf 828752495148138532) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 882796791798988838) (lf 1597579)) (node (lf 10847144912192639614982) (lf 8855211860285916020764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878649893058) (lf 123159664394326) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 96218744414351) (lf 7084360459103108497438) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772246155) (lf 1130531059751780372) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 101164599672846) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 1080958476085788716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 891803996086911014) (lf 65426915254295) (lf 65426915254295)) (node (lf 958517) (lf 118757322850326) (lf 958517) (lf 958517))) (node (node (lf 119307280490633) (lf 86871619387416) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 138004547862608) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 135252279214136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 1098979471933243440) (lf 10000343173)) (node (lf 12416491657) (lf 8855247889082935050268) (lf 12416491657) (lf 12416491657)) (node (lf 14430036103) (lf 1130522262853320712) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 140746615816200) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 107212853379100) (lf 140750642348100) (lf 918820095354028164)) (node (lf 4362477613) (lf 900806792530427934) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1130538756467507222) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 140747018469390) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 30238650327047) (lf 13087801408) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 10402529328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805122822326) (lf 972859988790345750) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10478020865789331144716) (lf 8855220865286147522584) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 1008906378532257846) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 1130538761970434152) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 134153707094086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 135247849717808) (lf 4764852231)) (node (lf 11745452171) (lf 8265042150715703230492) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 129751768203276) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739465) (lf 1080953531370700830) (lf 9002983994349209714758) (lf 1006739465)) (node (lf 31339638464533) (lf 783720898799976492) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783528078) (lf 16846094424) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 135249863294996) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 13691543628) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7896125293534955274286) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1130534360702631992) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 8855301930079440338968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 1008911876090396736) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 6789068426640514777096) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 134155988795496) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133852209159) (lf 734172511369134104) (lf 9002893914660080746552) (lf 40133852209159)) (node (lf 130303739125901) (lf 6420241643651337650206) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7969876222341210996748) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 13087637548) (lf 140753058463824) (lf 12013707411)) (node (lf 134702859460757) (lf 100067101294636) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 90170355744804) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1153030366190682132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759285257) (lf 16107044931) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 819754093865517108) (lf 1564861) (lf 1564861)) (node (lf 119311374549144) (lf 140754334285892) (lf 119311374549144) (lf 119311374549144)) (node (lf 3350935) (lf 655408) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599370608674) (lf 131951596797976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 963882476215369804) (lf 614467) (lf 614467)) (node (lf 140752589668572) (lf 9127460872) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 9002839860469435924516) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 8560181053094384680996) (lf 1106053)) (node (lf 11611185285) (lf 711654508668895260) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 117661435084876) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 135249057988616) (lf 1892581) (lf 1892581))) (node (node (lf 13490004103) (lf 819744752580083736) (lf 972878680488017976) (lf 13490004103)) (node (lf 1062944631225090188) (lf 7895981169550786134046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258756) (lf 1044920335231418382) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257865) (lf 1044912086343876620) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 9076843038133824847960) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 105564659515436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 1130512369127571492) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525096) (lf 9002983966861419020308) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10330573011789929414664) (lf 6715317487938654404632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564851) (lf 864790090139303988) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 1044943975603830854) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 16375513136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1044926379995037734) (lf 872488965)) (node (lf 15503646887) (lf 783712102706954268) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 10402988040) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 774708756574732316) (lf 7969885260326791331908) (lf 5167620109)) (node (lf 855780147877691534) (lf 7084369466302363254814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 137998776008726) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 130851414065166) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702645114753925252) (lf 12215148598) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 8855446056262632734764) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1044926383417786406) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654324) (lf 747680004737122326) (lf 16443654324) (lf 16443654324))) (node (node (lf 972878684850667668) (lf 774702704428941336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 7379562420672666271798) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 138005219033168) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 127556503011396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 972885277557686320) (lf 13221601413)) (node (lf 127555698213028) (lf 8264961085922410414108) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964805) (lf 1130538755527983112) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 666609713886167052) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 10469531676) (lf 1153040265016705092) (lf 1171471)) (node (lf 1466419) (lf 1080950779504394270) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464460) (lf 1269808) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995246) (lf 91269397528596) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118207768879251) (lf 1080973872671359048) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 8855256906177794457646) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 138004547862576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 91270471270436) (lf 7986815065) (lf 7986815065))) (node (node (lf 103914386137229) (lf 8264952076524132401176) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130538762373087342) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 15838576720) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1108004263508508720) (lf 10134560903)) (node (lf 26941055131685) (lf 112160655638556) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852041) (lf 1098963530625744908) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 7969732107153134878732) (lf 16040927463) (lf 16040927463))) (node (node (lf 5436219407) (lf 783720904101576748) (lf 9076897071433748742214) (lf 5436219407)) (node (lf 93091568025198314593337364) (lf 6715425585324827770924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 15973179502) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913457) (lf 972858889278455828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551489900690) (lf 131948912214083) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 1080959575597416494) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973385241) (lf 1130512371275055172) (lf 5973385241) (lf 5973385241)) (node (lf 1711431637323710524) (lf 11140726822) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 999903581552459918) (lf 8855337958876459368472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 8855446067257749012544) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 1153002877594271752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 17181802604) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1153055656032239652) (lf 1597573)) (node (lf 99517413499013) (lf 6420241642551826022428) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 1008923970718318676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 882780298319101960) (lf 1876131) (lf 1876131))) (node (node (lf 13490135177) (lf 918823944382414872) (lf 8560262128882793775160) (lf 13490135177)) (node (lf 1433647) (lf 6641611579735509680158) (lf 1433647) (lf 1433647)) (node (lf 1044953874296242312) (lf 1130538755930636302) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145161) (lf 8707836057283482812428) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 1153055659521900632) (lf 46732801155093)) (node (lf 31339772698647) (lf 109962706092076) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1130534359360454692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1153055654958497812) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 8264843990133075312664) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466539) (lf 8855337974269622157364) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 1130537660177088582) (lf 680011) (lf 680011)) (node (lf 3375377) (lf 108863999754296) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1153049059096592422) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 95667980976156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 137997836484616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1153030365385375752) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 1153030369411907652) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 7379562407478526738462) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827885064449117683724) (lf 85222218137622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 738668407435853838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810733705035423876) (lf 918839888039215168) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802102669463) (lf 7084360467899201519662) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 1130538757541249062) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 82468741185558) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 6715398552731947221016) (lf 237595) (lf 237595)) (node (lf 499757) (lf 8855301946572114755638) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 1130531064315183192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 135253084520516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 1107994367903711280) (lf 7231862348606289805445)) (node (lf 127555698196616) (lf 864776895999770652) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729796874311) (lf 10403020812) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 9395634188) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 819744752982736926) (lf 972886377069412422) (lf 10671480971)) (node (lf 16308936883) (lf 117658348077086) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 13154607172) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 108861583835156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615582834823) (lf 13423370312) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 7896071250339426730030) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 138005219033136) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 108862657576996) (lf 7852597305) (lf 7852597305))) (node (node (lf 990895282651873428) (lf 7896026202248525037592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 8855337980866691924032) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 140754334695542) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 2097232) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 140753058463792) (lf 11208351879)) (node (lf 59926403915789) (lf 10469670940) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 16845488142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 76971183046668) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219401) (lf 878307491996762156) (lf 1071975465952673872) (lf 5436219401)) (node (lf 134702322573461) (lf 8855247897879028072492) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 16510050422) (lf 6510223433) (lf 6510223433)) (node (lf 62129722499121) (lf 7305739396888977145876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 117659421818926) (lf 516157) (lf 516157)) (node (lf 5973286937) (lf 1130522266879852612) (lf 5973286937) (lf 5973286937)) (node (lf 17248813248) (lf 130853024677926) (lf 17248813248) (lf 17248813248))) (node (node (lf 352291) (lf 1008889885857841176) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 112163608428616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457315920) (lf 675614716265152520) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 135256305746036) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1107976775717486630) (lf 1597575)) (node (lf 10846928735012479320070) (lf 774704903452196892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 15033172052) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 83568521404440) (lf 9003056044246666379320) (lf 9597722763)) (node (lf 61026049777679) (lf 7895990176750040891422) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 882790749048438804) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 1008913530995081268) (lf 1153056760912593012) (lf 86321931657363)) (node (lf 65424633258023) (lf 8855355984270085161004) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130504672680280102) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 107762206408726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507017) (lf 7084261376612771282968) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056363) (lf 112162266251316) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 118757658394704) (lf 1810635) (lf 1810635)) (node (lf 3277077) (lf 129754720993336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 1044936275599491120) (lf 4630683653)) (node (lf 12416508041) (lf 7527082315773431414812) (lf 12416508041) (lf 12416508041)) (node (lf 13490512007) (lf 1130512367248523272) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1071931485487497224) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 1071964470836330564) (lf 112711552835717)) (node (lf 4362477615) (lf 8265006123018195828766) (lf 4362477615) (lf 4362477615)) (node (lf 130305886871693) (lf 1130533258909286422) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057627309) (lf 882783597659455502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238247673863) (lf 1080969474624847936) (lf 30238247673863) (lf 30238247673863)) (node (lf 7010591510958326464662) (lf 8264952088618760306734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 138001863180336) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259766) (lf 828744800177422358) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 783709903683698712) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 918834385179476022) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1130533264412213352) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 127556637229126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 129749620490288) (lf 2617319431)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 828747552983023628) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 9395896332) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 89620801552414) (lf 1107994367903793222) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 7084333445201925619756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528134) (lf 1269840) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 129752305074196) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 963882483530252364) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 900815588623450158) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 138001057972280) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338057388088) (lf 130852890460196) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10551816850382935736334) (lf 864774696976515096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 8855355995265201438784) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 6789041405042750504968) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 135254426697816) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 7969876246530466807864) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 8855446047466539712540) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 110514274869385) (lf 137998239137806) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 828739302619283468) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225023082331209736) (lf 1080958479508570156) (lf 1062977062656868432) (lf 1225023082331209736)) (node (lf 101716973625493) (lf 7896026213243641315372) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 2097403) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 882786896194338836) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 31337759301641) (lf 15033172035) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 7084369478396991160372) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 1130534361507938372) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162371) (lf 12348489776) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 117657945423896) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 117661166649416) (lf 140750441906360) (lf 140750441906360)) (node (lf 1153045214564942040) (lf 101164197019656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 972867685371478052) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 7969876236634862157862) (lf 1335443)) (node (lf 12282355879) (lf 94568469331996) (lf 12282355879) (lf 12282355879)) (node (lf 918844288368394372) (lf 131955757547606) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 1080953530968047640) (lf 9076897063737167347768) (lf 13624270987)) (node (lf 131403384971407) (lf 7379508364282998194206) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1130537656821645332) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 108861181181966) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 11543412780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 127553416003606) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007061) (lf 6420241640352802766872) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 8855401024664405458996) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 130852286480464) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 17181376568) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 1107986671322202160) (lf 11074084997)) (node (lf 15637880997) (lf 98966515908636) (lf 15637880997) (lf 15637880997)) (node (lf 127008023044231) (lf 1130531058946473992) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241477) (lf 8560262102494514708488) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 1080953531236483100) (lf 8560262135479863541828) (lf 918828891447050372)) (node (lf 62126769446957) (lf 109961766567966) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960629901) (lf 11007123492) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 1153049057485979662) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47832447049751) (lf 918844286085726280) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 16844980272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 1098960780235767830) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164980977407000588) (lf 95667712540696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 12214501430) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 140753058881640) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 135253218738246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 17180524592) (lf 2617434119)) (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 137998105182220) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288457229) (lf 1080950779504255006) (lf 1153040265150922822) (lf 3288457229)) (node (lf 64325255864357) (lf 7895990184446622285868) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 15570526312) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 17181081620) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 13690830915) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 8265060175009817395246) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 1130537659237564472) (lf 6510288981) (lf 6510288981)) (node (lf 208914994790492) (lf 11140464678) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 105014031999119) (lf 105563317338136) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 1080969471202066496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 135255500439656) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899151881) (lf 702645109250031640) (lf 1153029269094957112) (lf 4899151881)) (node (lf 103915460010125) (lf 6715389548831227346974) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906181) (lf 891797947900542990) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 8560172032700990390284) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 1071986461069115472) (lf 14161191059)) (node (lf 134702322458773) (lf 864785692092792876) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 137999715532836) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 972858889278717972) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945329673) (lf 16107724912) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548467) (lf 8264961099116549947444) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 108862053679174) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 14496235568) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 6346391615862070296604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 1008918473160163404) (lf 680003) (lf 680003)) (node (lf 140752589668568) (lf 118756383326216) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 7305793448880598712356) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1138821) (lf 3227975) (lf 1153030367264423972) (lf 1138821)) (node (lf 15369347237) (lf 7895918118056491204636) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 8855446073854818779212) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 17180983304) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 864780748853870616) (lf 1044936275599687736) (lf 10268778629)) (node (lf 1062952877763674252) (lf 8264916051025648255006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 972888033719779464) (lf 1130531059349127182) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388489) (lf 1062926485121794060) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 11678277678) (lf 1153049062452035672) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7527172396562072010796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1153040261795479572) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988180) (lf 7084252369413516525592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1130531063107223622) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 16509747248) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1098969576328790054) (lf 1409359877)) (node (lf 15503515783) (lf 7895990175650529263644) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504451858498) (lf 16845438984) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852597349) (lf 891787498379329544) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167751181) (lf 783715955829489692) (lf 8560181070686570725444) (lf 5167751181)) (node (lf 1071961176664260774) (lf 8264961087021922041886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 1130504671606538262) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 134149948997646) (lf 7315497005) (lf 7315497005))) (node (node (lf 810733705035423890) (lf 12214362166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802505339063) (lf 123156845821996) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 1130531060959739942) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 7305658333195195957270) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7969822186296669536392) (lf 8264916047727113371672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 7527136373262611120182) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 17181139024) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 129755526299716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 1098986069003108400) (lf 11074183301)) (node (lf 127554490237064) (lf 100066027552796) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259987013) (lf 140747891343368) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 82472767504396) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497675) (lf 13087506460) (lf 9076843027138708570180) (lf 2080497675)) (node (lf 3691421747) (lf 10603888670) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 2056240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648379043718709294) (lf 9932505108) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 87421443301511) (lf 1080973869248479299) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 130852286480432) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 11006246948) (lf 7986815033) (lf 7986815033))) (node (node (lf 121506572181645) (lf 98966247473176) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309023) (lf 7527172407557188288576) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1108019656671526939) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 15972810832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 140751984590896) (lf 11208302727)) (node (lf 26941055082509) (lf 963856087936303132) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1130537656284774412) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 9002749775282748817420) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288440841) (lf 810742501865848876) (lf 1153055658313941062) (lf 3288440841)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 16846274670) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1062930883168043028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 1335380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 11677630510) (lf 12416622745) (lf 12416622745)) (node (lf 6510288969) (lf 107762542051396) (lf 6510288969) (lf 6510288969)) (node (lf 141303419248833) (lf 118758396592166) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8191210140077751713934) (lf 109961363914776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517712) (lf 82472499068936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 134156391448686) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 828753594659766310) (lf 1138823)) (node (lf 125906229502117) (lf 6715389547731715719196) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1080981565829988436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 891787497708060680) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 918817891968114712) (lf 9002983986652628320312) (lf 900803497552822404)) (node (lf 26941189316623) (lf 6715398556030482104350) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 1130493676355878932) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 666610813397794830) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 918833290969448500) (lf 9076897090125446414440) (lf 46732801187861)) (node (lf 65424767508519) (lf 918828887621337132) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 1130537657895387172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880275) (lf 91269531746326) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 85772107743256) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466523) (lf 109963242962996) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 1130538759688732742) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408145) (lf 12348686392) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1153055656166457382) (lf 2483134469)) (node (lf 12416508069) (lf 6715425576528734748700) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504384708614) (lf 1130504670667014152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 972852292208951304) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 900827138327379996) (lf 972885277557784644) (lf 112711552835723)) (node (lf 35737416622125) (lf 7527136360068471586846) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 137998776270870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 747675606690611214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 105558753960000) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7379508373079091216430) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 140754334040102) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 972859988790083606) (lf 7986798679) (lf 7986798679))) (node (node (lf 253979) (lf 7084333434206809341976) (lf 253979) (lf 253979)) (node (lf 499741) (lf 105565330604086) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 17181474884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3244397) (lf 140750776483888) (lf 1105927)) (node (lf 1400875) (lf 7896071240443822080028) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 738675560435449868) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 918823944785068062) (lf 1044943972181082182) (lf 11745222795)) (node (lf 12282388627) (lf 123155906297886) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 16845930564) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 9932767252) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879239) (lf 112161125466188) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 8265006131814288850990) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 1130511270958104632) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852466233) (lf 11006509092) (lf 7852466233) (lf 7852466233))) (node (node (lf 990895282651873420) (lf 8264961083723387158552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 76974940848136) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 127557845188696) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 140753863868464) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 8265105201110486532124) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485861384) (lf 738675560569667598) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 972854491231944716) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225005487863463944) (lf 900814494413422636) (lf 1098997064119550032) (lf 1225005487863463944)) (node (lf 103916265447589) (lf 98967589650476) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965257) (lf 16846340214) (lf 7583965257) (lf 7583965257)) (node (lf 62129454063665) (lf 9002839851673342902292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8855446057362144362542) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 1044942876092203076) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303352131776) (lf 134151559610406) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 417827) (lf 1080947480969510936) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1008916274136907848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323098192) (lf 90169080578056) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440961) (lf 17181868148) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 7969822193439333613606) (lf 1204363)) (node (lf 10847144912193109418018) (lf 7895981168451274506268) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 112713432342661) (lf 16107044948) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 828737103596027912) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 107212584943640) (lf 9076843020541638803512) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 8855220868584682405918) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 1130511268542185492) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 91268994875406) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 1080962877555081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 112161729380396) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 882796796832153638) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 711652309645639704) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056347) (lf 1008905279020630068) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 138003205521488) (lf 2056413) (lf 2056413)) (node (lf 3162391) (lf 130854232637496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1062950674377408560) (lf 4630814725)) (node (lf 15637880999) (lf 7896017197248293535772) (lf 15637880999) (lf 15637880999)) (node (lf 127008023060679) (lf 85221278613512) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 1098953083654373384) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 89620667334684) (lf 1098986069003206724) (lf 112711552966797)) (node (lf 62126769446959) (lf 8855301933377975222302) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629957) (lf 1130534358420930582) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1153030365788028942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447000599) (lf 12886237248) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 108862053597232) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928128694) (lf 9076626829067826954262) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 7895990173451506008088) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8265060179407863906358) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 3522847) (lf 129755660517446) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 130849266335792) (lf 4764803079)) (node (lf 11611234443) (lf 7527172387765978988572) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1130504670935449612) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 118756651761676) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 86867056287774) (lf 140750776565830) (lf 11745353871)) (node (lf 1482805) (lf 7379481350381815316524) (lf 1482805) (lf 1482805)) (node (lf 122059348295822) (lf 2056272) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 130851816718356) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 1080976068271767619) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 8265042160611307880494) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1130522266074546232) (lf 48934106505241) (lf 48934106505241)) (node (lf 1693417238545760312) (lf 134151425392676) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10551960965571011592206) (lf 7896071238244798824472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864796144030826654) (lf 112163071557696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843423) (lf 81372987424776) (lf 1843423) (lf 1843423)) (node (lf 3178801) (lf 17181638744) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539325) (lf 8560172056890246201400) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 123155772080156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 1130504671069667342) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 1080958476085649452) (lf 1071984262045827152) (lf 1543675923)) (node (lf 134702591025317) (lf 8264961094718503436332) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 747687708499165220) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 891794095449096212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 15033983072) (lf 48929945346057) (lf 48929945346057)) (node (lf 417835) (lf 7379517383576880857140) (lf 417835) (lf 417835)) (node (lf 123159866687688) (lf 1130537660042870852) (lf 123159866687688) (lf 123159866687688)) (node (lf 3187075) (lf 13153894448) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 8855446045267516456984) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 123709958095064) (lf 107761266884616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 1098968476816900132) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 8560172046994641551398) (lf 1597587)) (node (lf 11745419399) (lf 6641611578635998052380) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 882780299124572168) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 1153055657374416952) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 810734799982854174) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551710789) (lf 10403102742) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 9530114062) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 864791194952532022) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 8265105209906579554348) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 91269867634726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 134150485868566) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 6715389545532692463640) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 117659824472116) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 138004682096720) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 108864805060676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 140749836845104) (lf 13221568645)) (node (lf 15637717129) (lf 7084369465202851627036) (lf 15637717129) (lf 15637717129)) (node (lf 8486466154191170060422) (lf 1130533257969762312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1153040260990173192) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707914) (lf 1080949679992627228) (lf 8707836088069808390212) (lf 918828892453707914)) (node (lf 7583703085) (lf 918821191039942686) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097464516) (lf 16845668388) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 82473304375316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84023517546404981246148614) (lf 918844280247222339) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 819750795330633774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 138003205521456) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913385) (lf 140747555340310) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478164998020038606868) (lf 6715425574329711493144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 8265105215404137693238) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 1130534364192292972) (lf 761933) (lf 761933)) (node (lf 3309861) (lf 17181491270) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 1044953867785797680) (lf 4764917767)) (node (lf 15771984011) (lf 918820091528314908) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 972862741059141644) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 135249326424076) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435940877) (lf 10940039198) (lf 9003056051943247773766) (lf 5435940877)) (node (lf 64325255864341) (lf 8264925065921484406828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 16846225512) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 738671705970737172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 13691805772) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 112161863598126) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1130538758749208632) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994790460) (lf 101166210285606) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 855771350710796430) (lf 900803493995544600) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 12885590080) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 7305577260705321746440) (lf 1826975) (lf 1826975)) (node (lf 3506485) (lf 17181769832) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143286557491204) (lf 734173610880778264) (lf 891813886658396216) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 85221681266702) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161865) (lf 9002893890470824935436) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 1099009158747635792) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7896071249239915102252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771729391762) (lf 1130504672546062372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507124990184) (lf 1098959680724140052) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48932092846101) (lf 5829873772398985314328) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548459) (lf 100067638165556) (lf 1548459) (lf 1548459)) (node (lf 123159866572952) (lf 138001997496390) (lf 123159866572952) (lf 123159866572952)) (node (lf 3482023) (lf 15570108464) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 6641539521041959993372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 1080976068271833164) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 127552476479496) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 7969876235535350530084) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p35481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27406c527184a20a62937c64b042149b604a80b883cb0e041bd85d903c90c9e066802086470c9c1918398845b0f4c1ea822ca4d70f4419a52698c3e0082933c0f902c5499630286070db1498e32191928eef1ddc424526181f204a292fc09501b1415e2ed85aca0a7025405e473b8e121c9a39bc7370c221cea36ed05520ae1b748295161836645842d6525d87fe190c25d8422a4b707cc92cc6750459495e2e291fea37b0f348de52538b22494a92ac5d70bee494e2ca84d48bff0ffc2e2842283c7177c0f145fd8bfe16442fe47e390c61f8a928c73113a1493e1ff864708454936141828b04ae02ea8dbc3d5236d073e0d881cea49717642fb5249812a02ea8f6c1b7036202ea81ad1ed2069491e0fa82570041491689483690245490e187821a90070f341f547778eee200c215510b8026188284ec66308570fe4215441b87fe106a848d09d0e9a1d2c848509da13a1d44885524187f20184216523f87fe00fc211523d85920e62846c7430e82423291dc049024948e60f986710c4148de4238784a46b175c26b523380c647e2918c681043248be42388488faf219c3eb522d81d6397240ed211103948ae40188670f0948a639f8da4a44f119c2268c34a44b09541524c9d9aba0b6c64e522380c6135a910c509243f21c4412c863104948761ff847f240f00fc21052018c421d6438785aca3fb190437c86b9240e12dc25984bb0d7648743b592010be21cac39091fb07120e4c8fe521d8df21da28fec3b323fa4602386c70d0e41486e1a68355174948660f491a10401485e1e083dc90c321c43a9877d8efa218290ac5b50eb9103e1fb840e884f0fe421352138f724846433880283fb07a40fe520f80ca023a906c245049a087c047520b80c601a426b52098cca1a3a903d2070df2190435d86b90ed217c42f99209036a06dc1c483930b56130405a87210c22187430f86d900420354152807509ad482637c87690be617c48e68641096a1c848fdc75923f5481e37c86410d721da42e29200a40b0fdc3148459081d480e3208720a4031da48ffc5d70bed47f617b8280a3f71c2c2d651f984aa026c06c51f7a3ee03ac06e8e9ea3ef390c0728e54818703e409240bf817e001c061513f87a644fa8f7d1ef0bd147d60d783c7026207628efc3c123bd47ce1d686a70ec547c62f591ef87c2161642088430fe512c60d981e2895b12b42c284b0a26716c42ad85e4a0d716fc350913287eb148c096c82f0f65049e093800902590fce1fa837b07e5417e024841c8f3f218c3cf5035a0be40d43a4906aa3db47b4819874720c947b63a88745207947ae31e841aa3d318ac0fe51e781ce47960748f7aa3c714bc21f501985a20e6280bd0170e8a4062815c7510e8e40aa8f0c2c9066d477e1d183e0a3bb012409451dba3b6421484387452115476e8ed90e90e9243e28edc7510e8e43c28ecc0f902cd475e1ff81f1009600828eac643096e108a429c86710a5474e3dd884aa3a3192c025841e8fff20dc3ff47bb90d21eea8d3c0fb07311f0607c804705fa04a23bdc77b0f81027e0db809e8f5f469c3d751cf8cde19dc15351cd8b8a472e24884c08f6f081401047838f6e17ac3c18844a38347043d751c983e608b28e3c0ff02c1471607c8160a243171c89051c381ae0aaa8e0c879107146fe30b8722a37b095415551bb89a63ec28dcd1a90bd546de2ef81b301ae07928d2c1b1234946d60f98677045946ce1da83f0a34706c48d1479590aa1e52427c85f109d46c63848720a35f171426051ad90d21fea415c879105546ae3d2883a8f9f21bc3e751a990da20ea8d3c87910d520be3be882ea34b17248d1c3b5039d46863ff88370f7d467e1d99176a2471724891519d8fba218c3d3519b829606a28ccc25522c5465e3fd88691095465638d83a90ec1464e34a86baa3230954153518f8cce1a3a8c6c6050e69462e8c5874b0e9a3e428c5cf930e9e3f3a8c4cf991fa61d447ed51878f0221d28c2c0a10d3e45da42dc66d0e691dfe3bf885aa2af0eac8ab518390da45b28c0c3b307d545b61d3916ca2ff0da41f5517d86ca449a8bdc0b3039d45e60fa81f7073145de12a8286a2eb1d0c3a08f90a2e712542d6517186fe0a9a8b7c7410e7e3f3a8b6c5c30e361d828b5d14d07bd45a63f687a590de1e928b3d14d07b945961b58f74a2c7080c1db8280a2c304040f147db90de1f6a8afc403080a16b28aec54d09ee14328adc4f70a45216605a820d05111bd642c86f4a2b31a8c13951578b861a8c3b151558592454e12a83b7073145460d685c3037d453e1a8871b07ba1d7c8a6c86d0fd9452e1dc9149823a07328a3c1cf03960ee40945145858e0c728a1c361035145062e18760a27f06cc0a481e2a27b191c210513b8f72211e43387c28feb1e0c3fa46038eee211c30147d590ba1f5289cc3cd0ed51f4e43c87d2a26f03e4010513583660792899c6f30ec6216642c886d90de21b2898c7eb225f21e43d7512d81420a1a895c37d066d44a61b1912787620faa892c3b70505448e0d880b722430eec0e747ab87820e840d682af07c2028c3f981c10f031e043d5511f835a028c0e0911d81e63a263d2886f0f1d0f967438e6d0dc23a220e6c1b103990f8e1f2836d07c5446e0d685b7074206fa88cc1af0ba20f0c0ec45ef811a06aa2f6c5ef0b0217b288bc49709a9) (ReplayFast.packedGroup 6 0x4cee2e481caa6733d342218f4aa66f00c432a92e3266b4aa421653338b3a17da3fec7e70ff94cc62ec81e0a65f190c983530d807e01a4986532d80d24562995c03f265318f42104495892a027a681cd031a0a16b2993c5df03c148be251840ea00b465c9915001a45e4c8a7fed001200a11647fe457d8bae15f24f0c5510ad62782976c05925d94c9632b8218a64718a434053218cde10fa986c43f0c0a108297cd2a7256d4b8e2519204a00311342219000a3fb016c8fe52d7a3d2427294bc643083d2ec65d889e5068a2e3294ac0f923154a362cd85a309ad4a1e3b383f2a4ef176489a52318b8e072a8fed09d0cc60a3c8f4c80d0f920862801d1ff0bae4c627ffd1e92006110c7ff51e988ae112c7fe47958bae1caa001c7950005462e0b1816707a646262ef9134a2f719dc21f51598cd210fa8a3d1ff0bae4c3288fc06b250d215602a8854a11b06c48a3502b8756447a80bc657246121e631292e290df19b497c4867875a49da431c69523f9217e815901690bb0eb48ac4843a3164622420c3ff252d20de030928c906b018496b48338e7e4232418c1e923d106fe0d681be83ab06bc0ea41db835e076a40fc5c922f507ee0f481fa840307a410041ff83d207fa0e0c1ad0381070e0d681c2837706b40dd41bd835a06f2206c3f70819104e1fb841283b306bc0ec41d7835e075a10ac1eb042910b61fc842c843307ac10c421783d6085a217c3f9085d1fde22e92948f5b1fdc3d6481b908621023f4c84310351e8642187a084a71fa4129478b8fd21e2a405c8371015206642e881890272174409479190ba1e42408c86310211f7643187dc8ef321bc3bc437990de0de240ac86f10291f2e43c87ca8fc321e43f047e790be207a3bac8670ee9163e41a858e8f9720c42c747799066163a1bcc7e706f1094e3e5825280071de400147758eea000a98fc6170d754c762e3924aa56f018495b433d88020cf2116c1f3045949be0f8926ea13b018484e505f87fe417a8c0c3cd230147561ff91d4a3d70ffc8f5512183624482082c1b502091c563ac871484c307d413041c9836207220e5c1b1039507460d881d0842307c4108441d87fe1072211c3ff08451a763ad869c887f100421f42d583ee0b5227fc40509fd07860d981e083cf06cc0f341df8366077a8a0c3af2281107e1ff841e89bb19cc26e51b580ea46d28e8c3ff23a14c6e1c68387066d0bb60a0802085170bb41cc4285850a0dfc14553198b2a136a98bc6470a854c5636986fea52b00d494a5313802e02e2988c479080214bc19e530f8b224c362ca84d6a58b190c962515587a24552985c2d702511f263f487c8a6130c7c1cc530789221312918c1eb05221b949185305a45e1a02903c655240d4c0e32a8776a603177c97fc49109a91af62e486bca5fb14c42bd482390de208a94ac3f70c524a5297dd16907b54bbe1fc92eea5f34a84399441187ee104210dc1eb04354b560f5865725a9496603881f30666496297bc64123614bd632a842aa5e7009c0be807ea5e3033c01052ef8a3210b294ec1eb25394bb632b92b0a5d702642d652e98c5219443728680a5cf1a5435c52e5833a15ea971c6eb0d014a16039928489a313442d644dd880201cc29c843e89b313642ce84dca5c3198c03081eb05221a4410c86c58d8a215e3e487e910ad4ace31e92b28fcb21e43f28378a5bf05b42bd52c18cd24b0296ec3b7060d4ac60f592b0a5b7175c2fa52d98e121cca214c3f908514b5e18692b6a587066c956c03b011d21a60308869256d4aae03092aa90d34ab43e4442187fe10823fdc5a30b3a14ea3ebc7fb10d2018496147c38fae1f0a3cbc8670f2d4b56186821aa58b0ffc02292c4a5a70bc41748398a5574aac9539242a55f4abc03f52d18922136a921c1eb24854b3e34886a8a59b1c4439a41e383c6497a965c0f7027d4a16334840108ee4a12964c6130c2a0082963c32107314a361fc8317251a4adc953d2a710154b1625d841ea58318f496051e38802199c23b91e2a587201484e52438cc2490a960c4730d1d4afe1fb802b082147660c791d8a5670ffc95952bda5361ae295dc1c502554ae60f58661062e086a959c04925654ade0f5866304354ad61ff863d256711f421052b1851e0862957c78b255b1fa4406909ca5570fe432f851708594aa68d68804a40f481c3e452a7906e1f1a952c59d097d4a8e336885b2543185c36c452d8a5a149e29385aca53f4844424529d8522086294dc6170e414a661fb86330a021042903c7e9101a10aa2a1c40108ea481a2a0c5410b36150a94bc7090c8e188294ac50308214a4e2bf84310af14a46323921ca27b0ffc89e528f862e1e62946c65f0a3a10b2945c84d00fe1e2641b8788867b19cc034843e86770cec1c2833ca51300e4829479983d61e62943c1670012023a942c531087d4a0e004800502c14a06002816290ab07ac10c923700fd1e6632b805d04350c2642a8798860b0c241be8304a4ff176c218853aa4fb175c2fd416982d23b240be8f9082d305ec0c08ed082cb05a40088164a4f7375c70182e11bdd49e61e185d123dd1cae24884d68e4b1c947688f9102e23c6a392c7251d9205e475f472582fe05cc78946c18e56182439246bd802e02b48a346078d82181c35e52778b7e029c8f986a704e649d643987d190ba1f42939c4dd09aa)) (q (ReplayFast.packedGroup 6 0x1aac3588620a9a71014200853ca69710c406b934aa9a30efc18c83df0fc61fbaa67c1f503e60a92a66c5b72805532e0aa815b004153262bf8540a93b0bf4a4e54c784b60aaaa62c3ff080612faa61c3d30bba057425854c18b9e2f8a393c6110c0a1c9a0f0c5dd02960782a5fc5dd029612c2a5ec3d302b2077aa5dc5b7296152e62db94b1235617a2a5bc5b7296246ac2f554b581660742a59c5a30b3a14fa1b7c1db04ef47042f4427184ee0dbc13854b18756028c0e054af8ba22ae2a56c21d055152ae302860f0d7e1bfaa54c5bb0e3e1d9490f94a4a94f4ef426b5237a46e086aa52c4f70a9e1432a51c5bf27ca5182a50c7ed07b9527e08e8304a92f0e7c1579496a37f19048df86baa93b1924108549b843e090aa4cc3610446090a156c5db0876137a154c2ad070e0aa2a3ac3b928e947ce2d9941123e5525e1288272a92b087419d549386a20d2c5bb531b843a4c6c15354918c7e0842a47c86d27e5453e2e3914a84cb1c6c3539461229e21ac43887e50fba0992a46c7d3052d522e2da9194a91309441588866a90f0454a42c4fb0209520e1e6917ea903164c29f547f87620d941f7547d89ba45ec19b547b8e3213dca2cd45910e151e624c809ea8ef02841375475823a0722a0ec10728390ba61e6917c81f70e6417480fb02514a8630892a0a8e716fc3b154718b8e47faa37c70f09fd51ae050946aa8db171c93e546b820e0722a34c66d0db1519e2d8855d0bc951962ae850ca8c709441598272a8c31a9c2df8764a8bf16fc8f94377892212fa132c37704ca0b8aa2ec5d50bf5516e2c3850ca8b320942865457845249aa886c6c12219515635986ad0c411a661e58698a8a721dc9f954378e3650daa28c35d07d5513e1638347285951362e285f6a897080c17f54498cd61a3aa23c2c9060551163b585fca887190c2105441a2ce1d82a1fc2c7287b1c7ca1653eb8b761d4c9f58760a87745343b147e98fd212a2a1cc5c72242073402080ab022a0082a1bc2c7285b0ea4a1654358fc61ecaa19c5c7039950c636982a690531eb441448658fea2192a17c55d14b150b617287dd10e21d82a15c369010206a2a14c6f50eb9509e1d785c30d3e1d8aa12c11d0605508e1018300a8430ecc9f7541f88721882a0ec7170605506e2b891fea83301b401041c789fe071a9eec60927b941ae275906aa82f1c6438d8b8aa82b450438c89dea827171ca05541190ea206c2f2540f8b76465217cc2f90d81503603991c4a8171d9c93e54098bb244faa03c5510bd950160fc8280a80704240df540190da46529ffc30727fb0e3414153fb87d64fe61c38282a7ef16ec38c8760a7eb162425753f38e3245029f8c8250a114fbe1e683f085b3171c9a4427585b209d20e1c10f03854fb61b483f2a7d71df443853e990321ea23f4c7e910e94f9e438877d0ead4f964398819095d4f8e3d2879ca7c3190c14093df84b21ae29eec6170d714f6e1e5912786ae449a9ecc21d05493c9e2e391a29c13171c0e74deb87960d7c1f74de99e4e37ac030805f1bd137ae7938e0900ba37aa793c05300aa015c793522b80aa114c331807f245610b29d3c637274d4f5e0c69266a65b11ec99641c7808204ac0d881c70b5944de03591369043198c10c45118f962084288537380da4dca9eac5dd09614f4e32b862b0dde1a029e6c4eb27994f464268680a6ab141c9aa53538a2a0c2c9a953cf8fca1f3413953cd8fae103a985c63726154f2e2ee9134a577010495d451f905a147a9e4c04508394f1e31593a6a78b192c02584228d371a6c13053c381fa13fa9e0c62b0ca21b949ce93a6a77f192c0258420a77b14a429285aca77718dc9c853b98c6e103c0fe849d04c6414a9dbc04922794ed631a93a689a31334268529d8cba4a72364c63b0d1d1b1e36386010d914ece31b840ea45f18dc917449389261a729d8c2c906714ebe377844d0d014eb60ca920ea757016489d92b0a553127421592a9081d4ea620791970d014e9e017826703f94e9601a82db03fd4e8e02e830d04354e862c8853ea73f0514082539d8f76212c340539b8c7a150a9ccc59b0bed4e5e01b863727220b6c9cac8010ef607fa9c9c0610cc64a729c8c50308214e3e9ac87b8a3d347a4216533d8cca4cf29c6c03d05094e2e94f842ca7130ecc1f58387050d4e1e01f841ca70b176c96853838f7607fa9c0c5df09614dfe08e937d877217240e6537b806e18ac340884b235a1eec20781fd093a098c944530b806e4c2c0ff50018cae4002264c5e10ee1130e261859509914de6331806105224b5a9bbc6b50dfd4dd68e584910b2213529b9c2a325c719c48e45005a00a4b8a9b3c4fd0e220412977c05f25dd1a661af83ea84f709ec34c9366a6e317a43bc883aa6df0b2417f425d84ba18829b6c10500414dae2d085ab09ad4da630786b8a6cf025c1305365879e0fc28c4c3cf23114d8e2e49348a6c31284902535fa61e4b6a9aec64308450c861908166a5ab017496a5001a5da1bbc80049cd82f20c4428d89cca6b721249acd21121394d5e2e284be9ea305fc7a852e380624b8a9aac63308214d4e10d92a708594d4609b842ca69f00fc9a6c63d083d4d2e36984d89d2b3a547a780e51e8d4d261da81cca68f0f3c0ef534587a6077a9a1c30d10d14d0626d84910133026405d533f8596041299ec6fb0d1d) (q (ReplayFast.packedGroup 6 0x312c92f935929f2135263fc5ab0b4206cc6b18d671a021954377862b0d022124627935924be345c15184d498fb358c6378d1698e716ac2d085990b4e340c67b8c6f80c23252632c03718fd317e67d8d33006e326262cd35505c24e5262ac02518aa120c6124c5599c24824a7a4c4f9ace039463c4c4b9e9e03946374801804a30923ebc0370c6e07f203cc1b1036e02e4028c6b5017500966708051004a1104904807929e90306037950a804b01e40128cd080f301e420095210182542c6398cc4818333140378c72804b01e402881b503621f5c0128027018231646278c4b256608f462f8c5502560bf43a78c648183338402880790fae00a40158639018231f468040c199c201e43eb802b036206dc13f880101811f5ea84950f084a331467080510c72168434a86f70d721aec24e827f19821cac68d80ed1a3e1f5ca9c4d1b836e06cc151806d01b131ce0768c72998303b47a74cad802a442a64ccce1036206dc05d80b9093a098c13f8cfb0c6e31fe20791a103f901e603c8cc498630a3464a407980f253d40288c310cd601e467085ab0b4231fc15184d6986330c40768d1e9863015403c8ce100a230c4a7a866518fe0a3464a80ed1af9325633192d69863543c0228c310892116c6be4c319ac6113c6b34079800a543c022805119c20e4c1c4866900f2084c61891e3250a11dca7582a7192a335422d8ccc992b0e3c1c48213067e544c6768c9f062e2cea618c041008a30c464a80ed19313256022950300aa010c0118c950f0e46b40768f4f2776365264ad2f301da365263fc69518e31bdc36c4b778d7202d435d4079998201e4028950f008601040228b7701da08dc6b38c991e9e354c9cb8d9496ef00141c0838f23c64a1423b823705fe53fc0768c991e9e368c6568d5305b60c445bb407980a20014a87804300820114638845b1a3e326403c807d08b611048ac85152a063d3c8f192850c6e368c65680f7046e354c9d283110f721e5c09f4c71aa1e0114618c0ed1acd014603b8ce12a1e014422092c5186233723bdc1f100860082028c05119b90bd6321804518f90146a878ce1036206dc17a8051004600ac0149539018209fc7a7405185ea014464a950f00a20bd43bd840118e254840228d6698e3014417a877b18e206d40db8c7f23ae3d3c6ce8d3b1a3e18ac68d4c7faa1634cc0708c788ef70bd4028877b18e301bc63f477b85ea014464a877b0c520bd40288d3b2a1603846388d9d1a37015480b477b85ea0144a878c95080254840218ce103621dec42591ad0f76346c05f826310623d3a64ac4d318ff34ec639c0e118fd1dee6ce92e919890bd6028950f05ea1dec0228ce1036203b40718d3318e6134c6a386510dc64c8c42591ad0f76481495480be8ef70bd4a87877b19c206c40db80ed01724aa48d092048ef747b4a8742f580a21004a87807719c2008c0158029004e548492e8d01192a191413f821105ea092a028d50f19c253d469b8051004600ac014877b100312ec666477b836206dc060827f26ba3402028cce1036206dc02880ed017602e468d826304fe20043bd8f4e9a371274a9b953898fb12ec211405199c2001463e9213093a01448d6953701da54e263ec043000a098c02887bb106232f2028c051100a4bd46684051836e06cc02b805500a2346c63e82a301b1484e0d880be9a6f484c69b5205893a12ec69d92051a654aa6670826304fe20c467d521380ae33840d881b72426008c01580bb097634ca909cce1036206dc90980bb0172127425d8d3b04c609fc699920519f620043bdc77b1061484e32a81b1008633ec90980451a6653c432a92a8a42702fc1318831242610aaa9cc4bb1acd54de314840eaa6b1a5437c86d8aa6746e43b15531a3521d8aa97c5f70ed154b6321841aaa5705440d255298072543aa8dc1b5036e546a9b5c06326d5549e2d585a12415549689d81fcaa470e4c1c081b1036e02ec05f804305051f5e3eb93b2aa4306d40db81f300ea0082a8fc473267954762d581b10b3206dc05f80b9008a12faa86c1b5036e5432a8cc04902554e9e3128680989b03a46264dab8b860ebc3b14113a2620f7a001c0030225360601b86372a324e9a6b5cd6b1b56111c22e8d809ad7358c6b784511ad536ae6d58d84aa37182c30680209b5711146d55519a342103a9ced3c70c564e72a8bc44d08b2358aa8ac40109a952a608694a8aa2733041488ce4a7a74d6c9e95511836e06cc06c550f99aa33140758c4caa1b07c401e8020aa170e4c1c481b70366036426982a6aa131094a7a550786ce090aa82c6390d2a1bdc35d52098c721bdc9045503aa0635ac22d8d94aa07117c2328d66aa030a0430354ff87120e3c8f19285067153f616b86c098b300940158c58a9f70e041c483eaa9c716ac2d084de8c1f183c347549da2764a72627c029004a313a61bc047293930c6618846129c530c661b8459186153e61518cf686530ca412654f785ee1b02a7ac5ab0b421352a79c057085948e634a9238a9e318a43158d33009633ea934c1b5036e187493454ef830201fa964c1b5036e4b22a76c60f0d7d53ae31c86f70d1d53a695b87c7101610ba3ecc7bb0fb1539e2e8836ea9cb015494e52cb82de4b2aa71c4671acd53863468488a9bf0f0c1ef54dda73a20c2a6dc13303ad536605481c0a9af08741b0824aa9ab) (ReplayFast.packedGroup 6 0x55b61658020aad716fc2dd8bfcaad30a5c18981d4aacf538c3d6887727e62f6aab2c4911931558e2e481d0aac31c5c183555f82320082a8ec5a309a916ae2cc85ab2a3a1312aa8c1cd2aa2073aaaecd0314d109768bc825d07312a9e1e183bf154d556e15a82bb15bd5566021926caa8f0f04aa35557857653d41f18bfd2aab1fb4aa9c86d1a05554602080bcaa9f073c0e6804120a555368b483e2aa970aeca7a51f7a3ee39347bd80df1d3155268fc925f22c5551e1df8b42aa8b02548b15543859a0e62aa0c3ff08021212a9fc13d03a91ce630486050e7152a6a548306aa7b213c3de551588065452a93c3b72a4d54ee00b81668e1f1c3c31055398e423fbaa9ad13b03f5098604d8260aa530b0415d8b24aa4f0a0c173c2e7073154861db82b505822dbc1019402aa3f0ad48ef551b843a023412554658d4e5192249c2590925545e1df916aaa271fd41ef550d8ba6076aa85c3bb016e0a1aa84c13103a953aea758ba0aa070d2c1ef54f58746517c433887706ea1fd41f054f18406346c17f54ef87820efc5b89155178553ae5f383a312ee25cca7a869f29de307ca7587ed29e2542415a82bb004a2dc4593868d0d5a1acca128d6f13f20ef41aa83dea9d72f9c1d194eaa9e30d041ef83bf2a0553be5f383a3058253bca788be6a9eb2f9c1d194db29ea53bea77950987460f8c8ef83e106960d545b883c3178627e410e8acf0592347aa81c359178553fe09e85d303b153e61db820327fd1bd635084eb0dea51caa7acbe729b653c61d1834107c653be3f694eb90da4fdc60a54738d4251caa71c5c32961536e15a82bb16e22c9c1018255224953668ab85c3230e52c2a54c38d051152668858a76a8cb029c13954618d961b3c310543987720732a12c08d2847080c126541d8bb6136aa0cc3b7041e500e12a8282a7fb10c42a046cd8d9a1b4431053cd89de4f329ecc44326051e162238784a74f195c9d353d780aa53ba9ddc5b128c94ebe32a93aea00b1164802500188b2400299bc44d266d1af600386bc9b2b12446ca4d338b9e34ca627c635189d4ece31e951ea74b0ea4a545395810252629c8c5d329b54dae1dc9424a6bb0e9ca015355876e508a917c02f245d4ac601a9390864303fc19049e18ace2782129c059256107b60f68252a4270eac909534f8bae4b426a3c5d71a8d34061d78d00a68b17149835335806e4eca997c66d2a6920860308820a64b00d49aa530580ca4f5a96bc3ad28c14af61e79276a123424439f87470e8a423a40fc1b1103d36762ef8d9c98fb191463e4c738c8e31ca954c4012a4149be240934ea2f701d48bd5269809649ba92ec3cf297d484e2e094d8a41316dc1d3856b0bd246aca665205a3a24b1414051d78446018c123510b875e170c3d2886d037e50748a0502b8b76042c1d781be9d2b087493543db873e0aec1ed4da38b7a52c2660c5c1198136761ea80d703cd365699784c09b0b0eeca1c4d6f9ade18843ac82cd22a535f61658d169adf088436891909ad704c488c4d678b9e16dc2f44d6386aa0f8a6a9c15d2689351e2e285f487eb0fd40ec4091870e00b61bd82828007024401680029a83174c09981d89a770afc8154d378bb21d9c2fd4d338a92456a692c3d127b1347e0a483d30669346e1c6837d04060a0a68bc2a705560254a0c4d07876e4ff41804d0387464fda680c5c30381326664c84da99f74efc2614cf78f06076a660c0a50381327e2ae8bc89933497c03784d4992b16cc2f54c858d3e1c0263ec04304fe084225bc4b3096e16b23c3c64124711e1601586290caa31f403f87870f0a46b490884110a9a53ca63ec655005618a42b28559266a1042116c22d096131e602a932498e701242114c6580ca03e40c681668ef706d40db877a98bf14bc39b4c598c824af2627c2e103fd312e982821880f301ac0b54025804a01e4612480186d2090a2d3cccd19b211146684079aa5233840da81b71002543c8f684bb00f207cc01084010472169a03cd529036e06c4400950f0172098c67091ed0976127464a8079088206cc625925f2a160a346398c3118f9312ea87952919c2325403c844123da12ec62f81b7036202e4131849d189e30c46254801810a01e6a87952900f2338464a92c510024b24034806700c63a5462c8d6b0cca538a62cc1b7036202e413191ed093a338464a8c5f186231e2400cce12a5206dc0d880b923da1adc9628c9500f22004a939269011e169c2009521048a0d9c3918ce919ba1d2c66c45a7a3da33840db81b10172098c24e8c9500f235ac62f85a71a0e35bc618c63718c92006a9491ed19c206dc0d880b90d6e30c22d0c637006e316203ccce10b421004400952900d211e4a90951b2592543ca8680790d1e315263fc131193d3156047819f048930c603c868e8b4300946128c310b423384a94936b2a1e4b146628c552a1e338464a85a698ab545c6be84471acd30c662a8cdc8b4331542d585a10882200423f952918fe35046c28c311a4a135c2d585a11a361352618cc99036e06cc03091fd190a30c406c4c9980ce018c69291fd190931fe64c8c7e992b06c40db8c94993333840d881b72a1e325613f80b898ff543c22085ab0b42317c91185a698f3358c68b91fd18f1169e0d881b70176127405c82630b5616842cc85a7036631fc3148c651a063d3c32a93af1092)))) (q (q (ReplayFast.packedGroup 6 0xe64ada811f248d083e1078d06ab3b00240b3557d879e0faaa0cc3cf22514b8e1268245241b019c92d4c8580ce4b8a5abc03b060921461ec8850939f041c183485196ae09544e78851241a0d041018c852b39483604982d729d62d5c12a89cf10a20edc101828322c602dc058920d0c1f18e430786b8a38709548e14bb78d6650624e7c09316ae2edc4e7885104aa080c5e183bf074645ac1db957cab3b0edc1d183e30fda21b4abec281050602dc34f956b0ec5470e1ea91c2aaf702c4140515b8a9e456aabcc1310639548609784b0a9b7491c1414d6fa2c60e3417f4b5781260b5ca7588511ade0d641db820305920bfc08383a329b621c443b879f0fea547c4dc8b572afa01f42b6818aa9b70d6416493550e2e1d843af85bf0b761a7c5fe80b72b5535be16b94eb0126273caa383a307be1fb44368d6f056a567a6b7c0932a8e273c1d183df0fda21b46b7857f29b615b47be54db9a062fba6b7cd0313d9346e2df84a50ec529d605b957894c34a3429e4851ab7e0b04428957b2a4229d412a91630d3e0e8c6b74851ab7e21445308bb787a209541db820306b2087414191910dee0912530c2c9056a0edc514820306b20e8c18082ff0e2e041cad2915090a3024cadf8d1b10a2536c1d1869f0d6a29843b1887510ee1e043fa8bb72ac30efc1a483de90a30e8c12a83b7131a170c10191630506028434f88509a3756fc15a80932a8e26e45a183490746080c51483b707be1fb43d2886d2b3a558435a8d1aaac345448a081072ac1570e16580f905fd57064fc94eb00fa2fdaadfc76d1f1156f61d18760ab771db467a55b98fd60f8a8e1c6d3238556de1939134ab631dc47ce55ab84060a12ab6c141064d54a610186b505095476a8e853ca9eb10c424354ad81922b7aa4fd58d198151f610482fe8377041c0df81bb0b7a028c58c4c858582307a553c6b5050525ce1d08cc081270d9c049485780c601ac0d14313832e12c2049c093062654a43b9c7731f110c4e42b811d0772024c18982d729d625cc164936b05fe1c5c0f886d312ee2fdc5938aa703a2010c74a94ad02864bc2553c5c9154e302440c887325ad2a9e2e48c09182a1a9c05384e5081212b24b9c3130126215c8db8aa7023a0ee41d1897312ee2c9c15d94f507c230243f685c910da074405986d31afa4dac38b875f0eda32126bec385071a35f250cc5df0da655b242bc09306260b5ca75949f05920f4410e8e951a3e05340a8947d0da60b2474a812f043a0f4418586db051a52b415380c506fe215c15d8a19150e442c1e195a18f62075242bcf791f063d7403086c710ae0852a81c7a5057655faa4fc0930746527c15d8af714320efcad087a50fda540aad0c2bb1a0203ac57b834b1f1d527e04983a3293e1e943d687ed10ee0f8468183bf1775527ea4f95a0aaff1fb41f0556d81ae4b42ab4c1f72ad953be0a58d9ca93f0d2c7ba409385ae53ac0498bf70ede307c27782c120b951de25390729adf170c05088518ec61ab68c38d0081270c4c1db8093036204744b9897710a2536c35686b3040635bc1c282fe90a304740d883a310a20f8466394ee90a31fb4436885081271b6c18983a314ee170c04994db0d3e1ad43b18c0910ea1e046604093851a024c1e183bf159e05245e140938746024c1f04b5d8d6a4922189c31316ba0b24aad83a316e22c9c8ef94f504a21fb460487a50f9e55741dc811d28ed2d7618982c9076e2d74a4cc11d289552362d7914a96bb2dc45ae8312a2931d6c12c839896bb0f0415a83b705920e8c1f094990fd92b7e0d7912f0fa655a43f24313a91a556caa383a307c21fb43d2831315be53d4a718b5d26fe28a2189d547291a556c1d183e10fda21b4abf9149062603245674313aa8e556c1d183e10fd644bc5e18b2706262b3a8a4c3b926fe51d48a485910b5e1d8438b936b293e0e14ad5557fa91a551caad83a307c21fb43d295a10eda55faaaecb2729c629daa46cb7107460ad48ef87ed10da523408e885085db051c17641ed874655541f040938b860edc13187ed2b621e944368d01198245043b180930c5a07b2a46c3a3056a477c3f687a510da557415a91df0fda21b41d18851876e080c4284313835e075412883132919558e05b9562ab6b0edc1cc82ff041a491aa3bc2ff0b9207e4a3b81d086270c4c3f255b395be538c51455a1ab422bda193c0d3064d214617f83051a361c5c34f875e8d27170c3b141ed8d2607b442886a8ab631fb43f581ad22160b143f255af8792076aad6c86d0ec556ae89a804320a54bc606a92f0a2a706d41659152ab53170c1d795a5037d55de0689576a7d71c642b293eaa96b0484a5a55a781920f24a8655a5a30e4502ad1c7d10f515686a718a44ab3f340c5b14bb7948a33045db559d945233045ae559b841a4922accd25f000a414aacbc721060152361e091df04a252343f55595a9c6461c68155938e420c0aac8c11902420082ac7c721060950963469424939f0d541a589ceab1b45a41f0414982923672ac5d13107c156261e1835502263502a8dc68d2a35561e3248720ab0b44c40ed555d820e4544aae5583a99612c2ac0c695050555fe1a58f9caafb0d544dc557b856a0b045b755798b924c1aabbc0cb004155d6258916102cd55ce1668714aae31e843f94b138d462c4a530c5bf0b862982ab7c4970d39) (ReplayFast.packedGroup 6 0x582659395bf05762f9a57bc36315ed2eae941920e95ef5904112960915ee2eacb23c2bb2b7d582611295ef2c8258245935645a38a0732b04cbe713f20aecb0456438eda3e72b20c0932c7f0ec440155efabde45f404983cd2bdd58f636992d0980f1a9c603563b8bba10c406b872aac73096c0568494ac6f10c4530c5db14c157a606b95e8ac6b1e7c3d947658d461d92b19c6410d7558c612d9478ac5f07d40f982a69fe70eb415f86a310ba49d43af4e6ba06e3fcc1368e6a8dab1b5436b8620ab430de4ad0562d82b2054c01055438eb2550ab05c04100860c12adbc59509325542580ce0701d23f3234dc09b0d351ff63fe84f2812708940498b012b7e0d8c0494b0186c62c02abec565181952d62e483b92969557e3468702aab71e94a58547d8e124634390541f89f616b29b5c3b9024251f296bc5df22be56da604c39f07c12ff63d989cd8f3e061a18ac3b9036217249bf881f0d7a0c52433c86d0f1d0c56aaf94388377136c26c8497283d024e18a80930eda06ec1dc957c862b024c4338768852f0c5414b486781261db443383cb03760ee41f5486783760ee41f592d726d6024c0dd822507162c9c7ba89cd18122dc4128886717f930262ed81b10b924694248915f1932556c2d686cf09f258340f8820b28c1273639b81650af23e1c78889cd1ef92ff6604871917f94dae96b81bb229616542c8947501260ee4aad83eb037604741dc838526d640fc7ba8f7f0e421d1c3848f86aab71bec64c503f85fe19241814093844a0fcc5808be7012627e41aa903e969f124426d86cb2c151d961d6827324ea1d92580d55b16022d3aae2c5d30a9e5712b15c3ad27ed584e05091a4ac2316ec3ae560d848a093403391c8a5af2dc411282b1164d302696b8c08ab6700ec0924b01856a0ac458041bb94ee170c0dd8b710f565842ad1c06b02c1559e121824d0cd64722a56c04524d906ee11281bb2ace2c020ddc3b12b6655f4b0982252c1a58441d582b104a206ec16494ac8377028c1d5822506020c0c0fc95a3037552b6a56955cab670894ad987ad10ee4fcc5b15629a29a0f82b13d25f000a49b2b12d14d2281588e2509334ac430f3c89a54658216514a96bc3ad25ae49d4a32561f8ce61cd2b0ec3c51785586e2ef913ea95b1e8c56794ad1785586639884f70a9a04f429156178cea1cd2b0ac2b905622c92b09c7172c2229dcad2d5a529c558461128b26ab47568c137560f879e45f2acfc7ad2b3d58361e48aceac17136c367862129aa191c25f560986923dd2b03c8230a19581616083e2ac070b047c45601a2d20f7aaffc041249957f639884f707eb174c1fa55fb814a3952afccfc11f9214047d053e3a7c6062aaf9c5bd2be557de92f80052491051e0a39326abeb16f41d095f3821606faaf8cdf501da3e3aa2bc14d28ad57be0498be6abbb042ca524851876e0834abd46718ce21b62112c851044a57741e68be68b3b1674af6c0ab013d57ae1d78cc0abd31b4c15455dd90a257745f355e785723e22af2c327264d45461d79150abbf10cc26c55dd86c6577411283cb2bca46d41e78387076e080c14183f30dfa1be412695df09b157961128387076e57741018283048a1bf41f955e38d6a1c02ab7d4552ade1882af0c49117c9577e0319548abbb1da41f955c589ee0fd2112d5c506c60892aedc6d30ed108968c08224abaf0b2419a55c98f3e0622112c2252b89570e27584aeab3f21dc3b2422586c60892aa2c5df29b501460288280a9b712c40359134a41b0edc09080b103910a567ae8e99052a3e0a8f2cdf323ca39328a4c32703bd3a86032816098db1a0c3104c6ba3f2497c1434be588622f2e2ed84d492670e34140422590a20edc1f5893312622d3c5f2820317960b24111822526aa0bfc906824d0c763a8455a95490192374c6358e9918da039c8a483991c8618840208709248e03e419c4ea18592080c1db82ff10a20fac49982d729863a845f0857913b215646fe807d2b9148364288203076e2f2c16482ff17ca088c1f58b4f12660b5c6b7920d156a55240648c6b18da0e64923811729d6023a906c203076e0b2417f885107d624cca618be11d4227642bc85590eda3f5a750c1b30592045c89f859f2b3d2f2e1018be5076e0fac5a78bcb049a19ac8e4806d00e2077c55a80c91ba63a6474dc0ed1d3d2f2e1db83eb1756080c5f28b4f126224cc0338bcb13b23a6c55a9549019204c474895c302c13a6e9c08d6f04060edcae195c70bba3a6c89a4d6f84060edc01d80391add3a6ea6592472a892f2e5f28067241a08e48da83b707d62eac5a78087011a2f2caeb8ab52a92032474e8ea91d463a6c18884511d2206547504be5876e0fac49889330406090c1228be517560b2419b833526aa0bfc33395c300ca1c2431d803b004218840db914897cb0edc1f58b4f0406091412194db13b20d347ba8f5f05720a3c1488be51d363e5c37b868d00c656acaecc039011d536e1db83eb169e080c12282431266021c04095d7156a55240648e991d2e3a6c15c8291061a2f947528e910dee570ca6d55d7926224ccab6551d8bb65472aeac6670e69514e1d791510f5a514aae9c00701b1574627f85acab9f340474480eeab9b1f843d155cb8ed20fbaae4d4eb179555b62ef84b12ada44d2ae3c06502cd57164288be6ab6b00e4140559f876e)) (q (ReplayFast.packedGroup 6 0x519460041218772048402281c8a3cb5c248f255d185965742b91c5e10ed957461c882cd2ba15c861dc956906060c040f89590a4b3172425f422d8cea4964116571783e25c5a0ebc5d10f06075ab8fc8ff056223aab8ec2bb056a2392b8dc60d0c361afa9cfc2cb273d53b630294ec84ef174413b81d6ae3337cc07080e51bf5001e003800501b151dea3b9088a85f159ca17571783e6090ab8ad0cd21d2115471753ff876e4ffab89c2cb060d46e601d83069c8717448dc4dcf9c86373cb898e5493d715ac4f5536d8332064c9b6571381b637ea6e7c0df01c6373a8e0d1c103b1390e74f8e4301d2374a6f9ce991be63deab88c5d104ee07624f5c55113d50b9e17782e6ae1f047c08b8326ae1b191c39056f5876e011402494a89feb3fd4b7a570b9f863e3c3a68fc8ae135c2472a80e71bf55c2607580ed1b9d5c1e37e86890842130aadcd12f2b715c1621f861109fd5c0e08b811f25e114d629a84d0ae03052c2b9853cadff01ac03695d6adfb16d4ade56fb85622d32b7cc293051e3db2b7bd14d07c55bd653f82b11521582eb04960b0e1a190431d86feade71844b78c6050e41565e0f881f72b2d5bbe35a8a74addb15ac2ae8996ac530e8cb1495bcaa0f080ca8355978c3e1834acb4a7d950629f4b75cd03074645aa7fac2bb056a29ea737ce6f04da3fd2b74c5d1078633dab72c56b2dc95b9e1e494e694fb0d2c53e4c9f8ace327a5e9c4e917a55b962ae89d486df17441e1836eadc7168c26f56e186061c2481f49eb8aba27aab6fc81b0bd95b761d193eaab270ad415d899ca07f40fcac956db875a2b52a9dc00f2a75528e35383ad29452b3e1e18acead5f10e42a24693875e1e944368d010d260284b5756d98ab204cc5fe8d40863f0e6418f82a48f430f1c3d056d7869a0622b6ac6490e455ab638d96acada70d741b182d4995b5ad46568620aba7018cae9808eada319141084079ad9201e2b67cf5f062e3c4aad1d6c92b4555ee102957aad9b02c408d81c881ff0cbc07f56cb832612c2b64c01700220362387d15f0e1e16b2656ccad00360362b63c4d309095b161228243011a1a3a07fc0ff0e220b52a1ac3c728695a4e06a82a883870e9c2de81c28d37172408d96928287050c34d56c387460d0ca07914d242d5b068d280a11fe5560e2ee9582aac70eecab1431982620c62b5fc1832c6b58d40ea56bd80e2471ab45c3cf27015936084968aac070b1cb264b139626580c60f53cf8d464f3ab49c0b3039559260ae8d9cac3b0e8c3b15613956a57620a3c327028e0082900c6732401579e38d87e38d823fba3d0c7b30fc61e821bcc251074a0de2abcc5bf2329542e1da9364a79f1c6c3af4cf18d6a542a3d0c2c7068a55e2172c7a105c92dbe1a282e4964b001c00b812896272f9c5899421183e579c5b84b13ad260ed49f79693279e58745e18b712c920b1c5938b6f075a307c351825119e22c9458953cfad260ed4b0a4c07a3261a54b3e4b25ac264f3a589c6071fca2c943508b12964b301c59252d78bbe06c48bc85c9103e12448b092d69a3f08741b08d1ea3070e9c8c156bb821e3b62b5cc207048931b63448c6cacc30e9cb308cc0ad6f0a0434a86450d7159361d3964d2cbd5ad600c801301b15ace398854d0ea50c761a2831cad631b047c256af8d3e0a128ced19d26b95ab638c8b96acb30ebcb2c56ab816a0a02b54c71309f60b5298cc59126315a9e10e83d123215a9627e8714ad47393c7c780eb1ee9534616394d0a0d70b0483556a19f123aac0728fccad3f381c0768fcca9a30d0ca68569d8eb20b4c1cc569b802e002405d5699802e02eab4bc71f0b760434a1656958ed25082a28c3cb28a15a4e53b809317425a1c60a56918d1a15ccb47c43109155a3615a949f8742527ab45c10d14d15a261d49472ad0f597c8c3940ead0b0814043824cad0707c40f98244ac9b043cb265681840a02d4142567f807202eab3ec6050db145fe1e7917eacf70f3cb3cc3b307e1592e2e1964aacef04cc0c356758d1a1c12b39c3cd28a159c63848734ac2b0f2c1ae83ec96df0afcb0a8b6ea62719a431052bb80824c4c95d47278e121c9c39a566f824e3b1ab0ed61d16e159aeb358d2486330f1c3f0912f0632075410980c5054959b615383612cd70e3474a49cd939a1e9a8c1d1830fda1f7e1a883de8d370b3c74a429d853a1a6a3d0c7a10fbd59a61e183e0accf08a415256658f5a21dc8ca56638f5e4652b30c7ad10ee45b2b25d64b22d91c063698700acbf0e9c2de810f037d50f62e1810f287959763f6965b877e0f7a8c2c3af0b861e944369184acb357ac8c39472a9ff0f1ca7f56578e365692b2ac7192b49461668091850ec550d609e85d3063a50d40ec56538c761c8ab28c0a10985593e1e683ecac9b4674172564b90ea1e049ae564981262e82acfc5c3075e567c68056478032002c05d56098086010417f55ef8e62306a6f9c0e31be5567655a959d017957061cf8272aabb001409254eb8606011c1804af78076090a55ac00f000a02f2112c01b001a02e2049c093236e2bdc1ac95ef2c122bdc11294eb150e591c55a54eb81260b2474a822505ae2c9caae936b29d62f9cae082bb241e37caaaec225164e0eb45f3955d0786540ab04d3db15ed278e4f1856d0aca2fba4f1c9ed0ac2278a57bcaf7044a5822b20d16907b5) (q (ReplayFast.packedGroup 6 0x5f3ebe897cf1aa2353c31493af1aa95f4632a86571a395f3e3ad88792f9e19b436c86db264635cc9978d7aaf9f1d1c6bc8d8f0c524ebc6d257cd8eb61d640f883ff0c9618843369622af973454be4c7471a59588eb1197c78ea21d146af5623ac46355c6af92910e7e3572b11c74d2c465f163a38db2ac474a443a38dc89b87370c6a88d8b25d21d343a88d651b1a4a446c14dc3ac46356c3a68dc32f8a35d494887511b5d5f1631493af1b3d588e32a86e525d21a04313962326f23462b11d3791a2a34ac3a892911a45312e31486271aed1ff6b1184a10ff91f660308c4a85871f5c3ec82c2af8709a40fe57c180b20a3c6254e6584d23992a99c4e70d4254cabdfc3b503915ef602f851d085d312e32b8c4aaf771614b2d57b982162734af957b78b8a49f2bdac4f1019233dabd9c3c30ba247c2bd8c3ad0d4654ca67bc5d10b6a33dabd7c34b2cb55e7e085915123565e7abd6c5d9079e12c2bd5c13123ea0d145fe52198c6e4862100c0330c6a0802945c02b0caa4a2c9914f0786164ada6f2cf071c7e05fc6f24f07830205ec78357a5af4a435c856845721b95ea60308291253a1f0e3e182c2af4b5e94862844321e55e96212844b2f495e9e031808ea483198c92057a5a176111486b51a1806e4682bd1c65b0c055e86908842eab1b563488d579f8a92359abcec37b06fa13748bd83349c1f38342228e0e97ff2c6c3538bfeaf37166c2fa49f789da13a45f549e593de27dc2ad89e4a4334864209555d802255728d0d1a108255e662b585ecab070f3cac1579782620f1cb8857958b8e0742bc9c3b7040652a2bc8c5c30bca46a48a05467ab7a1d0c1ef449f90c256f21b8c55d0e3216fc27b85cf28ce20e441d882310da14243b0875d06e2127c3e5578f87661a626bec2cd0daa35f241fc3a3057a1a8ca1d8c088de71bcc3bf883eaf1b1a0c37f47df873a1f7ab52c5cf0aa217a2a2cd40f0e3e51626e9cdd309b158662e99618aa370d84a8d478580ae1e1235ec1b10d7954fe1e3953e82870d840a14c4f8066313aa66c3a7299958c6067963085a70b4cb52578b8726009434f8381050d58be0148f4e84cb0eb413253b9806e4ee268bd62f1a2d529e2ed94a6aa6716d4a99556987725644ab48306af134a4cbc449d3af162f242af89d2af1715a42ad89d4aef30e84bbc569d836a5a72bc4c4890afd5e1ea328ac6841f18ec10756e792125b9c47157678a625d9abc2c3c1077e2d1aba0c40103e65d02bc1ce2108b238f2bc0c301276e0bfabbfc3ad0ec10eae1d581c0aefb0dec19c55ad874656b2bbdc55d14095de6b0081c0a73f045c9cf48bb8e3222eabbbc5d10b9e2b32bbac0c92dcd5dce1e18d4080e301c493357718f4a340405083b7050e0e34885512da21634041c6912cab5f0324ad7576fabd62872bb6c59f0b52136abb5c6fb09b15da62ed853cadc7166cb71576780e610fabb2c00f000a02e28e0d1c10bd55d8e33b8620ae3317443d187a5225e20ec0ed80e50bd53a6e022841e85370a6c34e4df38ad6159c4f34dd3a83a10fa34ecdf32e323a6c6e9425f84be1a72b7ad6f5083955be31082592add5cceb838e212e6638f2bb0c605087d56deadb84d6aebf0ac4582575d856a0aec571575b8932135abacc38506f60c02babc0a729455d562f697538b0a0f8aba8c017001202f2ba7c5ad19aa33140768c24ae97129c72a573781fa0492b96c1f12e6d566e1db82832b360a1a14dd72d05361becb9193db26e6092ab9ac48907fe1054310572f8b3e16a426a560b89d213b452b554988c242ba4f0d25329890a6eb0583b705365c8c4f094192a9203549bb86b50922001c635972f00de494a9a1c4050c3a184c39a853a93c35c8c14d974b2a9201ac03793430a8e54744f0836503514d0eba5954900de494c14d8005083a01b403580d52c165c8cb9a93430dfa092a9a1d7350bc24e24afb914b0afe4d0ab9ac5e106ca15fcb9a5549ac165c8caa4836323015d36ac881ccaa935524b05574ba8325c8a9a1d7431c5e42bc8428f3b204643342249342ae930e840e05707ae0e42f422490d8ae6f07d41415733888e38a2b83c45508c24292b05c29b0bc2582c1b397370eda0ec48bf948326fe44a4b1380072e0e1bfc12594432e664dd2ba3c69f00494e7e27d939e94235d1c50882b514195d1e15d82b114415cde2f0876d0762582c1b39736ae8b484c3d6887728bd5d0e27684e917d95d0633b94d4ae7f0544aeb4e8784d2099c743573da3a2106c82f86470609582eb96829b0bc25cf4248876d07624f6c8948385079e0f3400396c92e7e582c0929707207e092c308806d23915cfe00391a50b92497cb97806d04955cf62f0876d07625cdeb9b91e4ae77472434194aaac17582c93657398d06472294dc64125361afab9bd60b20a55cb62f0972cae6b3f047be80ed1bf90486090841cae5f1bf499484be85371784346829b04065cbab98ca55014a2f5a4ebca6d0abe263a355c6ab13aa154c5ec46ab8abe15244eb429b8d1a1bfc14d84892e460d8c12693c50976479214dc68d0dfe1a7c01285e1080210ccb9183b106c65c5c12597310d565354b99954305360982b99c3cb079a46d2b98c363049a092c1d893c5091a4a4c9ed948323695cbe126972d86c61db2b7ac04b2de95cae2a8855d15855ca62a8855d18215c9e532972593d2) (ReplayFast.packedGroup 6 0x332c322820b03e230f431f8cab0c5a350c6194cab985630b41ca838b0722199c3328337188a0a9c6558c409a87101c68e8c3518561d646a18c451aa210b429987329aa3198c03087590e664d4c39a4d43986a30ac1878869186a110c61c4d1d8eb61d6420093129a2b082c33d824a997703e40c88166996f192c3ac8720996b1d346214cb38e7e5bcc6ae4cb198f63582657c75b0db20a346374ca3894e103a42fd21125e919161c8838b066a082c2cf85a504961034322864f0d061994334854510be31ec6e6485f9bd20e2c1c8833510be328c1ca838b054e34e468e8d8b19570c3c653c291168d328e1ca838b054e329c65183110a3a2f02653d243061e1f1c40597bd196e2d1c1488ca490bf0e541c582a707220cd46988d15194e35446ad83170a3a217a64dcd7b08923122322c1f107220e2c19a820b049618fc206875b0eb218b4310824b08020e441c583350c8a253464d8cab188a363c2248d78995724a41878317194d326e6158d1d08923462322c40107220e2c19a84410d1a191463d8d2f1b9a3246187892898f70e0c1c58c6987d61daa322cd15194e354441b8d5e885b10b461d8d83089235b2216c42d1866114c6b2442d888a117c61a440d8eb25752105c75907160e44118823b0416103421683350c8a587c6344c6598ca35b422c8d9698d331a41c8838b066a167c2d2853d0e6d31a62209311277e0e441c5833518d2111c6a787590e9a1cd4b788d7698d30e441c583350eb235443a687352de23632632c45d08c635a242fc29116811cf632585428c8b103411d8ccb0e8e33ba216c20b088208ec118838b0722019432284dd066e10b4298911f26425db2216c23b0416110432284dd081a10b4322820b088208ec26e97c708191916105840d08824efc21bc437089a11646b244379afe111c6b4442daf8a355a206c23f19bd082e11d8231047e0e2c1c88c9b108e082c6ac8d271a86103465986451b0e10b498884791b760cdc21b97668c8b082c11f8c9b04624d64693442d841608fc64d8847047635641188d271a8610346598759085a321c147805904a60854921864f061636cc6dd442d847e08c411d820b1a86588c2008c9b108e3564693875b072a16a41cb859f0716165c0f884d3054e36dc32e8291042e10b418792011b7510b66db8d711b5a350c32286491b6a36e428086e10dfe2d92206c05d106a0c3494e8d87042a31946db420b99364844423823b04620e2c1c88f071b86212c8d6820b066a10b432b92ed10be103402e93a3253a31dc6ad8d5725de134c6a8440d8eb2167c2d28ca718d232c463d8cbb081a32ac29e80610e7a4a743368cb6881b1d6c2d483970b3e165c0f884010ce6480431686450c9232a465a8cb9081a32ba63dccb1061e4aac648485fa5da195c42f8ca718d231ec65d830f256e324610b8cab0522134c65b4c7ba6224274655485f8cae4e8c9478d5f262242746a8442d8462330a105c2310476326c7838dc3109646b4216864f0cae082cbe8442d846208ec64d8f07108e1d6442f8c7b25da086c1858c91085a19cc6d9c5390e7910b69088847253a086c1858db30eb210b439e866d213a362a216c5150a6610b43a88d829b671d646ad866d0e7a145429c842d1aa1324664d8847253a08ec6488c771ab6134c9ac8d509923326c423929d2422490c6468dc509a642746c74c7b90be08c464d921118f610ac68e4c7b846208ec68a8c9b1e0e370c42591ad18f65f22105c231080200f43ad875903e218b43108d190c92082c6959325192206349304c7b88021d6c2d483970b3e165c0f88673262248043168d230c8a192468c8d211a521034695485f847e08c411d8c9b1e0e370c42591ad108e1d6c2d48759072e167c2cb81f10002217c6d984010ce64c4429c84dd240218b439e8649061631ec6918d19253234aa63dd2ed042e0a44be58c8318f64a6464557cbad8e339a6d9c2312f95217e118823b10be36ccbe480610e8e363abe5ccd300c2330a6d9cd5100c2345242fc23104765f2cbe9838b07220cdc88f8db310bd5f3e2fb876c9b67447c6d997cf1abd36ce88f830f0ea236cabe9d7cb046208ec64d8f07108e330c9768c8d061e31dabe5c2310476326c78388472fa65f2c9768c8d0e8e31dabe9c2311936211cbe9821719855f4e118823b19363c1cbe98d2d0522134c6e257d387220e2c118823b066e447cbe7c7470e8a355a783c8471e0e344a88fc4790a62065488f4f079a624b5465287471a9a1d4469f93110a6634e47838736993708ec11f8c9b1a8634c43a68d4b0c921d1c8d88d4caf9b1b8c69c866f1a91326e424823b046208fc6e18cde8c5b1d6c3ac81f107fe192c310440d8c5a1404250840c98cb0a3c2698c86886f349c1878395071619bc1538db705222cec21b808d08f22d044d68dad0a3605fc6598c651935588e2008d271ab21d6c1ca85a90eb20e5c2cf838b0b2e0e440f8864b08ea48043108dbb066e19bc18782a71b6e0a4459d4dc38eb616a41cb859f0b2e07c46e184012f9a192c9009622af9b5f3468a8d4f0cae4c8c3778d54af9b10043ad85a90eb20e5c2cf859703e25f3490086210cde5f3c3a38d78af9f4ba43a38dc4af9b191432497cd0cae1d3469557cd90f21d346e04dc39b865f34be897cf051a5f4c68e8d190c524ebc69057d398de359499186ef1afd))))) (q (q (q (ReplayFast.packedGroup 6 0x345444883ff10761e944368d011b56028434f84c29a2b234c68a883b0f4a21b468084a71b55345648a85c30bda17ac2a38d5a912324544a685c31122234c41d8d1512a5255640c84aa91a7245468d48918bd6173420084050bda17aca03856b0ba22554448970111a5346e1ff8fa0922b25346af8d1b122a0ffc6ae8963199e3ebc6668d618be617c48af4d5d8c16187439083ff0e323eaa68dc4e91aba20ec68d896a9abb0ffc3d2886d1ab9357e4b58d39129a345441d8d1b9a362454a328d5f0ae6228a6afc9150a8e170c4bb8d599ab217a268dc9150aea32dca328890922b245468d861d0c161c841d783ff0e324fdc43a87811a0203ac823850320c5346e00681b9003632dc05d83ff12a6029469c8e50922b346c4b19687122932de2e28cb6922b024c48a4d57894a3e9a68dc3ff1ab6355c41d87a510da346c6aecd01228236ac050869f09861c644a94d5b8b9a17446ac94d308024d0c0ae88e29ab3173c4b84d578b8617a42ae896a9a370ebc3d2886d1a3634026a8c56b112d34e625184a10d5934d68c38daa9a2b1e9443691510a0e450265cc717020e56a265bc40307fe5314260869f196b0284356c6ad1b55140e28085032b5132ce20083ff08ca114c8514cb18a0e104a654d0650a3a3cba192c3252611328e423921126a2086a64bc62b0d0132460c995c698ef0ed49f74c5b875a1a8c2da876298af128c6c040318c5e00c2624cc491f9e3f042268fb2989718c4be14c4998923f0c2288fb09893118c2258fb4988b18ac9d74c3b8d2a59f435c4411806e104261ac47d277d30ce1d7916b1b5530be2f087689847167c2cb97ce911716a42cf922290f31cfc3a58c4507da30ea426cda10f831cfc3a58da507da365a02dc05b25e91dde37d972e8d0b4d848cb86550dd24c8a018c031194519d602b802702f601fa195c7590cea0cac39a46498c92113c2248d688c9330e42218c3285ef489c61c84551afd082e10582f7045e08cc0f8862d0c92337c675874d1995082e1058cd28c5b1d6c3ac84012ec5082e316820b05ee08cc61e822f185e1d64342874d0e42310a342c2f70466082c3168c3d045e30bc3248cb48c5b18b417b823319bd18b617b86850c5a19d43bb874d0e8e32dc6e447858dde1b8c6a4477785ee1a143168675045e32cc6af468588aa195417b822f0eee1e146988d4f1aba213410482030f821a1499147c18056212c8d69537093a039c0708c5720a631da3c2c77705ee08bc3e0878510f236c4611817519721d1c6e485331115308e22a805725161b6c63d8dca90f31d64ac3484d8eb25b523e0c7771aee21340b6817b02ea325c3e08ca8909b1ddc6bb8d3508aa195402b842b101a202c3c5884d00fe479c43c802718b635cc64b879985fa31f23bbc2f7045e1ddc3a68d4e8eef0bdc11784550caa015c3bb879891171d6421647998caa4c8c3a686858db632c2216c6750e650fb63ac8c90872f1cfc69542f799860e5c424884704160fb417b8c2d085a222c621873f0e96311461d868506160cb43cc8c228d0b1d6462f885b186a4e4c620439784160fb417b8c2d085a195c3ad85a9072e167c2cb81f10d0a30cc1ff864b1892222c62186270e7e1a046229201244e30e2624c6ef18711a1610583ed05ee30b421686570d0a310c3a58c3b0eb21cfc6228c491896111c61a8c918ce614bc3994c4b8eb24c8c97486db18821dac1ae885a8d0b222c1f642f7885a0bdc342845500aa481a342c2f7108e21243e291ad085a195c1f687591922312c342862d0c960ffc3ad85a9072e167c2cb81f11a2a189c6c68db124021d146e44c4b9116312a648c2f7108e2124216865707da07c44458c9107fe192c3168d150c4a189c6a58d8d1b82039c23892c518cd345668a84670d021bbcbe64d158eb616a41cb859f0b2e35fc6d09201245132461f6888b05ee211c42487c5235a10b4625cc4b1922119c2308d689923195c3408c911a6a1bbc6b44c918cae1a0402a802b2a6e13ac69e8d7f202e03846488d9e85ef015421682f708ce1154655cd3d25da4a7464dcd9f1afe32462698c8085ef0fb43ac868519d610b417b8cc700aa32ac42591ad18964a7432b821b06161cfc64d8c909957312c32b8681057231e264dc719257d32463ac8d7910b635d2445c7590d090bde6638055253a0bdc0768d9e85ef10b431683ed0eb219b40738c9b1922222c39f82f7195631f4b6a8c6699571d64b6a8dc085ef192c3ad82f70406370463384bb0d7d324621683ed00aa4c0c6484c9b81da3692648c62d0cda19bc3ac8d8f0e7e1a146c6488b8dd64e9a342c2f72da919163378d86885b0fb411e8cde87db345466f8ccb04160e2c1c8842d0d06199c34283370c8a0e0c1c58c7b07da2ecc1a58bce90ab524c5d28347170119160f8863f1a3a4efc63d8c9b1b2510b60f8863f1a3a32ac665864504161d6c3ac862d0c4210b469c80ed1afd10b61c58391085a00ac224888b066e21541c8838b066e32446a8868d1299354663d8d2e90ab3534696866310aa1a3465793791b8921563478921069a21546e682910df63712445c42d08921d641c1838b0e661cd428a853302a20c2c6a18d230302222c3468c691a5d350e97c9240885b1d6468c86631a8635e439987350a2a14cc185842d256e4a9ca794d439a320e2c1c8872d061e0cdc4944cab9a2a) (ReplayFast.packedGroup 6 0x1954314885e91db09a4618485fa6464ea4424800110bd231e314803727511b1620183ff0d8a49642e646c58d8a1a1437b840107fe16d4276894d090a1b4c2a38d5f2dcd1b16342869f0d6a1b1446386f92a1644542da88ed0ec544561ff84030d0a1a7c35a86c5118e172426080a10df2542c43987d111f624eca4b8a19121123b61d183ad11d9444e25184a11cb5428688a90a122261d0c84c50a18e7e1d348505115a13e44543a39110a4030da48f34d1bada60e62683c3c107c123061b182030e42341a379cfa12e963f12342c97d2402186430586851a361aec46085cc8d0b480434285470d86100c1ff897709e2173492c88c10d3e23ec15f86f30bd9480600f8958925324a43988970a3d3082c14149598ed225dc4ac8fcca38310041ff90bb21ae111c87d45cd8b9a231a69ac20b072a0e0c14148c188060ffc2e480b709811a1646091e90d0a25dc4be895f09ce186430986d91a6a0a348e051e98c32182c20183ff22461aec92c48c18d0a25dc3b48fcd09e22302112c6190c160ffc11286bb0985256627884e912b1479e1da83eaa3833f042008fb10d0a25dc45d83ff090e12140468899047214547b2866300c247a28cbc6a121d5461e1d19472a2d30e8c8f75131aee644c4a6f4d5b82663c8a6a8cd5108020ffc7d08d5b1f61459e2db83a12f6543062da83a32f6523062e688c093ef13c44fb506588060ffc37b9258a0c757cc08593e29b9b11046e650498b0a0f7a80ec57711753ffe2bc8fd6912f15ac2ae88969f53500441d4fa7a32a3c1eb6f88749c4306c42e4915e91475e5c45148998ad6154444c4de9acbe20a42864dcd8afe22ea263c40307fe1ad42634dcba29a537a6e4c36307e512b6a3986a110e620642564dc59f1a37d422a8f929b8711246ff4dbb8ee22c4a6d9c2c7068e1cc4a1a4db186ca0fca6d6c3a32881365e1d49167281d363e2ee9700837f45a40df4d8d85920d5c1814d8b874655826c3c2c906ae0f2c19a4d8384060c126b9d1ab0bd9131e2e480b7098d35b641d8cd190da503a342c6851ada33442fe46858d0a17f26b8c20b1a1636d46df8c61278235126b6c8bb2a8225326afc8e301922422654cca9209135762ea853c9a6b22ec4a6489b8ace15b444d4cb7879e4f2a659c3cd244922ee45d8d5d089632dc69a8cb29abb0ffc65b84011f3d32ce20083ff1966429c23190a29967114422590b0917722ec20083ff1ae6357c11c8d711ada407465997a50db6357c37d86fd1aba4b8485f4d8184820fca6b6c3ff1ae6357c22086130c161a3c6b984431ada43ac1ff8d5f08021bf4bd24d6d9ae622ec1ff8d5f0472110c81180610482360411f8d6d1ae2184c30e8d7f0f72211c95b924306161cd48784d81a0ea110c8424d7f84d21f5a6bac591039932ce6ba8cb31f9d35d66b9844707fe3e8a6b9c4011f6535c68288443208935b620083ff1ffe3d3a6b0c2671d19357e6af90af088e43a26afc44d088642f26aed0ed0886430269cd0450892412268ad70708a611a422f90a692c711142288e229177258c45d4caf806e48624a9c45d1c5522ee20083ff1176388471484431c5d22ee20083ff1176113c22d90a4917710041ff90af0892433245ac5d1078e4702457d7bb0bd91a163b4801f8b9a18643058685003e17142e386b9116a23042d3c6a109d63f1200fc5cd12a61a1468a85a70c16007c006861d23fe35842ba83910706082c390876b19d622ec0e6812906c60c022d3c5a7115e171c657840119a635848ff4caf8b4e18643098401080610142eb85ad2e5e135c36c82a3195e330a68accf512a6182c201861d080a1c847f788bb0b8e3332342c5cd0c1618743428d150b8e22eca9c4d15a4fa1a1668a85cd12a61a146b0840107fe1214668c6fb19a1346e2e294c49a2b169c4a64cd18bae5452342c5a70802100c1ff859f0416333c67a8cd3197e335c26a80370df61be466f868519c533362eb85ac92a706c4305861d11761c8467445a788020ffc6668d1b1a2a169c668844312a5346e2008cd3088e110c69a8cde9a2b34546668403080a32dc2f885f30b5932de2008cb71a6a312268acccd08023efc68a844512a63f5a666cd1b08020ffc6678faf1f3e33342258d611f4517361ff86c51f4217343628d351a72356e2238fc29a731b142008fb09a6b10047d88fcd1a36112422086130c161a3c99e86fd1f8e37ec7bd8fc5047e08e43178f4f1eca00dc030949d2f8532de22b84431f651b162e68d511a2a10041ff8d350db61bec37e86c508b634e42218fb71bf23de47dc862f047e4ce401b8269196e5f0a362cd5108020ffc7cf8f771f523e9c227865b0d2237dc11c8f6100c20a44362929c9aa310041ff8d511f3e11347d24d51888611647da4d359966173268ac40107fe3ebc2218fbe99671104309860b0d1d258e4b1840107fe32ca65bd53d259d32ce6598e1d0896387a659c457088a389a4b1c45f1965258669a9150922b0b2446cc3b72895234e1ad973e8fd30f24bda42b7856e477a3bfc5c30fd236aa378c77f0de117362e688d912c6234c48a945312c6182c30e85070e423f2246cc91511b2254e66a8cd71ac23f3246cccb711a624540dc800d003602ec7e085032bf6254a448c2c906ae442a2e6c8d3122a25342e188910bda17ac28185cd0ba2173c200840511b22584b808d509123)) (q (ReplayFast.packedGroup 6 0x1be44a2862f0ce31304a80462f8ca60e541c5864f0c5e003401c83910b4a02549b6808e8ca701a4445464999ce19b432884590dde1d6c62b88c7192e127442587bb0fae098c35f86410c924decbb646498c5200dc3248c668823003467a833f05f2333c22c86ef0eb616a43ac859f0ca603b42088c410df21e1c3388c43054621e426b4411841630a401b86290eb6194497488c7109612748d687bb08221f5c0ff82630d7e190438e8c428cdb082c65f46538416091a327c0390eb6167c1c586d9187619bc39580630c8b023cb65925e8c5f08d415242f9999e165c2d484bf067e082c47782f90c9a18bc322864f1e9e36844a487c1086d193e00686450dd6082c3ad8759094211645f58949127a1bfc68786210cda1cfc6884645801a082c1ca838305061d6c3ac8d091b3209a425086ed160e2c5447984430dfe1914310462f801a165c2d484bf04160e541c182830eb61d6432786210c5e34246cc8269094223ca317c1f30ca6195c3bb8d21094224f217cc33f11de165c2d484bf04160e541c182830c5e0be432986570eee30ac2508b0704d234441958cf8985736941958d208eef116421b8c6507da3692317c20b072a0e0c141833f1a121ddc6cc42f98c5e165c2d484bf04160e541c182830dd60be4223845908c23d3c7d38c39006e20c43dc87bd108e213c61584a718ba4a246408253046a3482615cfa7259e08d464d82531a410be6375862f041625247a784a104164ea401a82f9191d2526375862f006e09a4a6e48ef8416366c6858db50dde00dc31b845911de2524991884b0f7653f40ff49498ca6195c7f1832b1a5123be0068db504161d6c3ac864d1b8223bc32786570c4207cc69448ef8416342c31b80372646212c324d1ad0f76104438e81fe867f08dc19f440d84d6314219fccf50eb60e541c58649067e19a426986fb054a1b6219fc33f04160e541c1859f0716165c1208dcd054e0a0c2068949188236bc6cf8dbf1a1a119437688ef1c422c2a4a4cc2b04163d3c6908d9b04d20a4437089489857082c37380ed185630a461f829104d2252657088e51c4110361208d3f1a2634f46a48c2d0cba11940718c7500de456420684dd1a9a1d046a589490c763472206c20b19fa00a402a8d3f0b3e169429f8ca5081a05dc185923700fd0cfe1ca838b07da0a9c663839107164a1419f8cc31d1a329c6774e8da50a3282653cce7062e329a710c6891a391dde13484a1162d192667a87770482334c3ad85a90b3e135499e86650c7a1b64324828d18de330a686c20b1a1a09a46df4dcd8dfa54ba6acc66300c253a2656d7a10f7127861488ae092fb1d6431d872092ef00ec032818d011d25c6302873292d71b04a0b8cea92bf03f48b0837b0399149e0d985c7263a149c258495987860e842db81c10f4a5c64abf494d869e44c20dec10b037924ee16084f123e11ede0068287050602543db4921801a0f4412a82c922aa454c0db978b2c120084b7f966691c70e341bf82fe8ef73ff47a74685801a1deca87461980124a02201c4030c323a0c2508e7a8c33129425390ae880743ac74684a3217d100658e855f1355007e15d8c08801b2484006861911c6007c4bb8685080225ac2d8840312e215241b780c509b1100e342840317c924a61a890489243007c80e491d87425eba40bc825102d242627882c12ea922ee16090c0914716d48b4489b86aa0b0444cd7532f310036006893a90bf13c42f6461d873a0d3c1ef45cd874649e214ac76b24f900560628294801b173400a801f001a448c4ac46198d0a100420185df09a9184e1e589288c1715ac42f4405879a464200ac00d076610148bf86130c32226430e860b195a005444d91c90d0a228c14a89089147005430988991136472400686db04c60f6434284011d3a3a5c75297a91d31226e202978f001922660068405112f0ecca414295adf20a52202c405001a131e1d99450880b007c309861d0e6a131c4bb84050a8e226c44c927f112d131e00f86850806131c6e688bb17ca2482263c01f12ee00342e684c70b6a228c4af88e309d20f3c2f691291076500448e48bb8c26187439a85791175250e3d2883b2f3124a61ab93b0912f182c30e87211286225c38c8fd291f71c64bbf48bb92523f521ffd55b107508960518e60803746542a89410801b23ec8f4868508020ffc9ba86850802494c1ff91e906ee1a7c26c8403260222ec5f28225003e25dc00a800d003602e406c83b5079a25f488a85470b6a0eb4a988d58844b47a436d91c1129a3884112494da3d21b6c30c860b08060ffc2c886bb097d22ee8f48685080227848f492230d3e007c4a68025117647a48e084bd22be176c2bb52238d0a10041ff9374a4330ed434c501d88061a1420084d50bb640744a6520784da099c82a51e988021a1492984d90b9a0ed4aa751c18d0a1004b975115aa821bf41f84fa784163d3c1348d3c9aa30e548f446858d0a007c4bb48c18b7613dc08694588d8b0d7c8c046858d0a1b144af85b308020ffc8e0893b1aa2445437d86f9090a151c27486d31212522447d88c11f4e2472460c60b0c3a23026a8c685129a1b144af84e11f9a1bec6a851c1a22a0f64b9151158d8a257c2748fcca0cb16442a24d5fa7f259e242fcd7329991b16362849d0d0a1b6c200840307fe173483292590df242ec86b90fb2382) (q (ReplayFast.packedGroup 6 0x5e62667c4e90b665eca630c3d518c132b61579216995718ec8d84ca78aba3082652c3cd225132762bf8fd69937154c2f44c93876a171c7048c890399323e2e78c20991b13ec0aa853e9917154c6b34c89af5a30e495e4c878ba256ba641c3a328760f821d5c3a10146540c1d54c81879e4b5a61ed4a5187a350263dc4312ed131e612a80ab019e51e263ac56506aa5ee2636c1070f4a4542634c18b2ae20f7a632c76b0bf5318e1d194de98c3176493b800d096131761e18bfd97fa0762629c355074644c2628c3a106aa3126b0095f298871c6c1a8849e988316f40878de8987f04ccae24c3d904a1eca10dc02900aa549410d431186220c3480a430f9e660c3c79240838112020c010481d889a13cc40e92f498730254020800c985b44d41bd81ce98570aecaa694b0805b095401691909853016494e405382de014a611c6950cde1882071cfcb1d52038c70241c181de3a240e04c218b6217a2001d15100063402603c7a310d62faa5c9c5c32ef22e4c61944c1882e02cc2604beb9a0236ac5c9c0a10d3e4d125a7c3a327ee45346c5400d801a44da589c00d1af92bb6006958295030034ba649e1801a5c824bec00d2ad125ae006956e928b0034b87493d801a5c0a479c00d2b2123be006962c828f00340a342ed801a0bb2472c00d2bc91b5600686d4911700345a74315801a0c520ddc00d037521e60069460909b00348a447d9801a55b23e0c00d25e10c9e00683268f0f0034abb425d801a09723c2c00d1a2d1dde00692388ddb00346c246cd801a5152338c00d0d9919b600694ca8ca70034a6a464f801a491a310c00d0c41008600680208c8b0fe4bd1462d8ed22c4a1cac66300c24f349ec8c9685ef0bdc1ca862d041619ec122462d8c5a0e5433d82f704160932316ccf505ee19141ca820b07060e44033862d25860bfc4b5462d8c5a334c2268cd68c9316eca2c462d8c9e45ec1c8852f0cf619b40f9862d0ca6190c1058383060219244b5466d83e618b4320864f0ca71bfc63d464f872245ec297838b0cee5d9c19c91b50da631ea324c6490e8e353c22c8d548c9335e422c8da480a700a4029807e8c8b0e5417b8cdb0ea2332a206c40d15ce1a84576440d8d4e1a8c5c9439599be0e54206459f801a5c5c636440d99ea0bdc1c1838b081a1a24634440d801a082c3ad87592e2e18843358242872b337c17b820b07060e441ca897d06010e5666f932b19ea0bdc322838b07060fac3b586fd0b2e16a425f86fb0b3e13541058395070633d43b586fd05061bec2d4866900d2374c944840d15dd19161c5838307d61d6416b96530c921dac00682d70c8a066c01d875b0eb21a0c3448621003a04a2324c38b07060fac61146458416191467f8d0f05be323a322cc9d05ba0b84649462f8c720e5a206c20b081a33f4629826d1a8913161d68a80886f29745c7968717e50fb6a328bf2872f1bf435d41d1811e00ec0e84379a422109a19fccad189d0cae1b186c085f30de43f642f7998e0be417b803f28860bdc11a832b067e0be43368437072a0e2c1cb828d054e0a942698b0d0ce209a46da8d891a5218ac37787d8872f0cfc17c82f70cda0fb4195803f086e1d6c32284c52eda0e5c337862b0db21b6c586826919125f0469444c58b52165c269862f0dfe13142068d7116161a84583464586560fb417c82f7007e10dc2d4859f09ae18bc2068b0c87db194c17b432b85ee16a42cf920b067e0be417b8235065600fc1058c54865731243368437072a0e2c11a832b1b3236d469382690dda0e5c26986ff1b6e0a9c4f043979b320394643432b846a0cac69084631a460fb494883971a590cae3368235007e10dc1ca838b06560a94bb6866f0c8a19241478c8108c6320c1f69291191a1cfc6454649801a1d6c3ac88e50c42191c3248c811916118c64183ed0e7e3232324c0e5109919161348ce286570e541c584d30dfe0a9c317832b0f0a1bac6cd462f8b3e0e2c322432b8b52165c262840d162a2b841488dbf1b3e129463142f785f210dc19f832b0c5e193c17b8b0c8c5f082c31792c50c923d3c61480e918a119261338c5d01da3082317c67101da1dda195c2f9067e082c3178649065634241348db48eef082c6148269187d0cae19f82f90c5e1924671820b04d2091c10581f30c5a191c687873f06563442338cfa71b351926212820b0c9e19c47a78c3900521924418467181da309a327cd9901da30f2206c20b0c9e1034685464f84d2099c63046498f72211c3248d2103e618b4323864e8c930154655462f886e082c3ad87590c861aec35f9741048d10de105839507060a049628d5088231be460342f9867e337c17c8cf504161d6c2088f4f1ad200dc31b862f1b3e19443728649086e4ba4463884b093a1eec35f81ff0c821c6c6d04437886e1d643e092031b4119261058f4f1ad200dc1ca838304c60a0441887bb10964ba421b8c6508c230e401c8069033e023a317cd6904163d3c3ad86f90c5e30e4230867104c6181c6039633093a0a346d093350ff2211c63c86488ce3118437c820b1e9e00dc3ad8c31106212743dc8c3b0d72211c146864118f2193e6d086498e7e30aa317c6490eb60e2c327862f0c1a533c8c986b909a6098c24e84371861192610583950b520e0c2cb867088230be467a820b072a16a41c185970dde333c22c84110c92) (ReplayFast.packedGroup 6 0x23aa186c8871216247c1a7888482470e5c1868123079a0f2c1e7837b0c2a004c00e861f0e6a23e448382b1062205841b29596862307cc1b1830f8c5e0c441878f2886230c5c188900e8c5f40f41888f32872f048c1e58924861b048c1e788df02460f341e583cf03e6004c0f88019123223e44928907072e20041b480d901920ac47568eaf1d620c3474982db031a3a3a1cbc123079a241c47c825112320e941e58925058e06bc1de889f02620e5c31780c52b4118be1e689070796249444f8131003a004c1e7816103e63c3c1478e90872f0f2c492889f0262007400983cf02c23c42091c60d0c3e048c1c191290e4623e41cb83f10ed21b6c69f82f70882186c0f981f11a1e34ac6a5826704d2319c6e0971b0c5e127425d8db91aee195c463439782460e0c1f888f922521834091861b0ece1aec1cb860d0c3e1c8c69f8dc0872f183430f872303e21a8c4898d0f04d2352a091c60d0c3e0e5c65f88a9110223241d883b507d223a439181231a7e090434f8705113a3c346a78109114a22f2474c36911512326440839703ea07dc1cc81f1197a09a46624881915207d4009801d03ee35541b293db076222044748399036623240b08c7e9aab22a465f81f503ee35546b483989aab183430f83b50e46338c09183691b11048e005801d0332048a454c8f907d60e5c1d883b50c3e5a0cb29800b03e200646aa88a90e3602e46c24d559232002c0f88019017236140518d549b0b3614136826b1fed361673382691ce132fe1cb8d851b320fcc1da83b10c1a002c00e861f03e220049228723197e338c7c482691eb532fe0f8906f201a32fc7864d999b0a0fc265fc269197d36161cb81f503ee36141cc8d8507d607c40d8860d0016007430f8cbd198a09a48948801248a338c3918d89997e3b626c2c3e92e2d35e622c93a891cf3fe481b82671ced0e5e0129179072e0ed4005801901724792400c1f303e220021cbc397076a002c00c80b911ce5a0c1f48e6101d63f32473c3b50016006405c83b10c3609041f9862f0c3e07c472d8f951ea63384b2988e705ba3f821cbcf81072e0fa47c44d718ece5eda6b4c00b003206c405c950e922f07d40fb83b32e5a5d1c1cc49138e36245a441c71b122521ee441810f10f501461d9800b03ea07c400c80512e5922de08488b686eb21cc43b87d10fea57041ba83dc9a930eec05e48db87c6537c16088da9a83186c306912307761ae4b9648f585760b0447a48a58d46229262ec6932cb92fae3d2886d17d51876a07914d0c39243e085810d115124362e9813318b922c6458890d1dee116c779490d8892113c77a48b19bbe37742218de0911b01f46ec4887911a0d141a18886911b220c1a4890c866b186c30681f30016004c0fb81f1003222346a088b10e2e35246b883351ad20c044f08305076202e40c68e491c9e023c6bc86bb1cb6243c6bec2691c9935e6346874d1cb135a66b489189ae335a445887171a8207c4bac89189ad31c6c4584d559c920b747274d499a825c5a674c7431f3922c6458860d0c3e1c82458cd41111a002c0fa801303ee07c400c8e5d19d23e646758f57017222c44f08f851a920e640e28ed905b6239c15d890c9a9307cc7b783d307a25ad46a48ea69a9f1a8c48b4d418c1a187c1ac835d1a821c8c6a78f85236e5c74b8f4d4f8c1a187c1ac87231a820d740f981f51a9e0f4415386d30ed63fba6a7c1f31ede5ad47538f851a935c7414788fe9a8b090434e4d4186b234fe38d8d4899c71c6c4734cbf91ce220408488a4916306c46a0488d911a22c40e996b5014247da458c8df0bbe44fc47c80a3014e02844ad88b11185223647c80a3014e223405091b719c632fc46f4ce383e20d741cb8ce0997f256c49b82bb0786230c2e481cf077224646cb8966929f07cc0fa96830dee0a9a1cbc61b0c1a5a0c1cb83f2911b223447c490f91020d54475488d8142002c0fa801d03ee07c405380a3129e353c6a2890f1aaa338c1368cbf073222347a784c301d237bc458812508fe34fc7a88ec299c7028400581f5003a07dc6718399111a3f1426180e91c0222c4092847f1a7e3b540bf8fd09aab002c009808f1aaa09b470080e91f8935560f88d68913b1a8c44e4ce1925a3d4c1338f80925b09b41358f46921f32f41368ce09163002c00e8d54911b22c444683b9076a243c1a7892c9a8b253c6a24d558b9242326a2c0a123ca186c306800b0026023c35d83411a89353e05083d307a25ad48fb4d458d1a5a0a4a7c94f0146230a4a7c3411a8a0284a3a8341014e07c46a7894f1aaa35a66f780e91e9d253e487871f129d35560f981f70b924cec0e7818d1aa30dec19a4d4f85ba352638c89109a8b0284a3a860d0c3e1ca430d81f303ee07c47ab826d1fc21afc2e4933b039e3f241bd80e9066a06347014d4187960ed48bc4d3f90f6028c440431d858e0c7269ec087040a090a696c21d23c11dde05380a514390aae1558777054934a64b18e1c9a4f2c7450e94651355348e0078005017534862ed84310e55345e4e691509a2704f41a38731078e45120ecc54d2bf9044e08981d89a230b241ad83029a1b170405297789a1716ec3bc4d099f363e443a28f9299ff170408581bd08121ea43d38819104a12ac2c6850a99fb0f0c15a958b2b5d337e1ea927699b704cc2a99710992b13a464a4cd389da)))) (q (q (ReplayFast.packedGroup 6 0xb72017c631005e381216ec2dd18cf3814318c0ed1f950b7616e802f805e3f2a16ecfdd089a3f2a017c02f27a63f720fdd35b275d00be8fe8ea9005e397c01c93590f721fe49dc8fad09024b147f182410c62312c1348f9b006607ec76d82dd276e3fb2017d3791fd2315c7d68481271e00bc3328c4b276a3f8c7f686f70d913176377939c986303947544c29a6f23ef40768e0500d21b9c32e80e501d63aa472f803915be3eb49bd8fdd08f6023c1208f9b18523c849d187c5235a1eec9dc4c29a50a06347ea93971db52b7e03481f904264e6c23a8fdd011e18ac80b8245032601747904a81846209fc7c38f71251230a4754496b8e9a3e6a3a8c7511f3521862da871b10c246524b1c35f0e6d256e004800502cd253e1d682bd2dee1d8a4a6d4cd2356322a49ac2551a4924b61a881f49247481c7364911838a4aea260c5c9098107661e381d8921f0e744a641bd8b7a06f2483c0351961241622989629203177464648fd8766593a02dc44d00b50806170820089271abc24948f9878a2b7a46fd4db2ae90c7e1e8831e919f54ecace41bb8bb606ea466d52d2de9229e1dc8a8090ff21e44b5438f871e574235dc3a5279d186e1ce94d0841f18e410742e784160b9a12ec5db2c79007e1e1801e83ef095467841f5a09217a2028c6fd07ce5a0a00ac8f900a207dc1d9972d03ea07c4140862f016e186c30686b9120e07cc12e83cf2d6a1aec37c801519711aee7b9828f1d5518be1d9972d0d3e07d40f88281014218ba0fbc8f903ea07c40fb972d224a0eec35d48658b86599468041f780a223e449b81f706f60ef443f869f0d6a0ad448083a30b7e1d8c43b87f507be0d041a8959711f918be35688c283ef1a7c43f86b503ee09741dd886483ef07dc0fa8025120218bc39483990776229a43fc2b512222412432c3c111861a7c6198341125a1aea394c0a50d5918be17b8729074616fc34687632d0621dc1a0951284bb1a7c012917903e6330c67a82910df2319a028c25d126e0a3447c861b0c1a07cc0fa81f1080a24d41d98cb31a6a0bdc140844100a218bc35c4051926a34d40f9840500a21be463b462f893a12ec26981f303e218bc6378cf918623462317cd051862359212ec8f90c5e09741aa889e84bb09740dc81f503e221fc34f8dab10ea1e0468080a110ca0a0243fc1f5037207c489286ba84bb186c30a860d03e607d430f81f703e2230c0d883bb2e5a0a0405b86b910fe0a9c12e86f919e921fe46183bb2e5a07d40f88281016e1a7c1e883d510fe0e8c46f487f90fe233c4668d8b0b7e236ead687ec8c5f18bc47c4865876e1aea317c1f703e2219431788c307421a4c3f6890f0682317416088db1a3e248a487c6150c1a07cc0f896c48c5f07cc0f8862f0d6a243a317c1f103ea591c140837b0c5d21961d1886492170d9cacb486583ea07c41dd8281016e5cb430d860d0d7207d40f883bb050202dcb96869f10ca18bc1e888df0682565c48548dfa9be1fb44ad886d197d21964a781f711be347c492886512cd32fe2df961c929f0d0446f83d5129d32f62ba924a9233005448c4cb99d4a0a4474b4c7f8b825de2636c5750bf9245e48b812292f30e841e185d122ce0f8406f9584926b0f3448b49199d2e3a941488e9892270e84ac6491185820ae447f48f58536024a46ac56f27f9224e2b791fe8e530f0448346bb92320074005812b118634fc306861f0e525aec4b3426d84da224c35d88cb8c1a002c00e861f03e20494ac746bb84da1aec461489384da230c35d834104da230c306800b003a187c092872112f2244c693483fa90217d2136c26d107e230c1b383411a7e0e8444988a5077a0f0ca5f88d491270e844529687077a0f0ca5f88ca907f20fc13688c311ea224c49a89112d0e2462488c351122124d62e183a103e20f7c4528c332ef21fb4135869319c5242e1a8834b1215224e44988f5877a0f0ca5f88de9127170c69f9628907f20fc0f9826d2b2e0decb9f94bf1126230c0f888f4907f20fcacb837b076e24d247ac5c307420f8447a9628907f230cacb837b03e609b4b9f94bf112620fa633c1f503ee33946738398925b0edc4964c4997d61fb235dcd3f0d7656a24bcc1f703e24b724b6c3591a5923d638b87ed18da0c1241fc5c312f220fc47a892c926b18bcb8e492d83ee07c448fc30119720bfa47ac3b711f10a261df964129c509b6461826d0c3e1854399828903e607dc1a08351066e23d448c42898b8607d40f8891311f2247c3d2886d1a0236ac8ca80a10d3e0a2448c491f874207cc0fb87ed29be0f7c46f83bd28120cdc44f964b06b22462489c5c3185509b630f86150e66230c1d081f703e225b449289130b860efc398891d2ef230cc45287ed0e2e1c6c3d2891922a2041c18383b711f209b47ac491386962492144c3b70511243e369802c921b16ec38c854d093d23d61bd959691d716d4474c3a306a2372c8ca48c9a3525a92463c56f0bf922f66708e5b125a35f4724461d8c3a0dccb4b48b7858e5a5a454c5d1194d2296b1283de8ea71564398875283b304f40ec489d87423122449c3c3077e2332443c5d10ad622162da85e891031564486487b8abe3082432c3bf2dd520062da96288d771aec43d88928eab3b7c722826d1dcd1aee48788b7122118be0f981f528610e5e1ef88650ea90c4647a8935057e) (q (ReplayFast.packedGroup 6 0x3c7a091c1f300260074186816106d65b3a028c1231a82048c131801507665cb46638f8900a2245a133c2670c5e048a133c8c304ce09b449b426783e21db47c48f5b002a099c13486ac8e431cc400046e985760052363d1131ca11aa6005801d0aea04a233ac6f32226355a32ed12f180d0f6e1aa83da8c63183400580130c3e006439089e1119518a62e88cfc8c4f13c4bd846018b6a5044a0744b5a25e321a207c5c7001600640e68d4924610ca62ba91fe85bb0ee448541fb86a236b2071c5b51905016e103940280a705e40ba8dfc8067087cb494031849600f4122402b8e820002014c443245d00060148fad00563f7400084591f9500060008f86805f35d4258400198ce3f2c0008fe31f0e00c47b8802f1eb200f40f8802b1fba195c0148fad0dde401401990011cbe3ef4754809518fa09fc034928924da12f4453400180563f740188f710cae3e1c0148fad0c521bac34097c11096212475491ad26b23ef47e593610002405c65c40319f0e00a47d68fcb00623f8c25088ed01c500c60158fdd0062016c32a8fbd08f23f543288fe900563f743a5805280b73e1c0158fdd185207ec01880291f5a00ac7ee86290d024ea4424849d24223f2c25090051fc6397c16e84791f7a016c754937b251209fc7ac42dd80523eb40158fdd03f618a43408fcb200a397c9d4884b235a1eec24e80311faa1d2c9588fed1db6103c7ac808d0fae098c01c9751261507ee0148fad006e038e1188f58806318040188f7101c63ef47c3802b1fba19540148fad04623d644a48fe3046a3e6c3a68fed03f6212c64641fba35a1eec99a87d7093a098c94d40e39f0e00c47b882311eb2038c72f8fcb03f63fa42698c3083f700ac7ee86ef00523eb432892e926f62124754885305261b1a071c0291f5a315c7e540319f0e00c47de8fcb006700ac7ee80291f5a18a40fd40319f0e00cc0188ea8806700a47d6802b1fba40047e54031896a3d640188fe31f0e00ac7ee865700523eb431484d31fd2405c37292e9000221249d48847093a2a0472f90051f9500c625a8f59007a07c40158fdd0cae00a47d6862900661a044258849235a211c0188e5f04763e1c7cd92ed25aa3aa47908c39275a3b6c3fb8fd4806700ac1948fdc805700ac702863100663dc2015c02b1f36197411e8f58805718c47b8805500523eb401582dd01c61f1c3c4880b27ae01fc7ea81751e424a1433a440f80523eb420792b10942128c76d8fe30f32397a071c0e30c4e3ef43188f7109a63fa4a728f868c4f19747ac81f10c623dc402a80291f5a00ac41a8821256e3c84146830b0d5220343c5862700fe3b6c0b6804701f2038c19395a281c701dc07146a98c621cf233ad09d1f790b7601482dd1f5918c611c86008c4f112433a46019f9618c470240298c0238140148fdd0c4e08e47b8462780523f743008e05006708fc31340298dd23d643008e0500523f2c23f8fd508821aa47de865500661d44424921125de016c7908ea9096a3dc40f98c391f0e317472f47518dd23d647e586a91f7a31147c346e98052180470280330dd23fb46398c3705fa448c04681268dd300a43008e0508fe25aa354c6011c0a4e6c23a80291fb918c60768f868c4f12d47ac46018c623e1a014c033276e3fb43a687511f3600cc9db8fed0c4e012437484b51ee208d47c38e050052417ca21849d1fc6312c37582690f7a1eec427884b0d52180434046e9906208d4374496b8e963f52418c4b51ee11d469df8f588dd325ac70244738c0a107a194c6e91f9500ce7c380331eb2192c633921d08e6319c0198f5904760ca239ed09d1ee10ca63a88fdc80a73fc44318fec80671cf475484731fba3b6c019883100a63f8c194884b0f764f1c17a8e5e86533f746588e051fba25ac2698ade80a738140178f711fba00cc0fc86eb18961efc3dd8789109625ac64b80530ca23c847f4832926e525ae2338fca90633f7431588310f7a1eec427884b12d63f8c3758269186a32c67de8c8d988a3f2a61acfe3007e134c23a8fe9259e127420e496b8c56190c7e593af0a863ef2418d3c71062312c72f82631fc612ec944473d88e63f7439e8f590c5625ac0708e0508ea3ef47e5805b253e4eba56fcfe90ca21b9464b496b8e7a3d642398fdd1db600cc4b58ade98531bbc7e5496b805e3dc406e8e5f18523ef498b8fed046a25aa614d2c51fc6312c3dc921118511cf60708e050462038470284731fba3dc497687c710161cf47de8c2980b63f2a3a8c7511fa92b7e0708e0488e719747ac8473186a3f52239c65d1eb211cc56f8fbc88e711cc9df4adf8cba3d6456f8e0504663dc476d817d004e015422992ae95bf12049df465d9f9612d47b88f8701da08e470244b59f0e00be25a8fad0c6238140178fbd191a3aa42698fe91f964e6c7ee803f08ea01a40fc821318aa2b7c2318fd4896b32347548637006e18c4702802f1f7a33b46778fcb01d6397c01c8cb118961f5c7f18263057e414c24e84bd096a32fc7f4865d185235e422b8fdd1faa4ef49964cbf991a3aa401784d31f7932c66468ea9005e3ef43dc8847196232e62698fe899633f2c6468ea90c6238140178fbd0cba0a44614929d042e115c02e830b1faa447c7904c8d81ca3f2a16ec45b1f9500be01782dd1c0a113c7e542dd805e0b747d684431f950b7601784412656) (ReplayFast.packedGroup 6 0x1d9c0e2893f0cfe2b7c0e28c55127d2b7e1fb83f915bd25ee40c80a1095525963b3897a917f07142fe876712ca22fc61888d6925f24bc2b088d6905b0ff41fc882c98af1dacbdb4c558ac22542622c045227931060f99330987314b492b4c37a4ae255a3c3c3bb224202ac0e680b10f0d30d61fb83fd281e1c7c9104c318ac2251a614c71d1fa524de4b489370ef307142b0894a8a3f1de428f446d87ee0fe403e846c98471c6c1a885bf1b592e2e272894096271cdc0004aed883a106c002976095bf3e8c7e792c11f652a0601f8069011d277e08a814688d719fc23544e389c6252a3bfc3f707f61dfa4e1c5611f8126262b7944492fb45b41a896f692d7171c1dd91210016073248ec71d188112b639b8720838b07142a384ad11bb24dc4b441c5838a237498e88c4838b12b40e288e112d2340ca32887711421fd4a04891d124d25261a596ea883310c4bb4951d14c213e427d86fb2d8e104420c8310927b164c63d482d8ef220b429048dd838a2382468c5c307ee0ff446e4829905257ca256c93912d623442ec8969127a17f4a268767095924f62a388d691bb1c6449e902a91af170c1fb83fd27e61c6491048d18b8607141fb83fd11ae4fcc38c8871104a14242a392570bfa23443b3894911b925ae0e2896791c21d34462495f8ece59e24a4c3f707f613ac3bf49458b8e17da492c3552dd5245e16085bf0d42320a3e5c7192c51071648b81c50f9617f43b389388f97245c92b87ca8a230fdc1fe83fb0b761c6428847cb922e47fc2e388c5095b25741d783f712f613ac25641c5922e07142fe44ad814a12b20e2c9250f96245c8ff85950b26175c1ec876b12de10c45f2927f228e14f437d86cf0d965b1c24581c5007e17fc3048735065a210a3e5c91723fe16bc1e183a3035e0ff41fd85d30f961fac43595bd0e9e0f7a492c92512de25a41fb83fd0e3216ec284882510e2450444985c7118924f69f887a68eff1a843bf493787ee0ff4498c7190b76488468149258ba606bc2c7c58f12d1248e1d183c328cd245e2ba89171141163e2dd858e922f15bc48b896f0ba625a40d783fd07f6342a490c7190b76142248bc56f122e174c4b74917905a151c48b896e8b1f0fdc1fe83fb0e324fc42c7491787fa0fe409985208a1f143c2c1851284370c5c10d490b840e1a2412648ff84aa0df4167828322ee010c01048f3931623be51a8a5f149618761a8861c91db080c971431da6ba573418e477987f60ff43bc48e5884a1e52465c3d12635230e2af940f0c9221d42c3881b10f5229e1a5834d068e270244fcf8b1f26111c7c6488b8746545cade488380de456243fce8712451b1e5878ae72d0e284a33ac6750d8d120601f8481265104960209699024921e62ec88538c4212c2427c2d70e361b047cc484d8ba22b1a425c5ed0bd61744424c55d158d2106b9485ec906b177c24885c9062220c41c58383096200340e648318362257c2d647f7876a32023ecd02b0abe35ca3e0c305047e06aa3dec3bb039d1bc637888728f6f175c97f47999d92085610a87991312043c4ef47998212043452c42159466270c0858b8a80b30a3c02c82148017002c61c40838016020a3c4c00b18451e1e0058c608ea3002c644474d8016324a39ec00b12411c8e00587b6801b002c006470f80162c4a376c00b15d91ba60058d1c8dab002c45346cd801625f2354c00b10fd19c600597348cdb002c387465380162512318c00b127918be00588f28c43002c47741478016051a176c00b05d9187e00588e48c2b002c36a460d8016222a18ac00b062906ee00581ba8823002c43c440f8016213219ac00b0fb10c9e00587c08623002c19342dd80161e1a136c00b0d99099e005867083e7002c33641f18016194a0e5c00b0dd9071600588408247002c310402180160082028c05d257100760e481cb06f600662c884b0802705cc0bf8f288017099c005812300a2004c00ac5e12b7d004e02881f3002a098c18886e9056257a447f400b84ce01440e2800b0dd224c2005c2670246171c028931d002a098c188800b066a0dec0e6819d0c29002e13380510b8e048c2ec85fb002a098c188860d03e6002c009801d03e200641368893211a108404780bd048e1bf41bb426d84ce0144091801504c60c4498e826d0d1a15ea136c267024601442e385d90bf600541318311263a07cc0058013003a07c400c824718aa11fc23c908d017a07ccaf4837708224c020e2c12304ce01440f9800b002600740f8826d0b8e176416e862f038a0734083931d0bf618541a0840f048e315403b88930d520d64ae384b1077a4c742a38937074631a444f440f84ce073400c92b30dfa5cb41bb9550838b099c09183b905ba18bc0058013263a103c30f81c50d52023c8f2461f8c1a187c1dc87231a7e3ba2207c2670246041c20784910b8e17641c1837b0362007430f85ad0a4e13fa317c5c7066a0dec0e68615033a4c7230ac1f3002607c412282430d1a4b0c98e43358bb207cc0f884b124960c4c0ca824285bb099c09180510bb2171c632426d8c1a187c049872311063e12091c26700a2048c16e863106b224dc44f8925169e259a091c26700a2183430f8723024634fc7c2801504c60cd2091c9250c2a187c39a80010c1a1c8c0f98013003a048c69f8fef04da1db40b5830d8b8e506a136cf6f062e))) (q (ReplayFast.packedGroup 6 0x84c5f1941304261e3460e912305b2041c2e381b11029226e2bd9256902b2c8c1d682bf0bae124492b8547182216ec38c93f710e2209428684f5198e16b23e7c71918211e3660e8c0509d61a8460887190f191e3e38c8bd88f1b3f1462c8fc88ef34f2482f92308d570324079878d0f1e44bc40a93f52b5d186e3608fc88a170ee445f438f8b864d72109c94b13ea1aac46b87790a16084c274838f143230121c7c61b0bbe161436687ed0fe61f3c411886d10362db42e485b52c3a1a7c1bb8407260e0284b7e871709220aec1d1825104de07e42e485b51822157ca07887b071e2e7a366d51f16d9186e2c296ef164516162748c04842725a42c283d50b6a035c6ce91c30da604bcaf494c70426087c10e8af512b60d24445861b0e2e2ba4366822f13c116164ab85848a17226c2788c1c871f161c1dc838f139e142a4b4c2bb0b09226e3bc889b1839259e1e08b6c8ef31de45f1496585ba58e24aec4992bd91aae4fa877911ae29cc8db83af0d56255c5b683c12b1a042c6084957856a2db2355d4c10d5640ac5ec46ab8b6a1e9441d86ab0bd125465df8737129f57bc00047798ef2252e4f98c0d0af2159438c8093128f1b047e947798ef246dc46b477991ae1de44fa494585361da23bcc5b5079e25042b587792246301427485ed107621b48ca9129173d1de65b683b5079e2c8ca448779180925065399465182124fe50b83ad08da299a49cc3a92a6524deaa2831491af235c60d492f8ba2247e2368bd891af16d4bbb8acd125e0f0c1d1893b183a27d446b891f159a24bcbbb89370da624e42748c050eda578a49cc2550b6a17acb748839018a44bc6928d6b178124de2da83a307862c8c15d91ef0abe3042497c8d717c5247ebbb891f159918a61d18628923f2f8c1d1891e925725644bc892781ba03acb7449218abe2d8248fcb6d19fa2f8a46ec2bb2df5235e60d88d7159a23744fa491ba32a28da47fd185107523de164910a91e311b45b048d791ae2b32470c5d10fd2189c56e48dd8b6a15acbcb8887178220ec1ae886d232a58fc5cf48d793ea2db42da80c9079215aca7348d18b6a3ea444348c988da2b0a462d195166507ee38d81fa917f171c70481cd00820f4c43c809524ed22e613688fe91430f2c1ae91e68f431e848fa4899876e080c164891e8eff080c349458f8b8a34da2c2c355113102b605682ec8a230d540fa446da7ee46a465343fd8fd620e443583df110a1d3cb7e43fb8ece31da138c0a104e1070e0e189390efe23720e2c5852f5d070e236851111c249744b788a1038607142db81ad07fa0fec2a8937088db163c23681c291671d2400045118efe14440e2458f8b1e0712456c64708351dfe3bf81c4914307142e7896e912b0d5cb1f488f8e2e3442444c4f92ae521f61e0968c8387070c0e2454b879e17742a58cb6906b021c0a18081004120b609896be83cf17740f981e6904f52cca0e40b3815a02cc010458f8ad6163a40bc6a3129d203e2e885b507460f0c2f583e101ca076a0e1c9690aba070a3bfc55d12d11de640f85df0a3e44d22dcc0950346215c01c80208b1f157444a451f819a20d20e1c1c30a3e23122a5c00b0961147e4b781c50a2223842ee85b511ba24e41e7896929b623c461a8823123620ec18a85ed09d22572288c1af0ba2163a271c0c51a4112ae27d815502324cfa235c3cf0669077e1ea82dd03bd0fe61e9938087ef16d44649194838725a40e189750b9e3084456883a838b25d40e1c1c5038611ac407877f12d223142e38f272692028408384e307ee0ff41fd84aa838b1de44b441c38b72070c2e981c50a220fe409988a087f31dfc0e181c50ba6144409e8927079604bc4b485bd035a11ac1af8deb06fa0fe419c451192d216f40d6882c838b15344b441c3838a252c4b4854b11c211ac407877f12d20f3c23697b728fe257448d80a510fa4fa40e1446d92d22344450446b901e14443bf896908da07144b7894b118a25942a593f30a3e11aa288c77f12d206e42e39349020e16e44b381af0ba61442407c77f038a203c4a584ef12c9203e0e2894b101e49f21fcc72d07f1203e2e284e512b916e6236896e8a3f21b440744e3af6e25721fcc3fd07f2147a255c5b90956205c285446b87ee0fe4235446d89c615c42a388bf116622244138951111e11b440788ad904623c2413c88911661dfc27185710a8e0fdc1fd8827112a11b4407881510fa22e479380a10b7e12aa43ec3f707f602942e084aa904f138c2a385b910fa209c478487d911222cc3bf84e30ae2151c1fb83fb1026206423684ab01420294793887c911322cc45f877f09c615c42a381c507ee0fec49f8889128216e446888f1115a209c4bd8f26916722fc0e288b311ae24fc275894691af139427789569167071427188bf11ae1dfc2b88547116622244689413115922ce0e284e3117e235c3bf85710a8e139444788d1282622ca46bcb8b12a122fe4b484e30a8e235c45f48f187ee0ff449048bf918a1dfc2e29349020e448c27185710a8e0fdc1fe85bb0a16209c412881310e222fc478846d114123c60e2962b11e122fe3bf85d5038a17ec3b3962b11ee13bc47848ab8876023a3bfc9371271138e27185d50bee24dc0e2892b0b8e24bc45544e38baa25142718adf117e1dfc46244e395be071427188be95bf17f43b38c3724ae) (q (ReplayFast.packedGroup 6 0x2f845a68ab3190e44bc41c8be1156617442da912317a617aa3c3c0030f0e2f8a564c11d1b05278615d8b2292f32b7415a8afe8b3b46dc4ab42dd87aa09541dd891b005e077c16e82ed0b3a44d2017c141022a00ba4abc00312ae2f8a4b3c6d312cd24fe4bc895891e3321c89788390ba2325240ac55d18511b36304931e838f01940b540038d9a23c400186cd127e1714a05893f038e000c08c89e1183a171456480c5000e0ca44b780a117ea13bc40a4ac98b8a0ca45b68acd17ea03242778e9e93c3000c49f85c502321b340d985d9079e5eb4a6d814113c20bdc24885ad09fe5c1495087b693c315d4a26493f80061b3449f87671f1124fe0e389e1183a24fc2758c0493c3240c366811912830ecc8bf493f8b862db46028acd0d4225020e3c1190d9a071c53988bf876a520a0e3c0030d9a24fc45f8a7302320b6408a8f27229e17142eb941309220ca464c82f72542071a49fca7300060464366914f0b8e504c1948c05173e30745fa83a90cfe1bd245fc74d14e51b36001811917c60e8c366893f1592170ca0489e1117d24fe5658299127d2b2ea0489e1127d1b365f1811900061b3453991b70532453c5654ac985322b224b3c03303951b360018be315be259ca4f86cd0fda2fac602493f8b86527c49f4adf97c6000c08c8a73229e259c565cac32c5216ec6084ac998920f8249fd6290e322fea400c4eb0d55000e60d8003074604642da893f2eee0a648f8880107c213a43f5912f159a301456181db26fe037c4ac8a72927f46dc49f4ac3973e1c7c608493f9836000c36687ed123f21b43e796fc92370eecb66485da2ae49d442e490396463014a448b6c91f302cc8d248f78156164c0a382ed0209000e0018be311e323c408c44b5a2fa12d2478c3cd22fa1f3cb58484189d209541d98c050d6a0a0c3699315046610121f7c5b507de23fc2f547f78b6a0fbc8c2883b0bd617b42e8972a87df16d45038e431235093e2da85eb027346a4a2f4003823221040018139049e306c08c87f707dd238656e965716651fde1b2878f16d90fbe08c83ef0fd31fa454a8add0ba20eb447847e98fd20ebcbbb846d1586321c3d88b230f4a52ea3f4c7e926fe1e3a3f4d777127d0fbe5b683b32eee448c53983ef0f1f16d45668b9f2cc6321a1f7c6b50b6a0b8c3d8883b190e5cac2f442e38f4a44b2127c24f05c60fbc1b284b59646595c5cf43ef879e45f47ba961b17820d1c5cf42e386d229cc1e791e6849f0f3c1d983eb0bbe0cd4b6580b523c904ee2f594b7107212d4542413997c22d3409c8ab30ba2321c8978839194e2f6209cc841023204e457f80ad149e1e3cad24139a246293c1d78be12982247a056c5df0d36172428f9327015a30b2001c84102322f8c1f7800301262da460c8b9b0e3604ec09c8b1e8277536412896c114dd04e60498b9b0e360ea45648b690192448c537916d10d621c443a87dd0f023404050978f07662da45df88f9058e0d1c127940505c5000e09c800311c22a54542825129b2316c5038873234a1f44050885c827316d45b58acb07920324a73855d181d000e1d9816d22461fdc09c800306be04ea09cd12302721fda09dc4f10b6a17443f485eb107621b447b88c4827313c409c887510362b7a09cd3f31585000e1d784f10b6a17443f4846d0bd6240c5a0883b078e22d43d2886d19ee04ec09c916d00052b7eb9585ec8fef2b7c53843ef879e04643b4947f19ea1fdc53983ef16465364ad2871b17390fbe1e783350012177c258961b076602d41f78e6119222c02420cbe310822d840498c03ad5a5ac25c5c3ad08d92d862da8acd16da03241e4972929cd21064208b610126300c537966117352d8660284e91ef5210608c83b510821a644a84af58b22553a420caf5180a13a4420883b10da517c59147838ba21e0c6434af5879e299c19a4ae9823a069256fca270fd2281a533c11b01625efa05cc0b912dd23f636988fd0e05046608c89f4946f10541bb49e1877e2f0244dc759203104663c6811905320d54b758c108f0f0b0460e429987862b3208cd1b70231070e2e3878682331e34109811913c22db42eb81c30b8a2c8c128951f0fd61f4c24882b50782226c64c86c30532032456f489b856a0f041d193070d3e2ba464141c3878228dc0e184910bb24c7444d84c10a3e1cac23c869c93c304643c6821313c22db4b77951f146e1fb4aa98a6693c3084c08c878d13c22dac1609123144e2fac3f68d6295d316042dd8cfd158527863c681190426278451bcc492a3d278608c91230f1a0f040e1c3552dd6299a001c1c300051dd60e187748c07070c301411984261e3408c8c052a962c8a08cc11913c22d6c1e083552dd62fea4f0c87d16d9046608c8a3713c20d54b758b6093c3046451b89e118092b7e1aa96eb158527862df82b5117f1f3cb144119980a2db42df89e1056a58a408c871914cd0466a8f87ef0f3e0ad41ec85c707764c7489081cd117e151c058810706aa061c097861f0232459251bc3c307822a524f0c3c1077e289c5a089cf877622fa3c6c78d13e9250605286aa8f1b1e344a0497b8da6351c3db84770e0525d61e683b304aa4b1c8c0496fa68a510c8e648fd91fa08dc2024969817e1d9c73046f38d42570a33ac6750de509ce12882b104e5252e15f8a1691af0294272856319fd205688e8d008f1b) (ReplayFast.packedGroup 6 0x1dbe4fb84c91f9915a655e88b517650c266008a6d17be21f45b342778ad210c4220804f024e178428a876f0a8e1dc45c98edd1f7e0c2ca618997100a20248d6830913a6381c02b92cb0fc634840628fcd0b6a09dc27889991412519456249d3888211fc2418faf1fbe3f3401a84e92a6d1f8e2f085690ede1dc402782630882049c76e84311f7e265c40282010fc5265e28a84270852197c02f8b20840346b43dd932504023ebc9e28f5a8edf17843b880c71fad15a62f0857f009e2e6ca6181270bc21dbc7eb8edd13a60854276855b0ad227bc45d8996973717845c9c36b02be56c25bad25f260d227e6e2803f113d125624a80af00412d8604c84d696b70d9ca124287850e0a14023864e969b01ac8e24b4187760732565d2c30876018c9468544959304840e4415f82be2b224abc43112ad24a616082b5125126fe2ae8b4a914f2b2cade415f914e26fa0abc15f02ae0082599c34d15492c8600085331e452c462b9868d16030234b474aff8406449256fc6db0df61be47e28fc11d3e1a747bd8fc30c4a15fc11a84412f823d924dfc35506a226fa56ec71917212b2e8ca83a30e325ebc5bd4ac9914e27241a98b7495871c6c38c8b84952b13c42748bd4950b0d0c0fa4a718b264e82357c6b70d5e048a24ac495004129be2bf94c90a7a216cb71492593d22f5c4928c00949f1c6428649298aba2d92491c4e91815230ea458b88915f503c4f84851862213ec2689768837713ec169870f0b5a151426581ba901f340c5b34797821a230a3c9c55b0bd9125632784948c3f165404f443d84aa187a113c43d044e19e23bac4f90e291c3e26885448c3f0eecabd44e7815604fa18dc25522c60c6c42888ae86370d9c1018081293507be435887510ee44bc40d87f5101d04fe0a784e6824302ac387404f8c3e1744527804f0b6a031c2f4883b108a21b43fa811106aa318a088cd0313e103de36996a6818f15742b589f0809f187c52783c30ba2448c0dc85e10a2a05b448d85b512520b5c8a5811d273e51d43b685930b2202ac76e8021009e053c79180f714de151c2b9836f0bd204840638839107621147d787e110da1fd401a81110f261e5c3ba813f03d607bc1a58923063529be0a7853d00d2068a494c61f149e0f0c2e889290bd220ec422886d0fea1f7c6818b9892530f0c2e891230aba30045cc84e9073a24a42f54a4fa246289e5eb8a1789d21784497c76d1f9922be05580208f7b0eec2c984fb0f7a073405881288c3f448c497861f1572266c560856b09d217b441d886d1a062b1a30fc61f125e285ca6191230bc20dac45783552c8522be4f489f113a2271c274855d06860e744574a17925e448c5eb84e92986285c4ee8baf069a0b5c1b58f8e942f187c5c44a07870e536c327492fa24624bc55c8ac1158e13a42d9884b2aa620ea4f9c14f285512be2ae84ae93c310ec2a0497989c244ca273c145004112be27385b30e321a8490a887110e621d44128819103617942c48587095e51ac9dd4959828a04540d24957a4e6053ca8e495185020a1431c93de9297161c32448b7868a22da30fc4ab241a187c188815b03e6193c4ae492f9236051ea5f838503c2052c066814713be5212493c3bb2931240e1e5967891c30f348f3482d878e20b246ec011000a04a206ece8320a2037475c48c993d655f44f948c584aa4b4c8c04865a95a0dda1cac0370c6e0e52420c3511b4650f43d2837329411fde1aa87e9aa9a57d23e7c37328791e3e008843e8c1b12448fd860c8f0f27ac7ff44938926048a3bfc0a512b11c3e05880208b0b13c47e644b59036329a14cc7711f9904ee4a194ba823333548aa40038006046409d82990e1e167408c800302760a643878585079a0da48f384b50efd16162ce878e8533046414c83b3290604ec0018119053216142cec76727d916165b682b918390a6609d89570f0e16145f1859d14e60a6436996a70f9e2e4c1a58bc08f9f30145e0834b1a1916164ab813b0f0e259c08c43ef858e0d1ca1e413b8232000c2c283ef027622fc5918a730f9e569209dc13b163e0ac45b4413b96da1fdc43288412eee16d4158813b0fd213a45884865942e0ac45134841879e44a442088e1144d21061588b228fef0ed48bf87e912051e3e3c78b6b057e2b723c7c2b905622c823bfc94b14e10fbe60d88c50b0a0ecc00181190efe0ba48db878f2eee21041f7478f85d20ecc3fb84f101d629c44328b9c8eff23142c28119128223245b68a73190e1e3c3bf87b091935ddc50383af1191231608c8585118a48644a848c582321614533846b22462d841748ac30d8230142748fc88b0b000c2ce8585118a2f8c15d8a17150a237458f48c5800616742c288c5125e0b044938c1914de024c36996a717362efc1a182c7287a3032493c5b505322b34b8c89271a0229ca497c59d0b0a2f845278ab3075e24ba462c8c5056a289c5b48a9511bb170c4938958918b2f845a68a4f156616d42e88c870f6244bc3d288391a0203ac2f5458580061614387c9e117c5161660d8be3118a1e1c2ce811903ee5ddc2da870f11ba16142f548dd907621b456196fc8e1f0eec12a811d176e0d9c101885122c61c3c17f48c5800623744bc87870b3a000c08c8acb056a2da454a85b50ba25bbc5ad84e90bd620ec422886d0fea5bf4631871706822b244624acb8b3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc4cc466d8232265a013c04f101e19b435a8119004e21645ef8a5528ca2772407d723023225547e6466d8cda5c8c08c804f236e52bc56285b51fae17a441d87a5144a13c4494857313a519b6b918119009e2b147eb880f0cda13c44948a5317ba15cca3289da8cdb17b441c912f12ae321c510866d1695203eb918119151e2b140278027101e27bc2788be8958b3f34278855d17b92a3eb918119152a3f32512cbdf0cda29524f7c5ed10761e944cc49d394a62f7481589da93332f7c52a902b13b9265e2ae8bde92af28043368ab092ab13a45eb487b90f646ac815492b97522e9c2048ba4925313c42768bcc919b121401f848a91531e2c1934859a73e0edca5f81e1070e2164188487d876e080c1ac95ab2bfe12fa407d39f076e52fc0f0838706220834b5548098bb61aa4380c41108724bfa281c039249912fe1db94f0882b106c32388cc861315ac4f441198bc212fc20a81190d6a1db43804119897e009c1db83090a06046220ac5e1009e0c24add84bf023216dc49583a1004e1dc467991550abe1054aaa83e105825ebc554450391fe16dc49583a1158213a466080a50bd617b43d48ac70b12140c4aa455f877e2aaa25fc309023216dc49583a1004e0edc25f877f15265ebc54782c906b2080c9aa82ff0e2e041c88d87a70f4a209441d93bb0a0b161c65344bf823216dc3f687a52e921fcc40d83090bc2212c07595be861312fc8e184bf0232009c027850529860e842db978507c20ad418486b50abe5d2405095aa8abf1eb443b880e86130e84bc283e1056a0c2440484e9198246ac2af4809af5e2cf2282c1190fda1e942db9749014212fc01395290bc21db408c85b70fda1e94ba4911b0fe6206c436804f061214142c2c0eb1f11157e2f6855f0ab626f45ad8b588a0b17b428296fc897f46dc08c83a129865e1425f88450fea0f841ef82c1056a0d2c5a244bfa9865e1408c83a10b0a12fc1ef885f06962f122c2d5550bc21dc42c28c168f2713c460b44bf92520f841df83c10aba2cfa14cc2c1056a2dca08cc04f1332046425f88450fea009c14c86b50f26095436993772bc6449411f829a8f2720ec436887d12ad0a662f087930ee222a414684412bc2348421882a31f7e31bc7b94119809e26642da84bf107621b441c912f004e0464218829910ae095436984d92b361a7cb0e42998bc2013c4048298917715745028c87144904662f0804f133256ec25f8839225e009cb0588570232265ca1788bb06ce3e3a45dc5e11175266602784bf108a1fd48db94c3145a0ad41f189978696291a4abcd03144924fe15a8a2a917715fc7e048a994ba282c53c84ed117521f642287f52a3d215e5058c871459202627884e914c51e4ea8f8a2c897f16d43c9804f097e215c40484f114da22a4af086d310f922a64548a0890af12fc3c9804f14da348406b8a2d056a0f043e548098bd617b42e8977a897f013c25f84e914c912fe02784bf0bd91e4e0278a5d14da13b43c9477f856a341a336d3f30aba3c1a25fc55d14d910a62db892a882b29b460b8ac7058224fa16fc63f0d1d080615a8b6480571a2437f40278056013c10086b505be1054af086d31a4203142f085b50d821db47f78ac3004e3f5c1b785730e95009e36085e10eda3fbc69080072d9204ac2188fbf0a2a151c063885716ea164c0138c7a882b013c2f0876d08510b7e01582010d6a12442ed85e103660b7c21895e10d961b3c3b6877f029615cc6c785410b2616943368415097d0b7e01582010d82470c35a804f0bc21db416f8ac312ae202216fc5e10eda1b044cb8fef0e3a0b7a4cbc6c117321c6421b895789da4402453c2b503f5063e063818e8eff530c1b5815f1f390806b9186c1009e229c7f78ac304c610a422084311f7e1dfc2ae8fd70ae6265c093880504023b72489c57312ad229e01588a723865c8c02789131f9a13a47eb85732e4d244e2ae8308914f5c8c36088a715863fba453c04f0b6a244cba185ed1076211443687f52986229a489c567086d2426274878290fb28b43148a0a8eff3004563877f14d920265e48a492d0e2e0216fc43709da16d45cc8b6714da0ad41e089132c520b7c17097791e9e028467d474b958e2a8c3cb899a89973ec47e1844708aa3e8401f8dfa89934f1421186b3262a0a14afb8b60832710c42ed841903e60334bad40db82b6036a0c7c1271da23f042768214804f05b43a7874b1f3a3f7c0c9818f046e381c76e8f73004e48aa13bc03f252d075e26593bc80ff27dc7e6402b84ee00ac2a38573099216d43608fef1586075c03f8fcc83af1b047f7857319d2151c1a0890903ae2e3438e8bf08fc71f8c40484471b8520267da84611bf11f8e7cf8fa508aa37da03fc4ed09e22e346218bcc805709dc2ed804f0a2a132401588090a7a13ec7eb8fbf00fe1f8a404c4310fc713240278429886e075e2768fcc81b70c4424a402b885213242da827702a205140a7814b1fae1b047f78ac30056036c09f8495019e24a47c440db8d823fbc7eb80b51cc21f8c097856710aa3e740c9818f1c0e3b7406d80e90a0a075c55d402b8a7200aa3f1c4170112121a3c5c1b5283d1dbe01f8049034510a6264876f086209dc02785150f1631ec27d84288f1710c428a814508533f5c7df807f888205b40468e0700ae10a4406878b00fe4bcc011812b1db9) (ReplayFast.packedGroup 6 0x3fc1f982c3004e0ecc07f961526e6134c03f831f0cca08f412c868d0db10c7e24493c5048d01fe01383b301fe01fc11e831f0dee357a18fc07f0cca499434742d18cc610ba03fc2c3004e0ecc07f961526e6091c03f870504fe479212cc2592b010b0e07f96a0845316d45ba414584520b44342839881ff009c0a28897004e05141e68255076617848c091b70586172c8cf8d35016a19341cc80ff059e0c9c18f40ff879a172c69a82550c9a549c1d9839901fe276c21883228c9b172c8cf80b504aa0f340da95db0f0903fe1cc952701fd172e35a8768858705148db80270bc21cec16187690da61c3c06791bc8647176c32680d5238e1514388885b0b961012161c027028a1cec2f082f706460b0a39dc0252a1e0c9634f95228647460412a83b3064625d418f83252992134c20242c3828a009c8c083b307b21cec36984052e861b6c12a828d04c608bca0192051ef63d3c1618fa08e77009c0a291b7079a17844fb8cd522520ecc17b83cd04aa0e6407fc57f01fd1c3e21885db079a09541d986d324a62f948de840513a6168c06a839905a2471c2e587110e1d19362ed91bd19661b5cb5e92cd0a890b46168822b1171172e8e396170a8903fe2ed895513b61c4407f8735087214f22b4c719153d1326173828082eb05d479d44958b224a921c4c38d020a193a17fc9e915825e5c5dc41bb8c1246320c7c6e51f8d05fe759903101c2385a0a2c145004e0ecc0c783eb079e0e1c2ed8431185e1a340bf96c915921c8c37c927282ff1a3401384310bb60ecc1f583cb079e0e2c1c48d2123ee1a745cd84d7099202340428bb70932073409086090daa471436081bb018e248a0a2c0270766063c1f583cf070e0e142ed8145185e05fc0318c6b24be1acc37c86fd22c649cc21c86a909f21b0438a852f108505fe01383b3031e0fac1e78145185e1b6c2ed83d904c6479492f806d00de2b7c3de92ff2e8505160a285db004e0ecc0c783eb07960e1c1c28c2f0d3a05fc1019355224a0bfc32086f90e762b2c413417f804e0ecc0c783eb070e1a742678c2f028a0e140bf80810ad212549c286c1290a1bec0cd88428ad31a740bf8081004e0ecc0c783eb070e133c0a285db07960e2c1c285e10ad24b0ca42802112ba1264a3c899909ad15a634e817f0102009c1d9818f07d60e1c2678c2f028a063c01383b307d60f2c5628929071617842ed91f714c210e435484f90b962564090417f804e0ecc0c783eb070e1a742678c2f028a0f2c2f0817f0afe01a42ed88ab09f229ba267c2052b6905162ed80270766063c1f583cb079e04bc6178145000e5b2403595a3099e497c35a86f90dfa49cc8f285310a72255c2b491db01d640d20a2c0270766063c1f5838517561a740c6944b004e063c61783b307d60f2c5d58b9d027e12641c39479029e051424a895d071617843264569ae8616d442b85670ad119369e486c10c992eae1f583cb079e2eac34e417f811e081401c82850dfa05fc97191b5299123b627c87348e7759c439d868311d9215e2f68839107644bc3d28856933314a429291b51a7a172a491c5b511da248c4cc4bb789b2321449484108c9b50745db86f90df6081c3264bb78bb650742e584f908212e76b428d3d236a5daa5cdc431261d2e4e8d883048ff7176c26c84d70ff6125ca3442df84960b7c1214adf8496090c31f933c90af340442b47bd9ef63ec47b297a91f8d0cfe030833e899f193c391418f804e0da42f0818f0afe30bc34683e707662b7c5c98b6f099e021411d87bc8ce3497c14044cf8afe10c42ed868d23ca5e2492f82f500da34d437f8247099e1b2c36793c50ce212e427c974e972715fc04591e5008a5e2256fc02706d217840c7857f08620d8c61785471a42136456f892389d230045ca879713d11ef692f92330501140e27889228993176c69084d7093259fa0c9c23b0a060a120c7c027185e064c1f385db004e0ecc1b18369031e1a343de843109161214042808b09921ad46358d20967b4a0c6918b3c971b081c1234b6f8bb612c40aa83108f7b0ecc2ee8cb7096205543de8cb723ca0254376804529e9172e2e580bb23da4baa3dec08b0476281c0f980950501064e013836306d21ef46178b6f0d1a0d8c1ae8369086231ec245808b032649845b0930f26912dbe013912306d25d0c5b74b75818e26664cc87830e9526664cc89bc96df031c7e04b61ab4631ea4d8c56b13612cfe4e889c72c0627c259ed69902c12c862428b2109152cae21c866517952c8601f924e951b379470d8a8d21252b260368063049505fe102824482d305a46eb8df502fe37f2375c60526d11b7636e86eb21ea1b9487e46eb8dc21bac87b49e5836a469a34bc697283926c62f089b105722792562d1b524b61502547cd232bb12a360be8ef0933317b441c912f133217448fa8b2b0f2e2cfa4ccc999152526c64da855b13612896772903302e23cba4f0d25f00d627824f7d6c9000e04a24aac9db0bb649fc4aa82f70731276e2d296a90731274e2d48be505ed027e0108121013d22ae63d88ab2ed1266654687971321255e0a7818d15912556b54853b0a7e10ec8e349298d125ae242cc57318f5203e1f78bae8d0f0b1c0848b6e8cdb11a422e8e1e8233055416a404f8d0e19c2013d7230232013c2da80271f9a13b4a57866d1fae17a441d87a5179e)) (q (ReplayFast.packedGroup 6 0xbfc00185530bc23ffa127c7711ffd06f617f81bd00060bfc274824f27b650642a985b306e20d8cb1f892307b62b1a127c8a10e6e1c841fb8b7e837b0bfc2f3877709d206f45398a1d0b9e093a0dec943242606f458e45e78b6629842a984e90b9e179c41d87a505fe2c0c43e87372bd6291c398834d06c6422a43eca610b66154c27485cf0bce20ec3d28b0310da0d5c164887d26aa1a7c38b875c960757ac1fb8a3c95d3154cb3b4ae1895a2aaa56fc73715931c845d749a98e622aaa327c13702662aaa1edc3c919b50bfe1ed82ff13d10c2615d8af085ff2b7c14b83db17ae2b041e1864e852f0f6c4f48297236e0a5c1848ac907b62b041ed89a9052e15ac2e882ff14ca482444a8b948f07221c8d48c5a86130c2414b8ae10f050ffe1ff85ec8613009c1ed8b1706120eb42f6883b10da4fdc600478387b61e0a570d34b2e852b7e8db829687b70a5c8db83da93630e8ca9943db93620f6c4cd4adb8bc25a52507c2bb13bf0e7c66749b187b6009c2e889ab09d2093a497c3632c9d182e369955e87b7182c1ed883b10da009c56243db89d20f6a455c3d124790f6e2f0892f09d20f6c41c912f0ba247d401388a1049e2bea42cc0a7141d0f6e1ed860b992a17442748ada87b7009c41d87a5136221143fa883b0f4a20e489780270c160f0c88c88ab07b62872305c60b10761e9401388588c1713a42e8883b004e277c9ed860a95b75bb42f64acb93ca04a20a2c20b0289216642c8a5495930f3461791b293bf20e441d912f0f4a47d44ef4a278e36513a4f7c71b294512be5638aa3116e2aaa13ac131069a2ff2054c3ad0d4e484c05487a30f52567c3f287d104e90a7614e911704c10a5e2578b5f0b6a0a5a4d4c5b714c90a5e257829713d10c7e2788f0718b50a5e18f84af0bb6009c58b8309056209441d69775158258840628c01298611b49fb8bb90b1621ac1e2834d0fca1f4c14b93ea912f11b455f476584a20acc3b247838b6a0c2456085d105fe17a441d886d29164f6c5ca44af89d212ba312c99b2f0e282a257c4af014e16cc44b44af895e1894013899d15c21a84bcc883b10da485438c8ada895f0c7c3129489004e1e0c1da8b29095e2c723c1c78313de59642b589a893df15ac4c047838bda20ec3d2886d2bd6286c35092150e322852312c625004e285c7838a268c4b031c7e0831f0bb61b6c01385150bc2151c3c183cf13de0ed4b10954f0afe4a4c2588595088214cc7e68be51f62000437d86f90cbe109c7e18fc5101618949e849ef8bda20ec3d2802729125dba3c1c783063e0ed42ed80270bc215fc9498fcd2b6e553cacc92532f7e1be44f7867508fe0a6a3c1c5470bda20ec3d280270b661e0c4d84ac5a8be2a2a513d45f15c5285e2b589bc8c1721b43d2860b28be2872305d2130c162bba148cf7b1f8e0a447b249df948e484c57d49b19516484c505492585620ae45944923968e5e5c54c464f93622b0218fca17144e248c492405780ae0c7a04fc64f013d1bce2df86f293b7046c4ef47bd80be276a387c70f0f791a56950869480571acc0154687874e1a1a47ec76711f92a061b28ae8924f0d9c4934a6f8a92323a43cc3d310f123062a788c08abf0f0c2af43298b8e0ca2530c027000511d623a930c93ef11d4540496d87a225b2483c633120d13268c08255079a5e2c1d984c884cb0d441324375873e0dd2452c3a11149044e1e181128a4f175429349db8cc6328a3a9c34d0ea51cf61db873c93631744288499987820f0c54c4975add629b24aecc5117e5255e23689f08a2316d428849558ad60d541e185b5074607d2288c3a30ad61442491c3c116bd23b62db83a103e922e65009465156122ae1d0911b02e2537a071c3c101c5225e127945f0d4e16249f24859a4262c12071c2af0d4e038a42bc3b7043520de1e082af1811209e0858b8483e707cc2584821873e32b23e1c6a116511ef63de8b51057e2b523dec2b905622c0a30fd75f16a5126e89a83870c3e30b212fc49b04bd1e265a98b0529122f5a3c2d54b15dd1c3e16082b505762b8202ec05d266d1b960738df48d2b49943c446718d3a196eaec91f68ca300f4047414584aa0512192c025064a5e2a10dc86d04351936334853a8b970ebc2364541a122440a281c5d108d90b8e0938ed88437509c17140ffa3a24814141407f8cc2086a013c02701fe508403f4323a54e2082149ce3b1e7e05bc7804229ade6428203fc02700fe03fc9f6407f8526009c1d980ff2c2a01fc11484412bc210c49b9967b2b460c8c35a967486474a8442d80011ee63c8c41b8fbe8453009c03f80ff076608a435a870507e608f46af4293804e03fc9f6802700fe03fc14986b50e0a35141f9429380fe3484114c0ff0bc23e244d88c9c80ff009c07f93ed004e03fc1d983f1079e0f2c13183d907e63e2403f8feb05263aac1b182291f12557cae9969e8453140c1144293852603847038241046a3f7c7b986e50ca21f0c129431f8cb610bc95394e4858723b42a04259827e21620c9c689024501fe07f802727da01fa0b0c6950cca31c203fc2c309a6176c07f80270766585403f806304b2022c0c986cf0d1a1c1413684f906465b240b08b61063e15142a3823b12450c8e1e78b6e863f47e4338419387e630ec03183b318d6542c0c94259858601fc01383b301fe4d94ae9407f804e) (q (ReplayFast.packedGroup 6 0x17844db82130ea62c0c41d8c610d6a28b4bb8835716d931862a985cf18bb28b4a5c8ae28ea70c543a98b6c936f0ec42a589b69813260ca5c899c8e27013c00a8b528a4716dc29142d58e260b52027cc09009e11acb0d800506d2021c8f280432acd3156aac91e495cf02940518ae6809f013c00a8b88827713c409d4c0d8ad60c7a604c04f1812271c51e94651731302602789c7002a013c5c48b611653177c1da881f0a3e58824f4c24500625b42291c4f11a750dc627b837086070d8c1814371826e1cc4291421b8bc23022077d3730dfd013e02780152c1e1784077877117d20ae4278905c81df0dc40778a610b6e5a9441d83b706ce086a1b8c0ef160a52ec3d2883b0b6e5a940018371132e17b21b8c4ed16222f3a077d60f14aa4dfc5eb8bdf09d252241b88a611609013e027801501de27740778a5516c25b944f480270c3e30324f4c9e917d25304b778b05075a11b45ef49e98b6a13c4bcc831f10762c14411956314c2041c1128bde81df03bc1d885e1131e031c4f48213052f152c14b49e993e216d459489e9189313a41b84b2993e21c6489185c9135650e4bbf810728f51d4e1e783572dfe52f2077cb291b922d8407780272246000c2da8b03107a29b43be87190ea624de9ed8a4681df2d841d885e1126e16042c385cf0426152c0638a1d14da0ac447a83ad0e3201dc9fb887110e621d4412879110361424669840714ba3484af080c50df259440774937879e24dc607cc0f1439152e2e493490a96073a607cb8b14d92ca62f087691b911b2ea328bde809f013c5b082ff0b6e27a44fa84e90b9e17ac41d87a52bd5013e00a804f0d9627ac00185b71ace20ec3d2886d2976303c59489aa981f359c41d87a5037240ac6078bdf06c6215a594c3af1a0245443b087630142041c38b869f2f251b2e01386cb16522c744d584f10fb11b2e36594d913f51b2ea6c9465182d013e2db804f0d96000c1d789eb1ace20ec3d2886d1a021d8c050869f2b5626acbcf8b1c8d97000c2e794b90aa615244f8404f804e013c4d594651639013e00a804f053b59544f8404f8366177c01381b928ca2f7c60783cf07620ac405187a51076334c5f98d212bc210c4062829d0d961b3cae7954300ee013c208490d86962432572c34b15c92db639b8001168e1cc45b649b7945a26f4a328b66924326dc2a98920936f26d42a489b696472c8c3988afa980b30143988bb898870abc3e54c1996c226f200acc19002a29842e78c3b874630de2368b66802b2b8c15d8014986b066c34e490d8e622432618cb950d4e2bba616c7710e4130a62b3855d17e5306e01c926c98330ad400ac3d90029303e58e94e314d9303617f94b5095617843b682ff0bc20c446908c098afe37cc833493b8b6e0e8449d4bfb843620ea5f8c54918011b3636684fe90a70f4c4294bcd8cda2f32036c06d09b12f861be810497b30024002816a8cdb2f64336898097b3115c23184651c452f567688ebf02ee375a5e9ce312e2a11447134bcdaf0638ba5e0c049083d2cfeb56909e949f03e491d48c982da23224d1c5170a3a061a4c5c6a908225e323edc37d1aa11e868fa87a12f561ec43a087da9193156446447db8fb61a1a4b4c5db0f15253e39b894f178522061aa888083cf12640f34257a72a095c08b412dac3204b4a9f48e986ce17ba08bc117023e008246dc4f70a9a24721a1c43124a6224a112c4f7149d0836106802083f70f040fd41f38ade121207dc5dd03e502a607d89f90686089405448019106136a192c7672cf5089694383410ece59e41e59413131e27c438c8dc9167d02a61a189f901f602a41fd80bf0ece0c944d1822513150c961a189f901f602a41fd880112d102a64f481af250e0d8c0548325138e27444c783ef13e102a6943876706c6236c054898e91b7171c4e389d10bf636cc2ea89f4835f0d7494340a9835e26ac4de89c704a20f24054434381f60d0c5e089dd13d2470c4cd86d30b7e23a44e383a304aa5a9c57f89d10d3e236cbd74bc193d227744de85bf07820ad43e589f090435e14619434393d22f344ee42f987820d0c16382f9104112b62568002938315bca7a46e78dce3f624c0d0b121d2117c7184803ae66345469442b7930e275408789c081f727e44f482b713f603ec4c08f2705b2028408383b50d4216fc4d583ad28be21cc3e89463137a0f344018341114244a44e89437138d26064d59745131d200605380a5130103ee4f489fb01f62f04192c74d133503ee07d86a10b7e2f0479380a1137a0ae440040fb864a09541e683b309d659644c78f2705b2479c0588cd701f52f06b2c898e856f2f044fc89dd13d227ec1d1947310ee1fd415b89bd122e0f0c4cd81c3179b552c4d54bcb8ed63f925e0c9e9131e59644fd49cd939a4d725dfcb750b065e5a430c73110c12ede2da961c97575d4455a8162973b2e6c51a810d14bd2e6e084810b17212d862da8b6096eb0f1c39883f496c306f417f8b61180a2c0c41d886d1a0630025b0c1bd17ae0bfc0de8c05160620f43be8b61172a300438c875327b62ee25b0c2ff037a30144608c0096bf2d7c3d14af181462bc25afc82b22b5273608489cc954b04dc0998aa49607173c64d494386b2575a491c359288d21f62e785108f0f0d5c9b747218bc21e1a12dc25b1155179e1c6837f060506f60de85e10eda) (ReplayFast.packedGroup 6 0x2b1c3c1887508da206cbbb8cd30da6578455e4783958e58ac5454771941652c45454625878a1892151c3c713a1038e15182ff01c64f6c1518b6105fe1d4e2b389f48e43030ca23471382ca356c2b344018e263482151c5e10ea61dc47c482a32dca0aec20042a38bc21d4c3b882d700e20a347eb857f08821e0c15187b51ee50a8e2f087530ee21c8416b8071054657823dad29318de3efa3c1c5e10afe1d4c3b88d210e411d4e16b8071079a0ec461783f08e27176c24888a88c535ccc4018d15120a254a306d0f31e7e146486b45e3889e43622e6c5df0e55172e01e91b88b0708245ab45678a2a1cdc92880008a5b08c4180450986b259aa262c20915ee238a1fec86d2efe2872161c2c30a790fd61d8892e878b0b5c8db8071878a4f6c038804f0a2a00540b2899b0a2a17842bc89eb1e3604f44e843dba9fe04f48978839280e5a942c185e316e901c602783c506e200542a983f507b60ff41e580710b6216dc2d7934914d90ff61fa83db0b621e0c5de43f596c2154c2da8b031076208c2e78625158e11b411283ad020e558c54543c5809e0f141fa85cf0746255a1fac9dd078b013c1b88015078a0f0443e43c5878a2d841fa8ab10b9e21ec8918a0087eb29fc1d685cf08da2ac21e2c5b507b5038e2f08c2c80e3041c1e485cf0a2a0f6c099858317fa0fd41a0872d276201c48f0404f8006038c027431f878a2872071c371002a23c4071421b8d1a122a071c02701c620ec4368ac481c716cc274884a809f086c1b8804f002a038c01385d1162e2e2c60040e3a6fe16d418f97750bb6009c1e485d1185256bc06489130f6a1b0c3ea80e3078b172c58e431f804e1744607430f8ace2c2210dc21b009d0b160f8930684370dc406385b52ee9038e1589270809f013c1b8801501c6086a137c76927d907e600581a881c7038c56041ad898a225a071d37f004e0d941d8830f11225dec15895a52976028c12883ad035a1c5c3d187a90fa209bc0fc8301058a0b2407187e4861f4dfc0138a0b15160abead294b90e32213210dc04f002a0abc00a899b002a009c545801506e20d8c17f83ad0b6a15ac1d882b104361b0c56394650e3211b49fb8a0b0b0e21c40d885c9104a0c3c2849615080e1be41bb421b85fe17849c295e12ba623d410d430f861e2b1c2e4946514150c3e2b584910bb62b1c5558719069a40ec81990391a621834a3e852d26e60c3a157c02715165bb418f8ad081c70f14555404f8006038c027862906e1013e027837101c616d448485b517a21574bba40e3802a0dc402780e30b9906f647683410379038e2da83c1004e3fd48ef87f310360abc07184e9112217b2157c7cb157d013e0278713055e16d4b9485d10bd2247c41d42af97c6013e389804f06e2005445c875314c20f242e882af07fa076c06288a39a4230a2157c5b50792174445185e9055e20ec50e948f16391d4e9bf80c70ea50ff61d183c90ba244bc1fe48b986e21c4c2e888b926fe22ec490cca717bd22ee41d886d17be4fcc52a48b98b6a0f242f0876d2dca539c0628d211939221604a80208e27013c1b8801500061c4c2da888514c222e444888370fd644bc3d588ba917316d438983c1117221346218a8a91730f0445182af151522462ae8a82910b4dfcb7687538922176c2e483b903621784add81cf0b5a32643b684f90d9e3f5c20881f1146e15fa389c71314020ebc55894af08d91c4e9bf899511722ac4a57846d075a5bbc53f46c9ade61b222e6c0151571013e2f08003004e013a1b8c13b166d06f61db8bfb110904ee09d8713002a1d4c54c413b802a2a642e88c3b137e005409d8a990ba216d42f4883b10da173408e81bd1696558c5308c49169104ee59b801506e204ea3b9c13d11690dc660c8a990ba21dcc1b88713142e30223b9ca9906e21c4c2b585d118b90dc61b88a992dde1d4e2e88ae3075a30da1b8cc19133a0ec43a9802714c224842e783710ee626ec4c184f11ace5e4441c883b0e2e44bc3d294ff22a226b40838d8c8ee70dc44ce8753004e29849ed8783026605945a284f11e310dc64ce8753004e0dc44c8475387621d4c2e888910ad616d4443979710761dcc1648357221626ba4cec99d004e2984ab189210b9e16d408385e9107220ec41e882b104621b43cf89b3136e08944da49b78b6a04cc66d8ae906da1d843a18d3316cd26ce1128a92933b1d4c2e88ae30c4e2dca448c9bb0c4e26723c1c1330ad62efa3b9cad30f062d123a9c991152e303453d4713804e4f6c5b647058e3221c4236882528b5173651093f31695084e1d1846c837b2a442e882128277005409d81bd004e17843b68720837b285c0de85e12b761db43908fd719e63e242bf8ff50d1a1744381870504261ac44cc84911a42176c20880c509f2539c2d785ac849f16d42e6421396965b6c23641bd837a2d844c8899d1366564c4ef413b827617845308213004e093a109c515124104ee2f0804f8e1e1dca00ac04f002a04ec5a9925d2c362db209dc04f166e1c4c109804f183226f409d89210ea6448c1b8c921141a298441d83b1145a224441c882b0b9e2d9c1b88b468ea704ec3a989b7141b17b42788a2b19162daa4dbc83b0f4a28b4a5d8ae28277009c4db8b7302762b8a4dbc3b10a9628b24d7ca2b063e28320dec9af037a2d22109c04f0e262cdc60c89bd0b6a)))) (q (q (ReplayFast.packedGroup 6 0x7e041801f0282093c0798b990ba20da490c87b5068e213a079c14101e62b1a127c141010629b4a5d87ad10ee45b45cc414181e6020c0a086c1049e0f842b9881487c30eb42818aa2849f000c2e78b8a828303cc0a083e1157905062d8855b09da05042e885e5107621b4b154141810613b400f814101e62a8c38e824f020e4d24bdf85c901420fd42c494a315810fd62ad8600849f156c4a5860082831574079808302820eb4281824e828316c427683ff02820f862e88b8a849f093c54e43db90b2290a1d3c3a71cde09ac73243a7a012358483041f983f206aa1d2d61916fd09761ed8b7e849f280cb438aba82730ea4236401f849e2c141278997049e03cc04185b5003e1b045618fd3074a15cc12e85d10271097612e8aac874b093c00f85b501e60e9c09cc1390bd1007e127801f01e6020c5578b8317a217441d2846c84bb517c439881910ea206c353825d09c247cc2e88ab0874f173c2e88ab2849f0e9c12783f4874f093c187c0f31515093e1878a0f049d0e7e0a8914284bb13842d9840912f21624254424f810603cc00f8ac10ba20e7c475846d1721076e2e785511259007e04180f3003e52bc490883b10da230a00fc01f01e60fd4545401f861e17441e1801f0fd644bc0ed80c50fe6206c15d824f073e33f4b9488a310be308460b825d16cd0dbe6b68a6e861f03cc04185e10eda0aec3608ac70e3241ba17cc71f281e487c28942ed97be5a1c5c441df81062bba0a0ca0b01e70be48db80f3163a3004a448b66803b002408d85b9003900be34d802f02822594176402f87aa077c2588115005e166c5f042f981e60be4187925d29de1e22187c0f30006173c2a491b7002a586ca07860110e213a43be81ad17710be61d182f9000652fca7783bd002a5d741f08cd10fd90be68db85490b9e16c4b0d978505f103ce05680f285f30e8cbae91ee8383597c3d2883b0aba141448e41ad8e3a06b2079c0f3038216dc187925d236e0be45ef430f838203cc6088b1d0b9e5ca4a5c42f9963a1eac5b341c194da03ce17c830f0b62020c18487a90f4a1e4441d8a6f06de0e9c8db83fd000649746a98b53160a031415880a30a4603cc0e08be909da01dcb488bce87fb020c18487a5107629bc1b7800324ba203a1b7cb8924ba2e7a187c2f9236e0054b2f87a50fda0e843bf975d10822b8a184d65f1b462bba17cd61b05f20c2492e8a548613177c17c8a7314aa29bc1e78839096220ac09782131a650be62ef913f236e0054184858b143a291c17c8a2c861346dc00a8309073a0f6450883e1096a1fca184c3c114590abe1b0949484271cc452341ad868e5aca09dcc112e522ef41a3886081070b5c041801501c6013c2e7821302760abc9bf85b50a2a5cac2f4883b10da2b140d642af940a2e2c4fe413b85ae16d4041804f02761454b94413b85ae020cbba813a853704f4523421383720b5c041804f0b9e145400a82132e5652e416b8083002a1dc2109c2d70106013c09d85b70aa25dd20e2c20b26dd020e8db81c501c6020c08e83b906ce0ff455591b70106071410983b901c604741b383fd077e29f41df85b5158e0aec3e54213838a46dc07182e9053507162da856b0786038c0418ca506ce071408e85e12e521db4b888fd7025e07d62bb808d034107162da830f03ea084c305839f0ba217a41b79279018a20ec43680e3055e0e7c3699385038a517c184460b81c6020ca46856b994a15ac65285e10eda07d43058c9e8ad717442f4883b10da1c12284c7c3162d0ff616496e112d907d60fa830f8a8e038c041811d11d230a20fac2130e260c3c2da81f4861f17442da85e9107621b462d8be883eb0f0c1cf85d106de5c4493c81f5018a04bc15e830e84271744389821316090fd62e8821384262c7218fc2c91d290c3e1a5850917890abe1e88780853752bc3ea4083855e0c7c07185e101060c3c2b5808d128a0fd2041c5e1010650bc1fe829b0eda182a14dc0e3285e023414d83f487fb020c1fe831e81075ca418f842901c60d9c2f0899707621894071831f0852265c1d883672c9e4e7c614808305350ff62e8862714f10c7e8db8849055f0abc18f85d1297216d42f4883b07fa1c645364781843a234a18fc31f055f46dc50591b7055e1dc62da8a830fca21d43c087708fcb4fcc4fe456b8ad610a42ae8a14861f157418740838112020cb1883271a4202fa180c3010416045a18fc5d1063d1f565588b8b14fd1e0e3b690928e270ba407141178592515c12d81168c4b0f34ae5425b836e096a17dd47526fe5d4455a816a85170bec145456b8aba2bf22b3c0a515e114460008f190a3a3ec2071c0e3004e0b5c03885e10a2256ec2b391550bc215e44f58cd88acf038c53083c50acd14460718a61078a0b5c03888950acd0f165b080e305ae01c412a83c50d6a2bfa1e2c0e3076e0b5c0388255078a17843b494210a22298401395bb0e2633cc45545118bc20b5c03883c501c61da4a1083b704aa29842e795bb19e622ac55c855f0a21038e07182ff078a2d84bbb856a81c7038c1e2899b0ba215ae4d58b8b13e1038e2b586250ba225543128887107621b42da80e30e0b2c1447d8bde8c4b0f14071862526fa041c3ea83a30b6a2b1c38287828fab0f1455c40e38ad64f6c07185b52f2e17443dacbbd17162bea071c0e305ae01c41e28a8b075a) (ReplayFast.packedGroup 6 0x145490c894e816700545f340838106038c0a08a9105b202cc549414181c6020c0a082d9020e013c5b3414181c6020c5a881410e1e2b5435d886b0fc2344c59c836116961aec43987d10d461c6c16b804f0d82041c81d923105b609c20a0c0c71695038e04180e30292050416c81071e4e02840278b1d04a21c6c7f941418282052660b80b305b1050689182d9020e0ea402782b918021bd433f832917e5038e04182d715861b04071812d8e1e3e12071c3a92246031c5ee8bd105721bd433f83291791031e2e383bb039a02ce083804e81070054316404f89ee15343244027802a2dc200fc5d319f9006e064812c802b00548db801f01c6013c00a8083076e006c8c2883b0282359a00dc01f01c60054041825505d2006c5058a5503de07145db401f8166007c06380270036005451e89c715de093ca5d87a510761b4c6458cd3173e57845c740b3837a052400f8027035a271a00fc1c1003e06f40a080b2838306f40638015003e009c5c4842923862a8a0dec027003628f20d6ca610aa602ca0a4c01b004e005451e8b89085246dc55140c7804e006c00a8b99147a2e8c27894d90fb22bbc4e38a610b9e15240598b89085224ec55183bf02922dfa013c1ad018e009a0d6c0270283154402740b3802a070453040278456083400d8015037a009c0598003035a05042e887a50f5a20ec43b85ed115e13b4257963b086d009e0de804f03b6009c176422b86e206f400a80b3000606b40a085d10f5a21dc45796490611076e0de8015003e013c0e0c3b311fe359a0dec01b14da1e5c1b7804f131d06b6530804f0b6e17a441d87a5299a597ca5c89a4804f0e742da85cf004e0efc54240b3929a02ca0a0ca610b6a159a059c52313e1009e00d8a470a462ef200dc0b30036009c16a8aa30282174400a801b049e07dc01382d517322e2c5774141804e006c16a824f15462e8c0a0912315dd04f62489056804f005400d824f004e286409e40278036009c1a7824f035a305c89185b5102e2c720d6c797003501c60d886d300e1009e00d816d004e0fdc3c68297027b006c3cb88d1158d009e00d879717bd006e00d8027133602ce8db8014804f006c2e880e3138e0ea44ab401b804e005400f82dd0036448c560401b804e013c2e78015003e0b7412a85b309d217ac41d883d10da1df40598ab9176e1a7c00d8aff1545006e00d804e8167007c16e82e924322a8c56381ad1555009e2c585b5002a007c12a804f004e07040de80b303b604f445a84e92e862d6c5ca41db96fe0e8c0f78763038b1a7c57f40b38166009a0dec3bb036206f20a2c25507a2226c13381448383009c1e1804f0b9e07040e2813d2e2222d42a48792838b2ee44d88bc48383009c1e18015003e0eec0d880b3038204748aa835b038907065d18917172902ce1e181db009d009e00f83bb036200540598027037b31e409dc6d30289009e027801502760ba4013825c82772f5c5d784e90ee5009e00f8027009e0dbc09d414584aa0f4444d91910456051413682828167013c2e7801f077600540598a9517ae2fa42f586a1127220e441d8b89225e21b408e94ff242a223c5d740b395b6007a038c5db270a0354059404f94c2007a00ac01500e2070200ac2c500e2013c0de8014858b01c4027859b137902ce97f85c90922274c3c584390b5a02cc27c82c4852f497414b40718936013c00a80710f2e592c536449b809e01c41278b29009e00540388797096a2f7a17fc10d021229b2038c49b05fe263c02780710029126e027801506e3126c00f42ff809e005417f858b13e20dbca0789f510ee0a5c3fa89dd106e448c4d542ff809e0054106c2ff07ee000a0dec79716cd01c6b4389f0809f01c40278a9880e3013c038820d009e282c027801f14c216d42a883f72d4a06f455184e110750836027820d00e301c43a543098f2e2b1a106c04f158e007c0138a61009e29bc42287f52a3e2ae490c8ae0809f083402781c1838228b2027c20d0b6a321cbba87b10f4a013c53694bb163a009cb94404f8f4a1524027854914c2007c18489d6841b08341b88b6706de1e5c530801f137908361068c87225e20e42c580710b7227c44688b988b7317440638c20841b0bfc00185b5041a0dc41b78b66841b23c45f89774822f0edc1ad825b022e0b249b79457041916c615d82c11511166e08d801e8b17448c00f458981fa04a217fc2ff004e007a24dc3f714c1006e2da801a828f45bc000411b828e04544ed811b001e04820a3c91b066a0e141dd81c911ee073208dc5df023604544ed8311093500760f08147029600722bbc21314e515aebb295d88acf52c4b2f8b1c8abb01940b143db8ace0f6a2adc13f290e00822a5c37d2ef9148e27b85511239144e15b8503104d14163988bae8a0704240868a4c83b70e740ed41c186e207045b341bd954606f42e7804e89c30d9442b41bd95722a8c4cc81bc896b0f043ef914d291512a61ad873c84b313ec12c42f98b760be208bc35b022d08962dd822488db16eca1f43ffaeba187a1fec5bd2bb90a5e1da829687eb151c33643e19be6278a1e2c3b50a950c3e1b88b3485ab05b41e2407185ae01c2027c2d7009d040e08182d4849f05b45b041df8366214200dc5cf003505062e88626827321fc7a740f384865ce4126401f803e2c7400f80f30ba204e40ef40f3861e)) (q (ReplayFast.packedGroup 6 0x113476640cb819621e2075c13b01d639647288e4b1ca60e54724413b9ef23d747bb8f47072a3dfa05dc935012a02ec0d883bb02760f4405d83bb04aa06c444d843d063624d404a96a7043a0c2c13e88a10ed60e74310806b02c60b3c26986150732016c3218da91b2635ec697844310d10e7610e83d11286005405d88a104fa000c18d80a92d4e1b0c06381c3085210dc1ce890f158241ac5684437926a03145f48ab917ae5a243d7939088532e246298aa2881b1dac16c876884fb005410e80bb126a0eec18d967304fa103412391d72bb226246dd440d81760f441dd82550362226cb5382070c2909f605d83bb07a209540d8889b2d4e0ea402d86148177005449a96a701760ecc1db827d043a0514123824301ee10341b080a9068219ec21486930fda0f8c160964b174510a600a86c3073610dc054871b085211b430e8a6a88db1a844794437946a41ac51d4429802a492402280a9028a0e6c3af88710efa1d5c2a3856d0ab2000ca7a876b0bfa296a206c67b0d8610345298a4b146216fc35084eb0de24652206d24900820d843b5851315861b047864145812a59fa05dc935012a095420681450506010c05d41458d3e1acc0128144881b5a9c49a821d04aa0254691969b249259fc391820525ce18e412343f784aa5adc8bb422b8b8e452c11542c58ade0b120f2c5d30266153c61f8c3d0e862ff2056d31d015a15ec05684910b8e130428f933103ca1734039929503990fd641894a706f6207c18843a98c724b9a1d2cfa1083a4f2401f8dd0872f1d643ad812286ff0e8497d95f484af080c1db916304ae4dba1bacf750dca393a1b8c6b52d010dbe034843e869f00545e1834717410cd692f869c86532bfc5ae91628597045400d8367124e047400182cb28ea246c0558121027e02040d0431b822a249c165831a84d7239c134826b1cc50c2626693bc85f7171ca1c42ed802a29da174c67b072d0b7638d8568858b1754a264297852e0b1216ac8b31a110b162a09091212a1d2488742978e2e20cc84891050e9e425a137cfd304de3f6a138c015180509be3a2800084cb00545fb425d979a0fd412e898108b642f212ec4672a91072e00a86c1167d05fe0bf80e501da3752036d1b500da472208ac22b0776520c115801b000604542b889f30395093e38d8b98822b093c08a822b0036000c450836927da27cc393895902424e243b486fd1085093e00d8003022a14bc295822b14ce4974900836927da0e14127855b01564e249979272849f005408a822b11421c9c04096ad044f3f2470180ed1f09045611586c1044e006c001824f022a48041b493ed070a1da43ba89f30242468c9c485930b2209b421c853a844f089c11586c10036000c13785db14ce48041b483850ab61dd405597bf23464e240c885932d5e09b20a7c14f033601a40e6859320c9089e00d800304561b04137920106d2020448583850eea1aa42088683044d093e48d83bb039a07242738a708457013c0a0c5c7014f006ca0d800281272d54597846d1675020e3b585f8809f005436096ad0eda3fba00dc0150036453c049402f828258aa00dc01b117e013c00d8083005e029c551912307862bbc5cc8225857607b2041c04f0106029c3c28b94814f013c5c440838036020c4b380a680671b4c01940a7809e029c303840d179506b63b5946c814f020c00d80a728e2020a053c1cb0022246c19385c7077630d40e6404f809e22fc00d404f809e006c0d682250e360d4428a87370d8208ac16e802f014e0b1c39883bf121a371c58e82651801029e57d80a7177108ae555890d158d08960d6804f07860d446d996eb177906b602781ac83f71454589404f809e0d441b0884e809f07ec041801b07a2171c5ef804f020e07341bf821d2861083638886d10e6507ee3b595e6810706f4041851503df00544a74083a432005400d80c7010607dc01780b303de0aec1a88acf1b2e07d600a8c1483df0054543835107865bac58c40838e360054059808303b60d44aab40a785761a9c053837528bd076e00a8b268107005400d80b307520b7456783512ad645ac3b0401f843a59b200dc0830036453c59b801b0106007c3a6914f243207ba00fc01b229e020c00f940903b62e644868b7e83b7006c04181da83df2a8cad387b3105e0e945cc401f8036020c0ed801b229e020c55183a3003d076e8a78b88838b15340a08d02829315340a0d21f0449006e041801b01c60c3a00dc01b023700540a0401b8106046c0a4801b06ca047428a81c505f607d454041c5a2fa0e14493401b802a006c5cb411ba4320054041811a837b00545d04149802a046e049811a825b00545ed411b802a2e1c00a83a3003e2a82079c015172d006e00a8b7d00362a82071c0150125020e041811b16cd020e04180ad02921c7c07182d70d82171c3a694090bb2013c096810723fe48c40e68ab506f6079419a83132512010c079411b8106046c0de80ad07820ad46118c0083832ffc35186a1161d06f608d82b50b7607ea08dc083023605220d6c51515bd052600a808302831454b0d894e8237502428a87370e9a2b22071c11b0105031e00a8dba8107031c041899901c60ad454c40e386a2365c56340c78ba6020c4cc83a906a233f4b758b668107031c07194130105031e06383ff05ae2b0cb5840c797be031c071c0b3002a) (q (ReplayFast.packedGroup 6 0x2a407980db071e1e9c3ee871b0d0d036e00e8015015203ccb25855280bb007407d80f2802b03cc071801d00ba46dc07d80db0a820e5400a82b92cdd03eeb4384e1116e154a06dc56702b2148a02ec0f3003a286406d805d0ace0fdc2ad8523058e0d14a1e405d83be0f3c2ee84b1029603cc071801d0bba055402e80fb0e560c44022803929c2049c0f0857f0c1607c424d40fb80ba056c07980e3003a049c0a584310a6257640f081f109c203ec24d41f1821e3b8c6ec8ee508ca09920f0c5410a9203ee00a888c80bb052c02e801d098603ec0a5805d098605542ee872b0622058601f91e481f727dc8f2405d83be038c00e81e114320f3c2ee81b303e213e409e84b7097a01748da80e303be479407d86fd1b0103ee4f4832b0b163e1202ec1f109f21ac497f872b0df24dcc0b0805d07e20df407d86c10e2903ee29991b10b16121407d405d89f214542a291b10b1639c4809905920d2412c798805d208d07862ee875903c207c6358870103e107862cb83cf0bba4c1c1bb804524da44d20a5c0f3003a0ac406d85692c96287206dc1df079e038c00e86b52d02036c2078127002213ec1c4814a81e7038c236801d09da519407941df81c600748db94c303be11b4276830f0aa213a404983c106920dfc07941df803a530c8db81df09c213cc2b385c30b0a229a0efd64b096a187421b414b87665a742e782071011036e0aa80da81270c3c15a84e8803b497400e8571009e00742b880e2803b052c382940901260074a3e862681271c1492e9444803b09641a3870503be53bc0a5940903c252fc1c3837b003a16cc92e85dd0c4e09f40dd84390e6a185c0494259a97e0e140f0814b04b1024e2fe91ff0b5e495ca0481070ca610640d483410b36024c1d181bf056a290451996c314b1166e12e823d0dfa0a0c05f91e4883305140cc8419047e210a20cc6db05021afc20c86f10e26505c83d8ffb0b36426a389c7270e361c4a393d07b08ae423a389c4e515ba3e62378c85506a20d2c2728b7888333d3c43f8f8f06a22b921a3c705029649744c48419118d077e0a581e1297e0e140ef82598346521437841df82961c14a0481e1003a495c2d9925d020e194c0ef89c103520d0412c831100821c9c1a38a3117022e0c5c280a508121c4a393cba7174a2ea44958a3f014a1c4e2b08e7a868f0b1c8ff85af158650b212cc70503be007492b969b23c9077e38281e1019a194ca5f838b003a495ca0485b3029649740a281990076077c1888a7104b21c9c56187131f320d1c5c08b83170a13944e14713974e24ac51f80a51cfd1c1692e804f0e0a052c0f0865303451c160f0939f0de3021c18845b382961dbc0f080cd06220964a6185b31201072e3b681ca834f417c20e803f034d1b961d081bf837e1dfa368c35912291aee7a08e4102de3c2a359cf351c2e05dc84246a78d36113471e469b8d2a178c231844b1c55178e23384650bc51a565e9971508d2114c86746938b264e62342c893084119b621d84350af518ce3248f570c663d2a324c6370c6a3eaa317d0792112128c73b417da77a5c120b9cbd502e605bc0be8f1a82e737f40b98de68c5b1654999462794e2506a312c3532db118865d1810d14d5187e27d81288c2b01149a6460b8c16383c709460b9a72117c22990408a0b14145f146018db606b22fcc3a118e917b658d8b0b11ae2c5224fc7190b76127a180c2c90602511a18fc359063d17ae24885d70f2a1a5426d45e98b8a21949a245e5aeca4c843ca45e18b8a0dda2efcb1505722b622edc77701462992284c5090d461a9c60545d18d46284a2bcca1b0d4e298a1e2c1b50af20c9a1c9c133026e2aa21c0d50f0d0a0e4c1c080250d3e0f122bcc0250d3e0e4c1c080052a1e1a141e2d523050616aa0e7d3e70eb900663a683cf003249741e280a9298615340fa88b7225206f20acc55b116e0c3a07dc3e11fa502c601d80392f7d0066001801b02b25a2ca9d8019039e0ed459485df119e03ec0e44019879e0ed41f583b5079e056400c874d0161073e0ac800300360f3c1da895b103e4d1c57a84b08033073c00c859129b505661e793810006006c0a981592316000c00d815302b223e4054874d0bb65efc09092890af205a41ab85d08bb70564001801b02a623e4054874d019a18bc2e840198392073c8ec801881f70f3cb10800d096102c605b80ab079e02c407d8003003602a407185d18af223242c589468b9f0ecc55345b98b72139a096c8db025902ce05980e306a206f22e6c2c9003604741dc800326de5b840a8833b046206822dcc355016516de1be89328b6b4e2c64b45b38376108200ac0152c9902a600a80a88b43005440e459b802a1ff22c5c0152d59161600a95468ad300544d34567802a26e22adc0151685154e00a8a448aa300545be454d802a2f0a2a4c01517dd150600a89ec8a5700545dd4523802a2d8a28fc015163d13ce00a89d889e3005457544ed802a2712274c015170d139e00a89f889c300544c644cd802a2c6225ac01514a1126e00a8a5a88db005451c4437802a29a2214c01509e50fde00a8a28873b00545b44395802a304a18dc015183d0b0e0dd918e84fb0b0c367951c84df282c5399773131d051e0a3826e81ef3eec7cf85a11d9902ee05d96a701ee0fdc1d9876b1f9a16147304163973623ba09dcecf1da6) (ReplayFast.packedGroup 6 0x1c6c5d1414b8ae2068a09dc39d0562147a091d19d0d0d04662df943681ef0d4442740f386a62e8a075c35b0b9903a6327925081b71a5434d85e30d4e38a2066c24d2892090a063c60912e1017e1358e6a80bb17142488ccc80af098c2ed40298cd252aa011c4d900ae008c002802907a60f3c1ea838706f60e1400e805d0f6e02a42ee81dd0686017c92984d5039a168c2a2822d0376106c063921b019a3b2475f8ecd1d963b141b587bd05ae08243dc8ec30c6e07fa066c215041251f418340c78f6e02a492981cd019a51f40dd841b000a002406d84e5018e1f8c09d85cb02c5031e3db81bb0836494c93e80a90dfa1c8c05f80c70482479206dc07d000a3b3c2658f191bf605c4aec82412d45033616180db0995017e02b80410076479202bc05700ba177426f84991881015e01483d3079e0f5400e805d0bba145406981dd06220d0c27d808f0a8a08b402f84ab06d6057c7cb8f8d1ebe37d402b8f7480bf017406983430f6e0074047924923c900a60148b6f005217740f384de802728940098ec102f23b82026c5130a0628c2014c029003a01743db85dd0a2a46dca6184b10686494c93e92550a6601343b3805f07721de4360836b02be3e3c7cc8f8d1f16110ca0b405f8046001402f83b7019a02fc72a87772e4d03361db82d70a8e04bc1cd80a90002033417982f105de5cec0ac40cd817e5cf40638bcf24365e141ef8e4f0fde03a4ae440c7817e5a8c0638e530886394202fc0a9024e0dac0af879901ee3e3a026c0a90ed600641d883b307d2181c05f804d00be036c8f2803d1e9e21fc50e85ed0bbe02941f2405f824e08547648ed71daa3b3c36f8bb0809b02fc303812723ca00fc01e8f7b01b6046410a875515ad00ae5d181090c4100a628a801d00ba01349ea815d02aa056c2ee911709b213542d1862d0686494c0f085330056035c13082630f6e033402f8311071a0814079827d01d644a419581270eea00a410a80011db21cfc769402980ba13642ee84d50c5a14cc0aa831100460d0c06b911702b6057400e87b70a2a052c33c82470246576401f86230ef6072c0fe87b90f7e48443ff802881d700740ae85dd222e136406b826100ba0554188820506861edc066805f071a0dac20a827f0dfe1a7c13d80eb09961394b9340eb83d647945e782352f0a34340758291144509fe02e87b709b20d0c0ae801d06d610540aa8311040a033402f80d702b609fc62c83070b96096213fc0a902c20a143f180a1179e5e1452e8c7f113a300213ec205049a25dc6b7889f0f3103ce102834107d609346b7815e8057136406b8261062208143db91eb019a017c1c680a9000203cc4af86fd0d0600ac0ef816113164724121871506821c5c13e827f179e22c4143810b17a10a1e03e84e51bf509fe5258a4914421394148427daf0a22944ba40f389b2035c1308311040a008c3db80cd00be03ca12cc12523c903ce8f580a90ed61b244a891290ea2051407980db00fa37ea079c0f3042a49ec0f8cec701da3b3a0f5cbc71042295a0f4c2b905822d2a0efc125050d0586aec938c809b5cbc02e87b70bba06cc1cc92770962536c0668b6f02aa017c0268161064a445c1f582050e465b4c140860916ed0586929805d0f6e49dc2ee84b1019a017c05f804d06860fac69b860702c2302c0ef84ef23ca090436e416180ba1edc93b85dd0962033402f81610099078693e805c82c3017493b85dd0962033402f8d370c0e02fc5b781610ce9046630380bf023219d40efca5729b22c1a08ccc0b29122c2a02fc5c712d65542026c05d24ee17742588b6f0686536ca6191b703660e6400e87b70152145408c9253222e495493e85330ed61b6c02f804d24363e3c0008f971f1a3e2c32c8427100a201c3dd87e70852128c2508e4f1f2a02fc13f82630fae3d2202fc41b2e7a182402f404d809a010c01e91e4809b1dac02695d92d46057c2c1870d2de618ecb06404d8fc61bf414180bf009a049caa1859e823306cc08c839883271a0c0c941cb8396077c87c8443218d077e22684472171072e86a90ab08b24382014c0290396077c39f8ef88053197c01441df83961cfc8678e81214e128c48341cba1be434c22c90a8805310bc0308029089a1cfc81340299cd24094014901e8297472411b82350c0a106c3f1411980ba49dc5b7802306861774a6d84b1298646dc3db801d0366145408c814b24a60dac8ff820905ae4b4c1758533000205648e48237046a181420d87e301e505660ac81cb1f723db47f38f550cbe0cfa0e5c65903963d8c7dd8f4d03d61c1c31a8c4f0f72180c348873f1f6e1bf47da41cb8cb2072c7a28061085e20343e4929d1e8d072e32c81cb1ede018421788050f7607fc311841b0c91072e0f486590e0e18d462787b92422191421786910e7e01847b586fd1ed1056676b8ecd1db23b14761865900c210bc31a93831009052e3b5811980ba03ee929927c81ef139403e81631dda376c221803f1dd503ce31980f31e963d347ab865f084e484476187f9264903ce07b81ff0cbe0de43dc40db89ca13bc60540c7869a0f6a02fc15d0231017600a8019018e00742dc80e30eda162c36081cb06d60c2c0ae8f4300ba1b6c28a844108621a34873911100be350c32a85b5205e08bc806405d8afe0f843b6858b22190056a61801500ba10da00ac01d002a))))) (q (q (q (ReplayFast.packedGroup 6 0xea420a8f9e88733ecc1c48fa2886f24f48ff4433886610dc85b838721dd10de1c7837f218510ce86d90a9060e434a215c4410d0110a6220842a80e311bc038442788be01c220cc46100e1105622e8070881f1394038440b8ac201c2204c56d00e10fd6277807087e3116c03843ed88b201c21f2c40b00e101ee03d807087bf119403843d58aae01c21e0c55500e10eb622a80708757114c03843a988a201c21cec44f00e10e562268070871f112c038438d889201c21c4c44700e10e1e222807086ff110c038437988d201c21b2c46700e10d5e2318070869319f403843478cfe01c21a2c5710c4d0b562a382d484af0d9c12b42b7809a0ada19fc47d23d50c061ad83008197032c66f43318dee0ea20f1d51103c50c762e3923100764232187c63d17810c1e22b807085ff448c05442f3a77e0822139c56300e1048e08483c70262048c2c087a082470d4c09189cd0e820c7212dcca90a32145c799422f9e5632a428d904c830309541d983cd073105fe49f8a5280fb01f4038402f82fe0604017830b0b8e13bc03888930ea5060605491231356504c4fd86a31e4e0afc1d6802f003206046529055138e1c6c8df9058830302a415f830b13360a8c05089bd019209cc3e6912f0fa654fc93880030d861754ab2402f8152448c16c81070b8e27444d5825b24ae224c2a38003005e27c20bfd41313f501d630385091cb6015e3bb805680a7162c7cc404b8bfe1a12005c64b0a864794005804b255219dc03a864b0416014c04a802102ea12e40bf955909a213f4269849282ff012c005805302ea12e403a8095016e1b5493441758152414c165924880a7192c2a1869c80174efc238822f0c96150c179805302ea002c0bf8f7482eb014c9df8471045e192c2a186b305fe03b481981771e51002e005816880a70bcc9df84710c96150c18381750d3a014c005818102f63bf2183c64b0a861a749df847100a603b40c08f7c80a7014c179c64b0a864792029d3bf08e208bc325854302d2014c17942ff845e192c2a18df485e7002c6f3405780ae2c5a178c669061210fa0f5cae703d50af60d581690151063e038853b231e18a208bc2bd031e045a0bcc2f114a905d60bc818102e9097612e848d00e10bc60858bde831f1bbc0c742ef894a51da175c2ff14790af67bf86e71f850ab6169969d26ce0cc439b42918866577c332820882f338bc0bc8dec850f190c90e427f81c606f2026c16d009909f61e18c6884f71c64127426ba6ba04249f14265ab4a2c8a06dc48b01b601c2130c62f1ce6128473a4209891205763f18070829f102403840f796be57ca038c07101ee2f3a08bcf7b0dc63e0a07bc0f713ce045c52e814f20562fca0a7c14f022e0fb452e414f8f5a21dc07b8117282a297207bc0f71b6203dc36094171fdd03de07b876704c903de0ae876901ee053c2ea8571289a2fb20aec11714ba59645fc40f781ee2fb40ae978f1619057608b974514b903de13285c5283603da08bc15d0b9209940538209022e09940ae825b85ee495c2bd85d507960ed440f82d90b9206c4248805d0f16529c30f88f906ae5bfa104c11700322af40ae811704ca053c2ea944d0ae2151c5d982d9020e0f1c4f38bf30e3216ec1a6813104ea061c2c396070f39057608b826528262fe413286011e4e028400c820902ba2fb41e682d905ee06c42df825b28be1d7438c9417118a2c2212dcf2701420b6402083b505ee171c43988190de6123c07b85d50f163294a41812882bb2fb42758abd16b216fc0ae422d84b62c92104c6a117d9045e5e7807180e22d6415a807116b22fcc1e081ec80e303dc10483c304ca01c452e81170b8a506c4ae89e6822f045c0388a5d2e8a2fb2038c11700e2552c5f64071845a2fe403880f6845b08241e18117057a07b45f9420981ee2af41ea94bf13ce530c1044117961a46dc55e8117171e08b452e8b8f0786460a116c26507b208ac11689e6822f099412a82f707b20edc08b8a5d036208ac45589e704132ecc5a78bf2822f46dc55e80f705ee09849cf811717660f0c1a5820884c30fb44f3421586b222620eec5e9260e17949a741bf85ee068e98e85d70b8e06c40d1849107ea02b20d1c4910a4e02b207bc21513ce03dc52e81a3179e0d54b258b8f0b8630ac5868203076e06fc08386d1176607744458c332ef21c5c34f80a1295106fe2e183a112c206fc34f940316b1068e07b8a5d17ea08544f3855904c22e3c084835303462af40998d16834708544f38261171e0d4c07b8a5d02122fd42ac826503465eb2130d3db029d085610a80f714ba2fd40a7826506be502455e826117f25964a6c8bed161a1b145ac865d2b4d09869438264842b2f3c13280f714ba053ca048abd0786170c8c18215171e0d0444c83ab161903de0a780f711422f3a07bcbf504ca171c13089e722960d8407b8b8e84c309946298abd0a162e3c116c61d17e508561e18209add62fca0fec5932f3507d62ea883e83d71ddc51a41e78eee297c0518b0e83c34efcbc041dd877e2eca0a7cb1317ea1cc45d9401f87a2007a08ec11d2f1e072a044c08908d5047653383b3022a006c08e9475229648641b28003015616549cf813f00422a040d0814f00c65b84166885b0559072e176854d01c606f41f781f4834704bc68b416387621e1a0aec2b90d55056e3b38c6c82b3) (ReplayFast.packedGroup 6 0x12442ec85c511be113c39b8d4c81a302a427384912f5a06cc2e282c505ee30e2057c0a909ce00bc4c783b3233e34d48c280a1016a02bc3d88d010f5a21dc8a08141029a266c0d992bd2f5a1bb40688181064246020a6c9d10152467c05a83b304aa0a0c69a84e70b8a53fc001837708024efa0a0c8950e36271a09dc9f1021e263a096c1011d410476526814f1495045ebb5935e820b10546fb40e79bf20e1c6fb40cd8d820a5a049c04124ae492203ace791d0a10547414031804e010c049836901ce00c4066800080631674951873700620d0c161403186d21cdc4f9925b03761674971824b00620234210843909ba19cc0d2873524ae185c38886b9020a453c9aa80bf00e904161b482110596115c9c440e781ce51f400040e7804e167404980430e5a04140738369016504160018b6d0572117a073c3690b3a27cc36096f30d92472404685ef05fa090a066d1751f321d247e940b3800234243a487471f9d024e01383cd06d24604049917d00861b0408b85ef01ce0334059810481cf1b0494380e7057e028c0ac845314d5039e8c080e6822f009c1e6917d0d820fac8c092870126010c488831302b20afc07381059c9e1d3c72b40e78eee495c36340cd9cba02ce92b80be81270504013c04f06d2024c0598027079a479c0e540b381c6013c08e80e68127013c08e82b103b5010e02185750ae6006c17680430aea038c0de80430aea15cc00d80b30006005404980cd05820c6c46d8ac72a3636cc295409381c6024c06682b507ee236c29140cd825a12d2059c0430ae6006c2ba811d019a04ec0718027056213340598a1c819b010c2b9801b0aea0474066951b0395033618d8003057e133450e80e30167236c27840438166038c021811d019a039e90c858b01ce569417640e789e21334b438a1c819b02cc06680e30d82162c1a78f988167010c2b880cd250e039c06387372362463ca2893db041a0df4bce8195243a3a54059886f022e0562073c043019a15c400d801500020414a2883cb2f1e039c1be83370472087410041058086033494385710036000c109845f05722db48c0814d194a2db415882b9020905360a682bf164505360ac8264820b1cc457c40e780361a641e5837d07660cdc19c917b032a479434e94ad041103361b480428037006c0014053a17243541c68e388087010c066804f0ae2014c08280e6805b08dc0164105845600540b691e50d3a0574082845d17b24ca40a6817482bb083c10041058d3a220c11591e5020a1172016c23d005904162eb86d325fe03ec92486fd040a010401682370341039e02180cd009e15c4029820d06ce039c8bd824708ce479463e931481df3f0c20c8fa081cf05749df82470322039c070845b020a4b1407741919bfe37e41ca8dfa8087013c2b8805306c20834066804f0456014c00a8191008608040278053019a064400a80430456083e8f2869d000e57dc994814d8b8a0a32021c68906c215c400f821d0286053412193bf008608440108935013a02ec0f4c095235d010e02191e483231a0c1b08571045600540f48201003e25b410e819125b2090c2f38c551a4908068f296270d3907a63448683072e541c254825704460cd2066c05303d20d9c15682010e1e080ca11820f019907a6029804f045615c400181e908c208061b0821d29ae0b7c3338665119507a610082c103d108065d1817f11b608045ee41e9857207a459688db08c90ab6027857108c10836125824d22f60bca08dc58b0851041674e83ad1d45013e071804e819f0edc18040b39f563eec1c48fda80a7033c05980e3033e1b0402940cf819e15c41158087010247dc04cc5d701324c849a040998bae1cac04c9234819f15c4040819f032a066c00a811b020a033c41a8460820b00540cd8195033e02042b881050235007e00f82af041a3a52082c22b010e1b4c193801f020a1174494825506524644360837b055a262c35a814504f60c4a082c5d7045645ec11887b709aa05142d181050b6e117208dd25f02360cf42338943276208c40638b92867b1b041ff411b81b2126404d925f06f6046c38782810462175c1eb833b10de0cf426a411b8bae0f5c08d84d508ab4c4422a411b86f60e14367811b25b25b841ffd6a306262b0c15a8351166d0c4e9168fc882370f5c1bd833b04620a041ff4015823611b400a94090bb246dc2b88313079e119a08dc11b002a50248db847d0ece11a223ec5fd002911be2b8919a88db005408d9287281246dc234c01d08cf1cdc5b68001056a141208dc01d0006046c00a94090a2a1182232ca530572288208dd1b7128224945b982bf15c5005623282cb023600540014465a36e076c158802688c705641608ac288c3000c39b80010a0a0b0422fc7311789117639b80010a0a0aec591445b9ca60eb472c445988b20f7c1838e0c88b33844213904288af5a6c09541fd83fa357222ad17b0675114e2058fd288833e942208fce88a3042c0a4444fa4a227d20bbcdf51f2205dc789444d8b8a17a41bb84710f29112e25184a71c6511261f0858b0d8215fc7e944298d82380a146c6b506ed07ce21881f2829305249fb4219851a08643e3880b0851111e2e98133225e20ac9c88521018a2392222c14509b510e621c8fb51f9e0e1c7d2444388860fb420a8fc088873e8c1ab8fa088830c1c7e144398872)) (q (ReplayFast.packedGroup 6 0x433203dce27070e38ba037c19d00de05bc31f828d1e9e020c120863d006e1a2c31c81c118961ee490880a900f615ea0e0c2ad216501ee28a823704820a3431e868b00f6389c705806104e501ee28a868b051a090431e823700f609cc7d8416f8c7218f40ce868b018317842bf406f851a1a2c060868b05ee05bc03741ad8a5215f20b7c28d19a903060ce857f0be63f32037c2410d1601bc34e4083851a3dea028c68b07ca1274120828d0c7e18f431c863b0d12188c7a782b10566014417b87c50f761f5c0ff826302720b5c0509523017e2ad42e3915901060b2c0a84083a77a123c4f7405185621a2c24e8241051a18fc31e86390c761a2415981ad00a2020c0608fc1084e37ea060c28d02de3dea041c2370482134c04185f30379020e0a7849d02a2020c231836701520304213807b21da4a7481140c1893a38cc2258dd1055e0702041d0271c6e539487f40518d160ac415982370d12014406081f480a31a24146823705620acc0d6849d0c72020c942816f20aa404479684a700a239b482d8d2323c505be120828d0c7e18e431d86890d16373c9428241017e348c8ac82af0ae2118c09280a91dfe38dc0b78f3c81070acc2eb868901050b2e23182c39c6e109c87741f585ee220c268853500de14dc3b581f48567090414686390c761a24345836906c61274054807d1c6638dc350815885631a2c146824105390abe1b3812527fd0ab6868838d1c650a766fd838d1f610a36344868b053a0a34155c40f18150a8e6fb839d1f3d0a3631e8689053a0a3418d429d8d160fd2146c6390bc10a26872837f219509ce21786631c160e3480d42618b76205a0f6c4091cad03be0f680ef1bee0fb46ff40ef86ca03ba12cc26104b20fc41f68e1884c341cc70b8419210d095e6fa82571f1d096670a836520ed095e1f88f8a81df3e941f880ee84a356e4bb9423d847a0dfc1ce8e24847b38b41f890ac844b15c41cf4223857a417c12e40379e9e58bc01b8e1e842303e4a8c420f88be3072106c3ad1bf5081631782ef04c10806050867483ef15e450e86a50ba107b60778dfa83b7042c08689fe8397441c1b290f2834f103c5ce41a38346431487983f11c7d068e0d190bb07be38920d1c307084e38ea075c0e30b8a044407585f30346069c9c38190834f0d64297853100d24ab404793b1007a0dec9b741a3837a068a075c0e30b8a044405480eb23d6072a082cdff020a37f2075d4c301c604440d383d902ba03ac11c81db0bfa1beca2241db86b2400cae997a707a2131415340eb81c603ac2e2811106b202a412c8168834f038c2e281110152076c9ed81a70be607b41ac973c83db3e847d18273081e2f420d3c1db034e038a0edd3db01c6171408880a901d604740ed946517a1076e0a78bde8397106c82f93872e7a191c0b9832d028d06f67e683f11c0d069e2e281a39f5e3f348f593871fbe0d9470341919f5e3f341bf8fbe82eb3ebc7ef83ed1f99054622c904520a20fc4709411181c615c40a885930b2214fc2e2835b034e06a4088815d88861102088c35b047232ac11f975911a5032e06581111f4a0dfc7da411187da0e547cf40eb86b2171c9ed80eb0b7204420a0c38d1c3504461f0857f0f05035e93f832d18f5034603e818881973ec47d083891f8502e600b8009017101be03782f081470354068899b09ce035c4d580a3138e142c14e898e8147032c05189dd06a204441f140d78196028c06a89dd0152448c4c7897d042a271a065c0d509ce03444cd80a313ba02a416082bb056a27ec4d589bd06e2032a06ac0d501a2266c06b8140829b03444cd84e7037e02a20a0c9d1014627744de82b5077e0d2c05189dd074604441ee413b8152315c27340d581aa139c068899b01462774054813b1356448c4c783a119be26f415a921702231fb443681108277028c4ee84e701a2266c2ec80a9226a0e2c1e989d10512068c4c740d589ce03444cd85d90146277489a83d306962742068c0a313ba04ec4fd82c101a226ac27380a9074659a43f6886d17d6263c53a869f01aa587209dc0a301a226ac4ee83c301521ad409d89bd04aa07dc4c7918315fe271a09dc0a313ba0f0c15a81ed13e103562dd89f081a3028c4ee83c3044a27c2057c0a92f6e139a051c4e7005e263c05183cd01a20ecc12a80af0d3e1ab40128961014204ec14089c705ce58fa068c4e7015200bc05180d113f605344d540d18bae171447e963d0da61d9c96d897b01aa0f142f4870325fe1ac437482f08147139c05480a31ae227ea051c9bd0152139c017898f0b8a1b6c05189ab028203444cd83c90192057405093451b2a47342f5800717d61ec40ea812f084212445f2856f11aa4cbc6a3415d89ce00bc4c78d010f5a21dc9f989f08147139c017898f01460944159885c829b139c01794d9131d05064fa81411336174c273802f131e02a41d9815d079a09540a680af17d6031434f86b70f620aac01294ff113627420aec99b09ce02a44de865d2b5d05362738141133627d405483cd04aa053436b91cf0f6d053612a83cd0152139c1d9802f131e02bc5f5869f0d5e1ec4012889b054654320a0c4e7257a035c27397ad0282054c054858f13f626f4017898f0b864af418892570af6139c05485c5082e27c48e58719014202d43b289aa828303444de84e70152163c4fd82b9079e) (q (ReplayFast.packedGroup 6 0x8ac0134295852a009a168c343004d06be0d780268597270401342c78ef2009a161c325004d0ace4b7802685632fac01342af9312009a156c7b7004d0aae3ca80268553513401342a19126009a14fcc07004d0a76bdb8026851b337c013427f85b2009a139d34f004d09c66a3802684db506c0134269a50e009a133cf27004d097e801802684b748c40134259a28e009a12bc5ff004d094e8e68026849f175401342438be2009a11bc571004d08ce2b780268443175c013421f8aea009a103c5d9004d07be3b38026839b17f401341c38bf6009a0dfc5f7004d063e2fa8026830717cc013415f8b8e009a09dc5c5004d04a61839070824304847d883871f4104861c783071f3d039e7d883571f6903861c783a91f8502de78c8f1d0dde3c42053d257004d016e9a28026806716242d6402f80660eec12a81b1043a00bcb0b87590e220e64150829f0232317c26c402f804e00bc019821f087a03841dd805b0d820b4c09081292f29027e8ff802680b7088413694030466016c13386fe805f009c019821f043a10f401780e1077609540e181b102be0dac05b80e70276168c2d28399053e027c27d80a68277009c0e1802f01ce0384019821d0442087c21e813b0e6e06ec0c18c5f0ade108404780e30411060e013802f288904ee01380e106d6057c1dd85c72c8a009c2e381b1014e175429f856f011e0bdc07185ad049a12449e2825881cf009c070813a816f009c070843d077609541c28391159602aa053c0a7000500ce01380e105fe009c070824f005e0dac05b80330496039c3468183081a2a320c1c02701c2093c017836b006610f40af80b724c205da073c027005e00cc05b824f01c2057c1b580ab049600dc121843d038605dc0b28b4d281a17549df861f031e0aa437d80e6823750cc01340ff955e1a8455b40b7804e0eec2e381cd004e0384127802f06d6057c01981c3020e03fc2b780030d820dd405b80a91f320b744408ac281ff009c070824f005e0dac0af80330776095489180ff04ad045693e80268067009c08c824f005e03840e1843d006615bc23c848302be0dac00186c1048a081c08d80ab022a04a439b82d30cf21aa4053411b804e038417f4115804e1b040e1824f01c200bc001836b02be02ac094873705a6099c0534033804e10f407083bb04aa171cbd3808f05520a9403481cd004e0044127802f01c247740af836b00661b5c89c80e302290466a38802681d33e4478985191f1902ae01383bb2865029e39b8165014e3cdc81e8aa505820e4a053c1650a0a083c07482c11e5100be45080270386448c16c810723020d040178aa315820464555402f804e029c8c080e106820f3479380a105b2041c891802f07f609540558cb3018a046c4168b7e8237046c5dc8bc509d65a2443380f08157009c79380ab23020f3416c83bb04aa08d40df8c2713c9046e09882c703060c643cd40e3806e1a3a030c3cb22561a62028c0511bfa3ecc1c68fa2809f4564002934c804f038c013804f014609fcb2582ec809f038c013804f1142028c02781ef01c608dc0f480190d82162c138811b08923f247cc8313046a10c40728f6f1f763a9c0428060849f448c05d423786a60d342a841e9814e038c360858b00ee089a023c2430496011ca4840a78b8e07a4053802e83d3171c03e8893114205b400c800302ca07a439b800101d20cac78f822586c609ea0f4c2d902da0064793804103d204a403b91e70d3a0f34b6441e9914205b400c81650e6e4a1c00180012c7e083c0748b6d05723c420dfc43d043e008204ec09d03d102b62e281bf112602b210cc643247d06d6205824e828706d40104111843215c411b9257098e089404383612a56020400e830d23fe02fc088812b002e050a11bc219044a021c2b8925706c254ac040801d045647fc088812b002e5a6c0a1c14301b247da02cc8bd00b108be1d38403162d0866071802683eb4acc0d0419381061bf412f819283a300dc8c741c1aaba4b0a0b7c3c72a11009e0138270828304c420496d6822b426483e83892105039e841814120f903868a78114818357640e840958aea028a038c50700e1020e01b933c80ff0ec41b1912904065d6462c93fa80f7096c1174061812a198c030821901b101be1fa82aa806f00dc1468fcc806f18e41468fc50d1200dc3b540598cea2c5a01bc0370c7218f434487690bc20ecc28440378c7218f434487690bc200dc31f876b27f6142202ac29d1f41014e8d08d7e80a3039c21383ab1f3d010e03082d0806f1a2c31e828d048208dc041863f1e9e010c01b86390382312c3dc884724220ac470f901b2146015495b830b04e6145439c873100a5010e02c863f051a3d3c0418237048218f431c868b0c464a1402890b31c3e406c79c826900fe42e4021852f0af5014602c80510c7a020c31c868b008601f406080a880a30164037863f051a09047a780830c7218ec7198e371bc209a41708507195e014413f40598c7e0a34120863d006e3d3c04182370c7218ec344868b0c12188c03d80e1058601647198e2f189614043df87ff0826014418d86e11c6a134c34e405981c201ec213902321d6312c3dc884729ca43b42698eb900b2094c185866110b643c2070c07b2166387c80d8c4b0f72211ca7290b509a6038475a407b80f642bc70f83ab214501ee03d8427071a) (ReplayFast.packedGroup 6 0x4564441806d053a0246041833480db348c6e740558526015200fc2370036087c17b82290306007c048836f00d211d403691cb00724b22048c01f0452060c0ca82370036087c0cd8287277e0aac98382ad05f6018c369809103c5066e00f821f01030a8c065406d80d24c8423a8279239609cc35a8c1a803f08dc0cf821f00da007c040819386de4cb4b79970a810308dc00181950a21007e0eb8229043e007a036c1d70452087c036801fa622032c11b87372c364c4410f8243033e0654041801f010249ca036c1d7043e08dc1148121033e066c0ca801b00da064c38b86c10002032c25f8239067609920c9c237043e067c0ca806d03ae0a941448003032614747dd42a5846e087c0cf819500da075c0008743057901b60eb800306de115499696f300da0a940004229833e087c11b82db26220dbc996822885b7087c14e81d703210a8e14e8083055909961328576848f0bfc00d417d85460e741b28fb4800b04ec12384b728860b6c004800502f90d0e1d79062867b3ec41068fc2867338941b290c8866b1244110880105590ca646e92c2864f076c5634321821627fa189d5d904a50c3e083811a861349941564301808a012412d42e1af4e0aaa060c15f04fe0ed446e80c085b712cca9642a39bfe0e546fc41b785b606dc151839d1c810b6e87d90d7075a38ea151c395036d0a4e151837f052508161028b16857b3e2c1bf8f8c80b3130c02c42a58e321cc45de40fb8dee03ea149c3f11bf1056636081591bc50a3e12b809e85170c3c15e4279864a124409d93bd048d09de89d8c4e8497149402e424780b6017402284210c1218143c784fe845f02a411b8aec83af11fc9c341b7a1c60d9471641b59f9e0e547e041a1834206d4716838f1c7506d61ef83ab21ad06868798e3f073a43720ccc66901c5065e33280e2828700441424105820a050c20c83791f45064e78c8f1706fe3c5209cc07705260d9435d401180221bf4029952d0195048609081390af5014e090805325fa04e637e8053024202740ca81972a5a08248bd824a80a7048400886fd2a5a014c0548139019602740cf819b032645ec1b7824529da080c13d806c8327190438686c111b24a6a09cc0110242014c054809d2a5a1bf4104813922f60674125413983420d9c04e86fd041245ec1238c7d23c901b67d58fc907da3f6a029c16d2a5a004437e812100a615ec065816d087619c2029c2f70242060c00886fd0d3e0094a9680cb06124b7c0904011aa5a004437580e30195004637586070ed64f741d980e30242060c34f82f7098e0094029806d22f610fc123824b002209e41f38d1a80db1a7c012830903ae04e48de806d1719014e34f80250242060c17b827700d20dbc02983090cb50486a96812102b9063630c920e828704147e784271f4904fe73d83ed1d1504e635c92e70d2d048637e860e81371bf40e6409782420ca2043c053011a021c11b80a70839014e029808d012e04e411b809b0d823e8c0da8faa812f08dc046815c80a708dc046815d046e073412782e1013a0c04046805300de0c1c17f823f0df611140954053846e023404e809702ba08fc7a7863702723f147bd80532bf2026c3604139846e0b9c190819882570a14117411f849e06dc0a1813c812f023424e9387010e027417f8237081e047c11f824104723d3c7d0814f02720244142969b2cfe051404b8327054a04ac7c7813f1d72408c77e82db16620a3c828413f8e9e186a09cc08d05fe027424e9387081e047c11f82411f42053c08880bf0eee04e41028e6d15e600c41a58afc823f023424e9387023e08dc0468442823f02342078fc28137026c218818c8137063433482370222038c01b86e906ce0cd4189826d039a06ac0d485990df6047c29c813f04be064c04d863111120f5c1454335a73e027417f8481047e021c040832500420c9c02cc28500b10636127823705ce14ec655818d06ce1f020c6c237049e047c173853d031a012c179c48700a1012e31e804a836f04ec0db9172834b066407185a31655066612780e303a21932059c3bf1291002e125800b0499027611b81cd04da04ec059834f013a0cd419c40b384da027419a823704ba06640c682f325ee08dc421409d84da04ec11b81cd067a0d3c04e8237067a0d0c97b80b2813b0cf41a18237034a09b409d8219039a0d3c1a28485086604a43a7809c869f1bf4375808d01c50d1629c8296868709b409d8219046e0234120815c867b0cf417a91e4867b08dc0e6826d0276097419cc6fd0c721baca7a868e866b01248ea4327817e025c8924129864e0cd41c78128866b41cc1c3907e86533e8c7d9837f1f810c9e840908506fe41d204ec09d215e42941ca90bc813b0274866838921d102761bf83ed21b1009e04e8026815b02b401343258bc2009a0f9c1f3004d052e0a58026812b025401343218b3a009a18ec437004d07f60fe802682b7056c013431b888e009a049c093004d02e605c8026813302640134319889a009a08bc117004d0c4e23780268623273c01342c5858a009a186c31d004d07760ee802686034d5c01342ff861a009a17ed235004d017602e802681f703ec01342fb8bd2009a179c345004d0bc6a2e802685df142c013404b8096009a176c8c7004d0b9e349802685c318b401342df8bd6009a16cccbd004d0b4e17d80268457)))) (q (q (ReplayFast.packedGroup 6 0x6dc17b824a809f06840d1804f019a033c87d83df1c81033e1bc83571c7503360d081a3009e072c71f404f809e093c0c7813b23d5013e138804e8073006c0514009801200e418640c790520ff205cc08d0871019660580651745026e0018005017202a404d842507aa031c2bd8439047e045c03195d9013e494c37b812a818f026c9c380b98136109400282210e56018c04ed7a7007e0c4a04dc42501360a8c212809d011a0bca04ed1eb0137109404680da81330434087897e812b2ae455181c50127041c169409197be519452a408d808e15ea044c40901a1021e298816481030d8c1ae8081146a290c45b8a5e8103592ca328b9080f74f84142407387662542030d55d2559011e00d80050ed600c614e8005039a087c0378fcc80370da400d83f2804b0ec40f0401b86d2006c10f8087000a00c40238061004a06540364025800a021c00d821f06d200c40238061004a01cc184921c80e70014043801b043e0da4023806103ea066a030d3bf258245ec23a8248808f00c400d8243004a087c0438005006e0654b45804706de1244129866f1931011e00d821f010200c6043800300360da410f800502da01bc0188037032a064c28881d1019500de02a819901dd00c619f81d7045e066a016c9a91599009600d802504fe067447040258062006c10f82f7005a04ec1e68087000a0a748be803707d200940ee832504aa4efc14140258d3e009402e8103030202e4366403782764604a7d80b903ba1b3402e403186be00c400d94d7290608740ca87da80630f3400d821f000a038c0cb866b22e2520a016c01b043e0014037802d0d8a00c47bd402d800a006c10f806f017e39543bb81e718161c641a38fc90d923f0a00dc0a7006e021c01683690006006cb4d80bf028a0ecc8c486990e6e00c40e3807b265a40d201bc08706d20fcc001803700224e2402383c11cad011e043801b00ad00de046802d806e00b41af93db243206ac10881a8805b00b406d8369006e021c0d581a9009203e4039846b02d500de12e802d800a00b4023808906be06ac030866b01c6027c24380370092095a044c02d008e19ec0538087003600140188001041e15dc1d786f51809011e043800503a2031c4b1848703560124147402d810e00b44b18737035606a4199978f27b6011a016c08906d206a403981ab01f200b434c93db076624448f2402d810e05ac8db802c811319a400280e2810f021c0028089046e0692044c369011a08dc0f14087810e0da411b80a7046e088c11b8b0080f329b460b9659180101d60c3837305c901962e0826a80a304ec17840178442019418e80030a9e027c0af80a702ee05b43928f131f1e03a401d81252b6604cc09b80511c9e005c56384a310a62ed2032c0a702ee4e1c0bb816d025201a4956872480bf00fc0478067277e0912028c17713ee3e2a016c21f003600b403c8207079e0aa41f583b3017e02248f2402d80a2087c8c4802d035603e40b5807304b1014610f805100e6017c8c4816b01f217ba02fc21f00f2583c0664051843e233412c846b00f100b60b2821f00ca071c00b80d908f60962014c4f90af50076142805f0409005600280a9012a0aa2005ca7314da4e9451e4005802a00140ad800b1572024c005800502b600b400e822b2e622f5c68087a30f5a44bc43b95a729fe2d4c5d79745228245b45828717019e2e2200ec00502b608ac52a800b802a00140ad822b043e0144046868d0052024412e800b06ce0072028c005043e01441a0808d0d1a01d4014405180a20246002821f011a1a34014836100eb002c12e4051800a056c016868d011a00a410f825d00160d9c1e185d304560e8c13d8113114a0a6a00ec55f1416460c5514015800a023400a800505b216bc00e961b0e6e056c115821f0356041c8f281f9051a00042bb85050dca2db200ac005003a586c00a815b0682023439b822b23ca000405085770a0a5534680402d803a000a014c005043e023410d400580ea0014016802923ca09040284029800a073400e809701220dbc05386110c0a19bc01480111315025e0e688830106097a048c01d000a09740538aec80eb007403a809122f6024c8e8804f049200fc239836e812700140534091800a00b4048813b260e0ab437c82708123024c03ac01d000a006c016809104a6025c12e836f0c221814337809900ae01d409f8357060e39f204cc98b02421c0a04bd32d1106373a049c005003a024c937828a8127036c01f841f0c8e031c14b4091800a025a016c0050059014604880e1036900b601680510872029c9e4409181ce3eca028c05100724ca4048813b013612540df409180a200e400e801b1a46051404c4051803a00b402880db01220732028c0510c2a036a016c01d0036029c691843f22b2181474d825d028a00e404c401d849e08dc154801d162222b48f582370222106c0dd8146803b08dc00e808704b9007611b826d05fe2c4400e81cd012e020c29c9319010e052c0a880932e11007611b81cd046e2c44043809d064a0bfc00e808323ca097c4f080bf005a07e20f1c1ab033f10c406d84870092012a07dc1ff23a610aa00fc01101f5001600f82370036087c0b6800500aa01b48f5819b82fa0cf2036c2a305560ab40be8fc3041a46ea002c2f7044201b41178005053a3354612836519ba4ecc19a406d81de) (q (ReplayFast.packedGroup 6 0xc27b855906aa007400286db0746340c38c861d18a6127cb758931029221ac43888770e5e0ef401a912f0f3e1df43fa87571ac60154258812f01120624018807701da089caf894f71e9d01561ec809504dd007e440839b061d0076110803f0742007400a801f0466000c22883550b86592c61580539732085458e401f844200fc00e801506aa007c00185591f220d64360827b1fa5007e11082a9007e007400a83552986007c2b28ac707863434600401f85ce035c7c8401d844200fc0dc800500be00740df82a901d602a409384091da2069c7e0401d8372001404d80a906aa007400f805300d21942029c09b00be007c0eb800503722a3c0e0803f01520d5400e85310a5e014c7c78ec90a964dbc0d34053848247dc02c84d300a61c0a00fc03f00be530c1d08005013602a41aa854700fa418c56381b91bf637d42078359173a09f200ec01d033647ac02a401d81ca001454781d72f4e032c01e801f04820072072c2fd093247dcb3f869c813700fc02f8097a986018c110800500da0aac97f86d32ba5018e09d82f7000a149409e866d0701017e00183c1011a088404d82a91f66025c576815c807f03540728a47044200fc00a80d528ca2ef201fc0d5000a2744110811101ca035403e803f0552017c207811280bf017c6fd403f80fa0f640728111007e37ec002805f0d6a0dc406897a700d20aaa02fc005151e47dc03180d100223f3201fc0d5081e044c110807d011a0bdc002813b0d6a0dc4248803f06ee1e2c95a923b188a0484a7c836b00bd0446002811100061d4c1ea808d04421cdc00082a91f82103c602411181ca03540028111130a272caca899e8223088407280d502220aa405f83db03d9044607280d502160444207803f0227290ca328bb4822301f41ec80d5000a37ec1aa8f8f06d608d4120823b05ae3dec7b28fc31e9e0ad415d8657042e0d24a9a403f844204ec0e1807d04a61244159805b007e1bf4090410b80fa0bdc00280bf0ad604ec612813d0a4a01b2072c0d5000a039405489cb22460e8c681899f10ee0aec3fa9669015a264a072c0d501ca000c5de88c1038a024c5bf40e58442057c0df854701aa0014119807d01ca157c8db978481cb0e8c1aa83d92dd631a408382d306d6213c5bd40d58442001406a81ef038604ec05482690656057c1b18127039a151c2d78341022204240898b9b021657ac3d187a7225e1e7c08b8119153e186c7c280e502dd046606a822504d1045e110800503de070c09d80a9039a151c0af826906825a2c161812f017e062403b91e48227345c76c812f02625a2c16e4109821207c41354111844203540f781c304d20d8c002813b0152057c093832b04f60bac76c40e78336039c02a410f80fa053c20783a481ab0c2c256810f01aa04440af82a1044201f40af81bf0a8e0d2c1df830b0746596c63487ef020e1e7c08d82d3028202241bd9521095d0446110810f06960efc002811105525c9c686894914d90446088810f01aa0d2c119807d0746596c3f7879f01120c5c09a81131bf63e3c11a8f6482270884119807d0226060c17b8005081e5c9c248878b022e1bec37e82a325a2016c192866d019d045e11982f70db6045c39f85a107da048408c8cc9277a3e32090c23305ee30949de819a823308d47b792911ec1045e7c98dff046a3da2089c221000a070c09d8fcd081e5c9a088c10f01aa0d2c1df830b0226000429782330a8e06ec1d182e90221044e110800505525c9c68696dd14d904460cd921d01950356185800501a9043e185800501aa043c185850517be1c64088807d0aca0d3445b8b8928ca2954169810703161e74411886d0a1e58ac0a78b0522462f5a088c2a102be05e4ad48a54821f2f7c2b2834d0616043c001800128fa1c647cc8fd31f9208cc62f807d1f76380c1ca82411fb5043e18581fa80eb0d4c312855902660db403a4103ac9629b438f810d05ae1b0400d82e281f708cc0a740f787620c0a077c23300d903a604c832081cf0c0402540e1800a028a06dc2332c6d03660af908c81a3058404740cf808a2212010c08b010a0082066c2330231031e1aa83e30fe21fbc409879f0efa01c62b2807d07ea0d1c0c580710ead01462e981330ab2042c2de81e506da031cbdc874301ed010e1918042809f011c05140318c5603ea014c047015e00a40188f23039a06440ba806904824b0c7ce81711db900c601880cd005200fc4fb808f2f4e019c0688241019e0364028804f01b5014682f805125c9013e01489f703fa000c04d860d009e01ba067c029007e27dc32380cf083d036e86b90e306ae437206cc0d9200e3bec8108eb721ce438c06d904e81b303641ca8ebb1e0240a48808f4f20ba036e13b92ec81b3444475e902d20163c2c8368c4f0cc64eaa068c029007e023c03380cd09020912067c2e10051013e014803f009d033601491d1007e00c4027c9f705c100a602780290cf606dc70380470cf60bdc20c83652176369c0668047019d0336125857a80530334720802923d606f47124029819a39040278c471c760bdc068823d0c7a00a2068c04f0276011c06840cd9f9a033406c83f11f5d03661ce804f05ee18f48f580d91b2200a602382ad00ba065c014841081b3011c8f5813b01a306b40e140cd87e2011c19c80cd019f02a482f8138819b013c023857b1b7a) (ReplayFast.packedGroup 6 0xa4001801b14aa29b446081d9126e28f2014c04f003e0014014823300625a3c0f982c514ca08642d3403182da08cc16282d12e4e01e419884eb0aca465a014c04f003e00140e9807d005200440bb817501c60ab433580311b02381a018c07d07ea05b406b816100fe040c2028179024e287c48c95d31bad00a6008802907ea47ac536809700620b04525403187ea031c04b8a4a8053034c008401f800a007c051824701dd007e00280ef0062057c00482a1000604f400f9588801301f401c800901ce00a201cc0e71c0d00c6133827f0082041c0af80b503d206c40b6803107964f6c8f3810b06821c6c03a818b00061e74150861f10da0bdc02e957901d500c613f810702be02d40f48129069a04c41e380172d7e16040648a2702723294085401b86aa0b041284011868e0fd47e14005800a06e4008801b00620234053801a8063029c17b8491027625a40238031006e01b421d93bd00a6309466a80cf189900c609d856b260e0a1c129401b837202fc02b806f1ca9004600280110036016c1298147055a11c4053401b802206e465a869f0632029a008c01102ae1ca2008c0eb29b22c5a002c039000a0044018801b2e4900c600d80a9037257acb2c87a3225e00c402c800300d22254081810a80d3006c05481b903a604a4091816f0992031459e80da80b353fc028c0bb025100c6897801b015200c400180512b4e046a018d12f046610c40a880c502720f240ea812f00b1004601c809d00222f5c27580e71f99004601c809d075e03acaf587ad10ee01ca002c039013a00440028409081602a40189659023d001601c8011013a0014054803100d257ac3d68877075e01ce9fb811e80d3027400280a92cb200c2002c09d00220014008809d28ca59645e8400580fa0bdc03780eb000a57ac05287a90f4e1e443cf80f102821cec064812122aa043a002c0f30009004600d80a9076606e400891d100be2a3c03d405f80fa01bc6fd4011806e006c0548409076601bc0dc81d3151e01cc065806901a2023c00884cf1206017c91980dc80e708fc039405f83a6017c014409d87b2039c1e181b900f2314402380ae80730a7401c80e680a70aac05380371b9e12ec04e8278807300e4131829f28ca592c897817100a653fc0b784e3000505c6158879d2c96519403e814100a5048e0858123025105ae0b5817081a705dc151409d984a01f40514065813a27dc032409d8556034c04e416b858205aa029c053177905e63508b9c80cb00541294005800a0192039c00500e501ee002807a80f3001403c4177800a06620acc00502b105d6002819681c7001407140ff800a03fa019c221006501fe002807e80df00140374171800a1192079c00501e505ae002817e805700140154161800a07da0aec0050d91056e00285b082af00142844151800a1fea0a5c00524c905261108a06828f0014931413f800a316209ec00517d104e60028b72826f001460b4135800a1b62095c0050c0d04a60028bc4824300145d6411f800a2f7208dc00516c904660028a6a822f00145684113800a2aa2088c005156d043e0028b50821700145d14109800a294a077c00514f103b60028a0881d7001460540e7800a1daa017c1b1005d03965d5825a8013091c004920e81c3001414c40d780223f1206ac005065201fcb0940b58a8e027a04dc40703e6053a04bc14f1f4100be8aa802e812b0884002813b0ed6070a003c221058a12440538095000e5e9c1598c9909a603ba04ac221000a124409d84d705be529c292866d260e16ac05a8094806f001401b40958276047a044c3af08a1021e002829480c70014157405f808e021a02cc233063900fe1198c7a806b08cc93f403180362f5a00ec70b2785005e1e38274802b01a4aec4005802a005c06a8baf01c2001400a8017003a000c0188bdf157223041778b8880632f7c2dd871911822e24169810702920db461e401d84420384002815f0386005400b82a1003a00441638bdf17ae0804087401d800a057c01a4005800a005400b8031130e03544e4801d13aa085438c95a5134100c600a801714aa005400b817922a21eb443b8015002e4fcc5ef401d824e0adc3608ac31db1005e110800503de070c09d80a9002e000c176807d04d207342a3815f0b5e0d8c1a081af01aa00741358a46803b28bc1a18b7a802f088400281ef038604ec054826906c6057c09381cd0a8e16bc1a081af01aa145439b8001042604245bf4015844200fc00280170152005409d82a9006a023200bc221000a00c400b86c1003a06fc150807d00b2049c19480e71c0637ec03187190e36103c5c8405980620074150807d007e005c360805f1682096c13d82a1000a0164701405f8062007415080170d8200fc13d8fc91db2103c01a8b9c803b00fc00e80170d8200c41ec80050b26057c09d827b06aa23cc7e48f991fde103c0c180d680b300d4b09405585ba380a01ac2210542025c0df4017807e0d6401883551f3a00d409d818301d63e4434682d5002e210c29c8b20806b088401a803f06b20d540188005037e0a8403e8df503821b4408596a2806b088401f835906aa332c1d182c90062530c0af83b905a64dac0df82a1020e00d42a3807d133231a201ac2c906b2001410e822d02ae49aa018c003003a00fc0188c53158e29b41888b1d2a9602b460040318442))) (q (ReplayFast.packedGroup 6 0x22006c4c70011001600493db001a00241ae8005158e003c0058ec8801f0014004800b04fe076a006c00927b600141a98ac70012002c13f80208017002c03e8007001a0bdc01b8dfb184a4acc024944320be09e40be400d801601f420480071bf9002e003800f0012003400593db0021002e004800b03d2001400680070d820152006c00902da006409380092d1603e48c4806b02da004c0068007001f08cc0cf400d80125a2c07c918900d60064003816d001e293c00a800d041214c40824015801205b4009d3db02cd003e0048019001705b40934007800e003c066800b000e003c045816d01865cdc01f400b800a001c007823300162b1c0428009002a05b413f801700360ec407b892306c60c142f38385059a471c101823f0462004c14b82bf0572216c1538a7a801f00140058009002a007401282dd1db20014004800b002a0074012800f064d00961d8892300210076004800b001e00540b69305004a049c1d8801d00210096005800902da0d8c0078126803b0b242968d86802f0014004827f00162b1c2b2801502da0b740748f04802b0054003801719561c24b8681f2802f002400a87370e121b0400b842d1b0d005e00480150d820ec439b870900160cbc982832d207d0056005800902da005400883cb002e157498282cf06ba0cdc11881630d81005e004800b002a004430986c0802b0054003823327fa002c003816d025a00d200ac0090796449c360401196260014016400f800a22845708002800f05b40058009002209fc13380b101820bdc8948ca5255a00541b18385001e019c0128017048a02e410180070179005e11f815d2eb10046002800b158e006c00b816d00c200741a0801101c608fcb798305004351944ff401d800a002c563801b002e002400e89ff0e320d8c008815d1f310076002800b158e102403b834280370014005946501d9005e002816d00c2002c563800905ae0d4c04c871d0d823bbc120835d1e120d1c07683ef0225002e00480190206002c0b680650016005c09d8009079e5514b4581b302da029c08a82c508f211fc65d95c70202017415683250706082c431971304f633aa00bc0092d1646240a98017014e008423f8026802f05b4032400b8012462400c814502da002cbd3803d0036005c1d9814326c9006ea0c8008801700241e7808b225200248c48019028a0f3c085801707660fac0409659047600241d9968b00320a14140869f029205540054017801200640958c3103d6396a004c00500362b1c004802f022d0026002801d012a006c5638565155e044407f87190b7613acb088871104a00c41a08029059200248ae850d0a1e000c2c6975714fe4d5409f80e701f64422004c005003600c40148111012a2abc563871901fe5844439879109d600740048a010772041c0bd81c90da2028400b80f48063001400d8095158e1c6407f801d001228042dd8565039e19ec04980050e3203fcb088871104a2abc2dd915d0a1e026c001401d800a025400d8ac70aca00c454d8aaf02220d4c08682f9118213ac203814f003a000a018c02f0c3a042a017c3552aaa581200bc00502b6005a014c00506aa2cca00fc3252a0a0ab200dc01b003e04ac0ab80e71fc9007e05680090036287400f809106aa0984536401f8012042408c835505765bdcb15401b812a002400f801b06aa00a452f8119230e4534b0240298166340c43b87f507c65814028816a8037006c004801f02da04245268a4b0aca1a8438c961110e21e7c408877d005200bc02686d1147e0d340318070805f293438c810914961a84b088871104a143c08e82331e0a04fc78140298212292c52687190d425844438882509d616ec0838127024a143c8cc8407023a05ac0f9867b2851006e00d83d307f255140a980290d8204fc1db86d1003e05b40ef402987f2007c0b68029076e0d6416494eb0e4100a600f816d024e002413d88f31db200ac275861a8037006c00fc15f010d007611981f305960904842401b801215dc5894017857e29fa006c17702ea008a004c0090d960d54b0287ed05621b2c00483552c0a1fb43d2897305821fa46004009827a0d54006810b001204da006c1370fee17e4628812f077e038418f812880131f3c6284005803e00140af8009005200c400b8115001a4d8c073400d848e1af40af8491098204cc2ac85150362074c083800d1942017401984f501fa0074a37831506363c7c00084350f361d0c4d18f16801b499c00684350555005e0188515048e074c00b801b0156039200dc01b026609fc16986c115863c7a00bc0310266156428a815f03a6041c00b802f007201dc01d81850f3644bc9c880c5013e3c6423c80df05fa391c24c80bc8073074c0188515002e00bc099801b1e32379c27581e917ad00be1238619175603e406c40178062174c2ac8107002e006c0998515048e074c1dd803902ca18649339305086a01ac17e84d90b52125c01781350296108c14840399e3213ac5eb8bb903d20f2c1f58de7048202da018c15f0542000a014c005048e028a004c005048e053400f83f5000a091c0e9807d001214540998dfb031a3c62004c01f08120044071866b02ee05d4156807d07ea001401880390052002201cc07d1ab2010c09883c702820324b1a403182ee3ec2014c24704fe099c6f880d51ecd001600f8005009e) (q (ReplayFast.packedGroup 3 0x2400680070466000c002800b04fe1cdc00085770e6202245de4007801a023403e800b000e0044009800f02b1004e0088009001609fc015800f8012506400740118012003cb45800d0a6201f4003834707ea008c71880831c75003e007800d000e0044119807d05ee00dc612804500960bd402f8279033500460028010801f001c8f2400d8012002c13f800502da00340038173014e2cf48f2400d814e00241e795452312001c0058173000a09fc0b691e52d364924022816705e609741658176800b00241e5800b04fe001c00291892d16530c0a99545001a003c0b4808d23ca556406780bf049a11dc00f400f86ba) (ReplayFast.packedGroup 0 0x9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35481 : (runProg 6 (evenMask 217) (s35481,get4 s35481 0) p35481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h62 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s35481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7525,(R u1 Z3 1)⟩,⟨Z908,Z5062,Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4062,Z7698,(R u84 Z175 84)⟩,⟨(R Z1142 u88 88),Z5213,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,(R Z6140 u104 104),Z1860,Z1860⟩,⟨(R Z2651 u20 20),Z7003,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z447 65),Z4386,(R (R Z7816 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1355,Z5459,Z1355,Z1355⟩,⟨Z2150,Z6362,Z2150,Z2150⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7271 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z585,Z4906,Z585,Z585⟩,⟨(R u93 Z1487 93),Z5598,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6574,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R Z7604 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z969 84),Z5104,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1762 u106 106),Z5956,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2521 113),Z6841,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,(R (R Z4119 u63 63) u127 127),(R Z7732 u64 64),Z247⟩,⟨Z1192,Z5242,Z1192,Z1192⟩,⟨Z1936,(R (R Z6236 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2748 62),(R (R Z7075 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z502,Z4476,Z502,Z502⟩,⟨Z1389,Z5495,Z1389,Z1389⟩,⟨Z2211,(R Z6420 u104 104),Z2211,Z2211⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7305 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4955,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R Z6620 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3437,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7643 u88 88),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),Z5128,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1818,Z6016,Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z6873 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,Z4176,Z7750,Z298⟩,⟨(R u8 Z1221 8),(R (R Z5284 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1972 u104 104),(R (R Z6298 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2786 u126 126),(R Z7176 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z539,(R Z4563 u106 106),Z539,Z539⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨Z2239,(R Z6470 u88 88),Z2239,Z2239⟩,⟨(R u60 Z3055 60),(R Z7387 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4980,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6680,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3496,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7668 u88 88),(R u1 Z104 1)⟩,⟨Z1091,Z5160,Z1091,Z1091⟩,⟨Z1834,Z6084,Z1834,Z1834⟩,⟨(R u49 Z2590 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4251 u63 63) u127 127),Z7785,(R u8 Z359 8)⟩,⟨Z1327,Z5427,Z1327,Z1327⟩,⟨Z2041,(R (R Z6330 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2844,(R Z7227 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z559,(R Z4652 u106 106),Z559,Z559⟩,⟨(R u84 Z1447 84),(R Z5566 u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 Z2256 60),(R Z6532 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z5015,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5738,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2435,(R Z6756 u104 104),Z2435,Z2435⟩,⟨Z3572,(R (R Z7480 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7547,(R u65 Z21 65)⟩,⟨(R u84 Z923 84),Z5069,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,(R (R Z5810 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6809,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z4083,(R Z7707 u104 104),Z182⟩,⟨Z1146,Z5218,Z1146,Z1146⟩,⟨(R Z1867 u104 104),Z6152,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2667 84),(R Z7012 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z471,(R (R Z4420 u63 63) u127 127),(R Z7826 u64 64),Z471⟩,⟨Z1359,(R Z5466 u106 106),Z1359,Z1359⟩,⟨Z2157,Z6380,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z7280,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4911,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6584,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R (R Z7611 u64 64) u104 104),(R u1 Z38 1)⟩,⟨Z979,Z5110,Z979,Z979⟩,⟨(R Z1787 u39 39),Z5976,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2525 49),Z6849,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z4138,Z7738,Z267⟩,⟨(R Z1197 u88 88),Z5254,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1945,Z6256,Z1945,Z1945⟩,⟨Z2757,(R (R Z7080 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4512 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1394,(R (R Z5505 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2220,Z6432,Z2220,Z2220⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7332 u88 88),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4962,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5656 u106 106),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R (R Z7449 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7653 u88 88),(R u65 Z70 65)⟩,⟨(R u84 Z1039 84),Z5138,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R Z6028 u64 64),Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4194,(R Z7758 u64 64),(R u8 Z308 8)⟩,⟨(R u93 Z1281 93),Z5298,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u104 104),(R (R Z6306 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7191 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z544,(R (R Z4586 u63 63) u127 127),Z544,Z544⟩,⟨Z1419,Z5533,Z1419,Z1419⟩,⟨Z2243,(R Z6480 u88 88),Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4991,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5710 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6704,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3506,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7675 u88 88),(R u65 Z118 65)⟩,⟨Z1108,(R Z5173 u106 106),Z1108,Z1108⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6965,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4322,(R Z7797 u104 104),(R u8 Z366 8)⟩,⟨Z1336,Z5437,Z1336,Z1336⟩,⟨(R u8 Z2045 8),(R (R Z6338 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2852,(R Z7235 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z563,(R (R (R Z4671 u63 63) u106 106) u127 127),Z563,Z563⟩,⟨(R u84 Z1456 84),Z5572,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2260,(R Z6540 u104 104),Z2260,Z2260⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7417 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5028 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R Z5749 u63 63) u127 127),Z1645,Z1645⟩,⟨(R (R Z2458 u16 16) u64 64),Z6766,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3613,(R (R Z7484 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R (R Z7570 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z934,Z5091,Z934,Z934⟩,⟨Z1736,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2512 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4088,Z7716,(R u1 Z195 1)⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6184,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z480,(R Z4442 u106 106),(R Z7841 u64 64),Z480⟩,⟨Z1370,Z5475,Z1370,Z1370⟩,⟨Z2161,Z6396,Z2161,Z2161⟩,⟨(R u113 Z2934 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z595,Z4923,Z595,Z595⟩,⟨(R u93 Z1495 93),(R Z5618 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z6598 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,(R (R Z7437 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R (R Z7635 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1018 84),Z5116,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z1796 103),Z5990,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2529 49),(R Z6857 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z4154,(R Z7742 u104 104),Z290⟩,⟨(R u8 Z1204 8),(R Z5261 u106 106),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1950,Z6268,Z1950,Z1950⟩,⟨Z2772,(R Z7107 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z518,Z4534,Z518,Z518⟩,⟨Z1405,(R Z5514 u106 106),Z1405,Z1405⟩,⟨Z2224,(R Z6452 u88 88),Z2224,Z2224⟩,⟨(R u60 Z3009 60),(R Z7340 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4969,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5668,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6644,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7660 u88 88) u104 104),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5143,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,⟨(R u49 Z2576 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4219,(R Z7771 u104 104),Z343⟩,⟨(R u93 Z1293 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R (R Z7195 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z548,(R Z4595 u106 106),Z548,Z548⟩,⟨(R u60 Z1426 60),Z5538,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),Z6500,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z722,(R (R Z5001 u63 63) u127 127),Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z5718 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),(R Z6723 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R (R Z7469 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,Z7688,(R u65 Z128 65)⟩,⟨Z1118,Z5179,Z1118,Z1118⟩,⟨Z1846,Z6118,Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z6979 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4331,(R Z7801 u104 104),(R (R u8 Z375 8) u16 16)⟩,⟨Z1345,Z5445,Z1345,Z1345⟩,⟨(R u8 Z2050 8),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2861 u64 64),(R Z7247 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z568,(R (R Z4692 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1471 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,Z6548,Z2275,Z2275⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7421 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5770 u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2467,(R (R Z6780 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3617,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,Z7586,(R u65 Z29 65)⟩,⟨(R Z959 u20 20),Z5097,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1754,Z5853,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6833,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4100,(R Z7722 u64 64),(R u65 Z227 65)⟩,⟨Z1172,(R (R Z5234 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6202 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z491,(R (R Z4466 u63 63) u127 127),Z491,Z491⟩,⟨Z1381,(R Z5489 u106 106),Z1381,Z1381⟩,⟨Z2198,Z6412,Z2198,Z2198⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z605,Z4933,Z605,Z605⟩,⟨(R u93 Z1499 93),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z6608 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R (R Z7441 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7639 u88 88),(R u65 Z62 65)⟩,⟨(R u84 Z1025 84),Z5122,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1808 103),(R Z6000 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R Z6861 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4163 u106 106),(R Z7746 u104 104),(R Z294 u72 72)⟩,⟨(R u8 Z1211 8),(R (R Z5267 u63 63) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1968,Z6284,Z1968,Z1968⟩,⟨(R Z2781 u126 126),(R Z7145 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z524,(R (R Z4551 u63 63) u127 127),Z524,Z524⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨Z2235,(R Z6460 u88 88),Z2235,Z2235⟩,⟨(R Z3049 u124 124),(R Z7354 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4974,Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R (R Z7457 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R (R Z7664 u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z5150 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z6062,Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4228 u106 106),Z7776,(R Z347 u72 72)⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6322 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2835 u127 127),(R (R Z7199 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z555,Z4608,Z555,Z555⟩,⟨(R u84 Z1441 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2252 60),Z6512,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z5007,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5732 u106 106),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R Z6752 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3546,(R (R Z7475 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3881,Z7692,(R u8 Z148 8)⟩,⟨Z1128,(R (R Z5189 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1853,Z6130,Z1853,Z1853⟩,⟨Z2626,(R Z6993 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4366 u63 63) u127 127),(R Z7806 u104 104),(R u65 Z434 65)⟩,⟨Z1349,Z5450,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z7259,Z2868,Z2868⟩⟩,⟨⟨Z575,(R (R Z4718 u63 63) u127 127),Z575,Z575⟩,⟨(R (R u29 Z1483 29) u61 61),Z5589,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6564,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3323,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z883,(R (R Z5050 u63 63) u127 127),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5785 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3632,Z7517,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7532,(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z5063,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z4070,(R Z7704 u64 64),Z176⟩,⟨(R Z1143 u88 88),(R Z5215 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1864,Z6144,Z1864,Z1864⟩,⟨(R u84 Z2661 84),(R Z7009 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z452 65),Z4397,Z7820,(R u65 Z452 65)⟩,⟨Z1356,Z5460,Z1356,Z1356⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨(R (R Z2891 u88 88) u104 104),Z7273,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z586 u16 16),Z4907,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1488 93),Z5599,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6576,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7605 u104 104),Z35⟩,⟨(R u84 Z970 84),Z5105,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1763 u106 106),Z5968,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2522,Z6842,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4120 u63 63) u127 127),(R Z7733 u104 104),(R u8 Z261 8)⟩,⟨Z1193,(R (R Z5246 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1937,Z6244,Z1937,Z1937⟩,⟨(R u62 Z2749 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z506,Z4498,Z506,Z506⟩,⟨Z1390,(R (R Z5498 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4957,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5649 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),(R Z6622 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R (R Z7446 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R (R Z7644 u88 88) u104 104),(R u65 Z67 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5129,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1819,Z6020,Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4186 u63 63) u127 127),Z7751,(R Z299 u72 72)⟩,⟨(R Z1223 u20 20),(R Z5292 u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z1973 u104 104),(R (R Z6300 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R (R Z7188 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z541,(R Z4564 u106 106),Z541,Z541⟩,⟨Z1414,Z5527,Z1414,Z1414⟩,⟨Z2240,(R Z6472 u88 88),Z2240,Z2240⟩,⟨(R u60 Z3056 60),(R Z7396 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z696,Z4981,Z696,Z696⟩,⟨(R u29 Z1556 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6692,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3498,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7670 u88 88),(R u65 Z115 65)⟩,⟨Z1095,Z5161,Z1095,Z1095⟩,⟨Z1835,Z6088,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6948,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4252 u63 63) u127 127),(R Z7786 u64 64),(R u8 Z360 8)⟩,⟨Z1329,(R (R Z5430 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2042,(R (R Z6332 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2846,(R (R Z7230 u88 88) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z560,(R Z4656 u106 106),Z560,Z560⟩,⟨(R u84 Z1450 84),(R Z5567 u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2257,Z6534,Z2257,Z2257⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z5016,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5742 u63 63) u127 127),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2446,Z6761,Z2446,Z2446⟩,⟨Z3575,(R (R Z7481 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7556 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),(R (R Z5072 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1725,(R (R Z5813 u63 63) u127 127),Z1725,Z1725⟩,⟨(R u113 Z2509 113),(R Z6810 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4084,(R Z7710 u104 104),(R u84 Z183 84)⟩,⟨(R Z1147 u88 88),(R (R Z5221 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u104 104),Z6160,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2670 84),Z7016,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z472,Z4422,Z7830,Z472⟩,⟨Z1360,Z5469,Z1360,Z1360⟩,⟨Z2158,Z6384,Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z7282 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4912,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5610 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z6588,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,(R (R Z7434 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7616,(R u1 Z39 1)⟩,⟨Z980,Z5111,Z980,Z980⟩,⟨(R Z1788 u39 39),Z5980,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z4147,Z7739,Z281⟩,⟨(R Z1198 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1946,Z6260,Z1946,Z1946⟩,⟨Z2763,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R Z510 u106 106),Z4515,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1395,Z5509,Z1395,Z1395⟩,⟨Z2221,Z6440,Z2221,Z2221⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7334 u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4965 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z5658,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6630,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R Z7450 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R Z7657 u88 88),(R u65 Z71 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5139,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1823,Z6034,Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z4202,Z7766,Z340⟩,⟨(R u93 Z1286 93),Z5299,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z545,(R (R Z4587 u63 63) u127 127),Z545,Z545⟩,⟨(R u60 Z1420 60),(R Z5535 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2244,(R Z6484 u88 88),Z2244,Z2244⟩,⟨(R u60 Z3066 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4995 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6708 u64 64),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3525,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R Z7676 u88 88),(R u65 Z125 65)⟩,⟨Z1111,(R Z5174 u106 106),Z1111,Z1111⟩,⟨Z1839,(R (R Z6110 u16 16) u80 80),Z1839,Z1839⟩,⟨(R u113 Z2605 113),(R Z6971 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z369 8),Z4326,(R Z7798 u104 104),(R u8 Z369 8)⟩,⟨Z1337,Z5438,Z1337,Z1337⟩,⟨(R u8 Z2046 8),(R (R Z6340 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2853,Z7238,Z2853,Z2853⟩⟩,⟨⟨Z564,(R (R (R Z4672 u63 63) u106 106) u127 127),Z564,Z564⟩,⟨(R Z1462 u124 124),Z5573,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),Z6542,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7418 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5036 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5757,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6770,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7575 u88 88),(R u65 Z26 65)⟩,⟨Z936,Z5093,Z936,Z936⟩,⟨Z1737,(R Z5843 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z6822 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4094 u106 106),(R Z7717 u64 64),(R u1 Z200 1)⟩,⟨Z1158,(R Z5228 u106 106),Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6192,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2688 49),(R Z7056 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z483,Z4450,(R Z7842 u64 64),Z483⟩,⟨Z1374,Z5476,Z1374,Z1374⟩,⟨Z2162,(R Z6404 u88 88),Z2162,Z2162⟩,⟨(R u113 Z2939 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R u93 Z1496 93),Z5621,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z6600 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,(R (R Z7438 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7636 u88 88),(R u1 Z43 1)⟩,⟨(R u84 Z1019 84),Z5117,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z1797 103),Z5992,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2530 49),(R Z6858 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z4155,(R Z7743 u104 104),Z291⟩,⟨Z1205,Z5262,Z1205,Z1205⟩,⟨Z1956,Z6272,Z1956,Z1956⟩,⟨Z2773,(R Z7120 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z519,Z4536,Z519,Z519⟩,⟨Z1406,Z5515,Z1406,Z1406⟩,⟨Z2225,(R Z6454 u88 88),Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7341 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4970,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6648,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R (R Z7454 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R (R Z7661 u88 88) u104 104),(R u1 Z90 1)⟩,⟨Z1065,Z5144,Z1065,Z1065⟩,⟨Z1827,(R Z6056 u88 88),Z1827,Z1827⟩,⟨(R u49 Z2577 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4220,(R Z7773 u104 104),(R u103 Z344 103)⟩,⟨(R u93 Z1299 93),Z5419,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z550,(R Z4596 u106 106),Z550,Z550⟩,⟨(R u60 Z1429 60),(R (R Z5541 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R Z6502 u104 104),Z2249,Z2249⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5719,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,(R (R Z7471 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R Z7689 u104 104),(R u65 Z129 65)⟩,⟨Z1119,(R (R Z5182 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1847,(R Z6122 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6982,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4334,(R (R Z7802 u64 64) u104 104),(R (R u8 Z377 8) u16 16)⟩,⟨Z1346,(R Z5447 u106 106),Z1346,Z1346⟩,⟨(R Z2051 u39 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2864 u64 64),Z7248,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z569,(R (R Z4706 u63 63) u127 127),Z569,Z569⟩,⟨(R u29 Z1473 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,Z6552,Z2277,Z2277⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2473,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2473,Z2473⟩,⟨Z3618,(R Z7501 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7589 u104 104),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),Z5098,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u106 106),(R (R Z5856 u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2517 113),(R Z6838 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,Z7724,(R u65 Z232 65)⟩,⟨Z1186,Z5236,Z1186,Z1186⟩,⟨(R u109 Z1917 109),Z6212,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z496,(R (R Z4467 u63 63) u127 127),Z496,Z496⟩,⟨Z1382,(R Z5490 u106 106),Z1382,Z1382⟩,⟨Z2199,Z6414,Z2199,Z2199⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7300 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z606,(R (R Z4936 u63 63) u127 127),Z606,Z606⟩,⟨Z1500,Z5638,Z1500,Z1500⟩,⟨(R u109 Z2318 109),(R Z6612 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,(R (R Z7442 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z7640 u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z1029 84),Z5123,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z1809 103),Z6004,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4164 u106 106),(R (R Z7747 u64 64) u104 104),(R Z295 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5270 u106 106),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1969,Z6288,Z1969,Z1969⟩,⟨(R Z2782 u126 126),(R (R Z7151 u64 64) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z529,(R (R Z4552 u63 63) u127 127),Z529,Z529⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨Z2236,(R (R Z6462 u88 88) u104 104),Z2236,Z2236⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7370 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4975,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5688 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6668,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3489,(R (R Z7458 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R (R Z7665 u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z5152,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4238,Z7779,(R u8 Z354 8)⟩,⟨Z1321,(R Z5424 u106 106),Z1321,Z1321⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6324 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R (R Z7200 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z556,(R (R Z4618 u63 63) u127 127),Z556,Z556⟩,⟨Z1442,Z5553,Z1442,Z1442⟩,⟨Z2253,Z6520,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z5008,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5733 u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6753,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3564,(R (R Z7476 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z150,Z4050,Z7694,Z150⟩,⟨Z1131,Z5208,Z1131,Z1131⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,⟨Z2628,Z6994,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4368 u63 63) u127 127),(R (R Z7807 u64 64) u104 104),(R u65 Z440 65)⟩,⟨Z1352,(R (R Z5453 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R Z6354 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R Z7264 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z579,(R (R Z4719 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1484 93),(R Z5591 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6568 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3328,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5053 u63 63) u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3633,Z7519,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7533,(R u65 Z19 65)⟩,⟨(R u84 Z921 84),(R Z5066 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5806 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4074,(R Z7705 u104 104),(R u84 Z177 84)⟩,⟨(R Z1144 u88 88),Z5216,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u104 104),Z6146,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2664 84),(R Z7010 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z455,Z4406,Z7821,Z455⟩,⟨Z1357,(R (R Z5463 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2152,Z6368,Z2152,Z2152⟩,⟨(R (R Z2892 u88 88) u104 104),Z7275,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z587 u16 16),Z4909,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5601 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z6578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7606 u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z971 84),(R Z5108 u106 106),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1765,(R (R Z5970 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2523 49),(R Z6847 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z262 8),Z4130,Z7734,(R u8 Z262 8)⟩,⟨(R Z1195 u88 88),Z5247,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,(R Z6248 u88 88),Z1940,Z1940⟩,⟨Z2750,(R (R Z7078 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4510 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1391,Z5499,Z1391,Z1391⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7320 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4959 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z5653,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6624 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R (R Z7447 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7645 u88 88),(R u65 Z68 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5133,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1820,Z6024,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z6905 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,(R (R Z4187 u63 63) u127 127),(R Z7753 u64 64),Z300⟩,⟨Z1254,(R Z5294 u106 106),Z1254,Z1254⟩,⟨(R Z1974 u104 104),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7189 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z542,Z4574,Z542,Z542⟩,⟨Z1416,Z5528,Z1416,Z1416⟩,⟨Z2241,(R Z6476 u88 88),Z2241,Z2241⟩,⟨(R u60 Z3060 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z714,Z4986,Z714,Z714⟩,⟨(R u29 Z1564 29),(R (R Z5704 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6696,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3500,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7671 u88 88),(R u65 Z116 65)⟩,⟨Z1096,(R (R Z5164 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1836,Z6090,Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6952,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4314,Z7794,(R u8 Z363 8)⟩,⟨Z1330,Z5431,Z1330,Z1330⟩,⟨(R u8 Z2043 8),(R (R Z6334 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2847,(R Z7231 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z561,(R Z4659 u106 106),Z561,Z561⟩,⟨Z1451,(R Z5568 u106 106),Z1451,Z1451⟩,⟨(R u60 Z2258 60),Z6536,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z774 u80 80),Z5017,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5743,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6763 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7565 u64 64),(R u65 Z23 65)⟩,⟨Z926,Z5088,Z926,Z926⟩,⟨Z1733,(R Z5838 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2510 113),(R Z6819 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4086,Z7712,(R u84 Z187 84)⟩,⟨Z1148,Z5222,Z1148,Z1148⟩,⟨(R Z1870 u104 104),Z6164,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2673 84),Z7017,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z475,Z4426,(R Z7831 u64 64),Z475⟩,⟨Z1368,(R (R Z5472 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2159,Z6388,Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R Z7291 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z4916,Z593,Z593⟩,⟨(R u93 Z1493 93),Z5613,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),Z6592,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3392,(R (R Z7435 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨Z988,(R (R Z5114 u63 63) u127 127),Z988,Z988⟩,⟨Z1789,(R Z5984 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z6855 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z4151,(R Z7740 u64 64),Z282⟩,⟨(R Z1199 u88 88),Z5258,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1947,(R Z6262 u104 104),Z1947,Z1947⟩,⟨Z2764,(R Z7083 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z511 u106 106),Z4518,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1396,Z5510,Z1396,Z1396⟩,⟨Z2222,Z6444,Z2222,Z2222⟩,⟨Z2999,(R (R Z7335 u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4967,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5659,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2328 109),Z6632,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R (R Z7451 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3799,(R Z7658 u88 88),Z87⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5141 u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1824,(R (R Z6042 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2574,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z341 103),Z4206,(R Z7769 u104 104),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,(R (R Z7193 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z546,(R (R Z4588 u63 63) u127 127),Z546,Z546⟩,⟨(R u60 Z1423 60),Z5536,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2245 60),(R Z6488 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4996,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),Z5713,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R Z6712 u64 64),Z2382,Z2382⟩,⟨Z3527,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R Z7677 u64 64) u88 88),(R u65 Z126 65)⟩,⟨Z1114,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1114,Z1114⟩,⟨Z1840,(R (R Z6112 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2612 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z372 8),Z4328,(R Z7799 u104 104),(R u8 Z372 8)⟩,⟨Z1343,Z5439,Z1343,Z1343⟩,⟨(R u8 Z2048 8),(R (R Z6342 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2856,Z7239,Z2856,Z2856⟩⟩,⟨⟨Z565,(R (R Z4690 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2262 60),Z6544,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7419 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5760 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6771 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3615,(R (R Z7486 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7576 u88 88),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R Z5095 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1750,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6829,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4095 u106 106),Z7720,(R u65 Z221 65)⟩,⟨Z1167,Z5229,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6194,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z4452,(R Z7852 u64 64),Z486⟩,⟨Z1375,Z5477,Z1375,Z1375⟩,⟨Z2189,Z6408,Z2189,Z2189⟩,⟨Z2942,(R (R Z7297 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z600,Z4926,Z600,Z600⟩,⟨(R u93 Z1497 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z6602 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3417,(R (R Z7439 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7637 u88 88),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),Z5118,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1798 103),Z5996,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2531 49),(R Z6859 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z4156,(R Z7744 u104 104),Z292⟩,⟨(R u8 Z1209 8),Z5263,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1960,Z6276,Z1960,Z1960⟩,⟨Z2776,(R Z7129 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z520,Z4538,Z520,Z520⟩,⟨Z1407,Z5516,Z1407,Z1407⟩,⟨Z2229,(R Z6456 u88 88),Z2229,Z2229⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7345 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4972 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5673 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6656,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R (R Z7455 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z7662 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z5147 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6058,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4226 u106 106),(R Z7774 u104 104),(R u103 Z345 103)⟩,⟨Z1304,Z5420,Z1304,Z1304⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,Z4600,Z551,Z551⟩,⟨(R u60 Z1432 60),(R Z5544 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),(R Z6504 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7407 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z5005 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z5721,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6737,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R (R Z7472 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7690,(R u65 Z130 65)⟩,⟨Z1120,Z5183,Z1120,Z1120⟩,⟨Z1848,(R Z6124 u88 88),Z1848,Z1848⟩,⟨(R u113 Z2616 113),(R Z6984 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4354,(R Z7803 u104 104),(R (R u8 Z379 8) u16 16)⟩,⟨Z1347,Z5448,Z1347,Z1347⟩,⟨Z2083,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨(R Z2866 u64 64),(R Z7249 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z573,(R (R Z4707 u63 63) u127 127),Z573,Z573⟩,⟨(R u29 Z1474 29),Z5587,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,Z6556,Z2286,Z2286⟩,⟨Z3317,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5046 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5778 u63 63) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2482 u104 104),(R (R Z6782 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3619,(R Z7505 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,Z7590,(R u65 Z31 65)⟩,⟨(R u84 Z967 84),(R (R Z5101 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1760 u106 106),(R (R Z5859 u63 63) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2518 113),Z6839,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4106,Z7730,(R u65 Z233 65)⟩,⟨Z1190,Z5237,Z1190,Z1190⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨Z2731,(R (R Z7073 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z497,(R (R Z4468 u63 63) u127 127),Z497,Z497⟩,⟨Z1383,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1383,Z1383⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z607,Z4952,Z607,Z607⟩,⟨(R u29 Z1501 29),Z5639,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z6614 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R Z7641 u88 88),(R u65 Z64 65)⟩,⟨(R u84 Z1030 84),(R (R Z5126 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1811,Z6008,Z1811,Z1811⟩,⟨(R u113 Z2551 113),Z6863,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4174,Z7748,(R Z296 u72 72)⟩,⟨Z1216,(R (R Z5276 u63 63) u127 127),Z1216,Z1216⟩,⟨Z1970,(R (R Z6294 u16 16) u80 80),Z1970,Z1970⟩,⟨(R Z2784 u126 126),(R Z7162 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z531,Z4554,Z531,Z531⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨Z2237,(R (R Z6464 u88 88) u104 104),Z2237,Z2237⟩,⟨(R Z3051 u127 127),(R Z7374 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4978 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1553,Z1553⟩,⟨(R u45 Z2336 45),(R Z6670 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3491,(R (R Z7459 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R (R Z5156 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,(R Z6072 u104 104),Z1832,Z1832⟩,⟨(R u49 Z2588 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z356 8),Z4239,(R Z7781 u64 64),(R u8 Z356 8)⟩,⟨Z1322,Z5425,Z1322,Z1322⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6326 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z557,(R (R Z4619 u63 63) u127 127),Z557,Z557⟩,⟨(R u84 Z1444 84),Z5554,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2254 60),Z6524,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z767,(R (R Z5011 u63 63) u127 127),Z767,Z767⟩,⟨(R Z1628 u64 64),(R Z5734 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2421 109),Z6754,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,(R (R Z7477 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4051,(R Z7696 u64 64),(R u8 Z159 8)⟩,⟨Z1138,Z5210,Z1138,Z1138⟩,⟨Z1858,Z6134,Z1858,Z1858⟩,⟨(R u60 Z2642 60),Z6995,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R Z7808 u104 104),(R u65 Z441 65)⟩,⟨Z1353,(R Z5457 u106 106),Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R Z6356 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R Z7265 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z580,(R (R Z4720 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),(R Z6570 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3333,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),Z5058,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6786 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3635,Z7522,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7538 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z922 84),Z5067,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,Z5807,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4078,(R Z7706 u104 104),(R u84 Z181 84)⟩,⟨(R Z1145 u88 88),Z5217,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u104 104),Z6148,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,(R Z7011 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z459,(R (R Z4418 u63 63) u127 127),(R Z7822 u64 64),Z459⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R Z7277 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4910,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R Z7609 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z972 84),Z5109,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1786 u39 39),(R (R Z5972 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2524 49),(R Z6848 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4134,Z7735,(R u8 Z263 8)⟩,⟨(R Z1196 u88 88),Z5253,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z6252,Z1943,Z1943⟩,⟨(R u62 Z2754 62),(R (R Z7079 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4511 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1393,(R (R Z5502 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2219,Z6428,Z2219,Z2219⟩,⟨(R (R Z2996 u106 106) u124 124),Z7323,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z615,Z4961,Z615,Z615⟩,⟨(R u29 Z1506 29),Z5654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7448 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R Z7649 u88 88),(R u65 Z69 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5137 u63 63) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1821,(R Z6026 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4188 u63 63) u127 127),Z7757,(R u8 Z302 8)⟩,⟨(R u29 Z1255 29),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1975,Z1975⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z543,Z4575,Z543,Z543⟩,⟨(R u60 Z1417 60),(R (R Z5531 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R Z6478 u88 88),Z2242,Z2242⟩,⟨(R u60 Z3061 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z715,(R (R Z4990 u63 63) u127 127),Z715,Z715⟩,⟨(R u29 Z1565 29),Z5708,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6701,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R Z7672 u64 64) u88 88),(R u65 Z117 65)⟩,⟨Z1107,(R Z5172 u106 106),Z1107,Z1107⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6956,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4318,(R Z7795 u64 64),(R u8 Z365 8)⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨Z2044,(R (R Z6336 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2850,(R Z7233 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z562,(R (R (R Z4670 u63 63) u106 106) u127 127),Z562,Z562⟩,⟨(R u84 Z1453 84),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2259 60),(R Z6538 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3310,(R (R Z7416 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z776,(R (R Z5020 u63 63) u127 127),Z776,Z776⟩,⟨Z1639,(R (R Z5746 u63 63) u127 127),Z1639,Z1639⟩,⟨(R Z2457 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3591,(R (R Z7483 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7567 u88 88),(R u65 Z24 65)⟩,⟨Z927,Z5090,Z927,Z927⟩,⟨Z1735,(R Z5839 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6820 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4087,Z7715,(R Z189 u72 72)⟩,⟨Z1154,Z5223,Z1154,Z1154⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨(R Z2675 u124 124),(R Z7041 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z478,Z4434,Z7840,Z478⟩,⟨Z1369,(R Z5474 u106 106),Z1369,Z1369⟩,⟨Z2160,Z6392,Z2160,Z2160⟩,⟨(R u113 Z2933 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,(R (R Z4920 u63 63) u127 127),Z594,Z594⟩,⟨(R u93 Z1494 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6596,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3393,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7631 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z1017 84),Z5115,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u39 39),Z5988,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6856 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z4152,(R Z7741 u104 104),Z283⟩,⟨Z1203,Z5259,Z1203,Z1203⟩,⟨Z1948,(R Z6264 u104 104),Z1948,Z1948⟩,⟨Z2770,(R Z7095 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z512,(R Z4527 u106 106),Z512,Z512⟩,⟨Z1402,Z5511,Z1402,Z1402⟩,⟨Z2223,(R Z6448 u64 64),Z2223,Z2223⟩,⟨(R u60 Z3007 60),(R Z7336 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4968,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5662 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2329,Z6640,Z2329,Z2329⟩,⟨Z3460,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R (R Z7659 u64 64) u88 88),Z88⟩,⟨Z1042,Z5142,Z1042,Z1042⟩,⟨Z1825,Z6046,Z1825,Z1825⟩,⟨Z2575,(R (R Z6935 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),Z4218,(R Z7770 u104 104),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z547,(R Z4594 u106 106),Z547,Z547⟩,⟨Z1425,Z5537,Z1425,Z1425⟩,⟨Z2246,Z6496,Z2246,Z2246⟩,⟨(R u60 Z3068 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4997,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,(R (R Z7468 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R Z7686 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1116,Z5178,Z1116,Z1116⟩,⟨Z1844,Z6114,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R Z6975 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4330,(R Z7800 u104 104),(R (R u8 Z374 8) u16 16)⟩,⟨Z1344,(R (R Z5442 u63 63) u127 127),Z1344,Z1344⟩,⟨(R u8 Z2049 8),(R (R Z6344 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2859,Z7245,Z2859,Z2859⟩⟩,⟨⟨Z567,(R (R Z4691 u63 63) u127 127),Z567,Z567⟩,⟨(R u29 Z1470 29),Z5577,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z6546,Z2273,Z2273⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7420 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5038 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5769 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3616,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,Z7581,(R u65 Z28 65)⟩,⟨(R Z958 u20 20),Z5096,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1751,(R (R (R Z5849 u63 63) u106 106) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z6831 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4096 u106 106),Z7721,(R u65 Z226 65)⟩,⟨Z1169,Z5231,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6196,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4454,Z488,Z488⟩,⟨Z1380,(R (R Z5480 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2197,Z6410,Z2197,Z2197⟩,⟨Z2946,(R (R Z7298 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z601,(R Z4930 u106 106),Z601,Z601⟩,⟨(R u93 Z1498 93),(R Z5633 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z6604 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3422,(R (R Z7440 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7638 u88 88),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),Z5121,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1799,(R Z5998 u104 104),Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R Z6860 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R Z4162 u106 106),(R Z7745 u104 104),Z293⟩,⟨Z1210,Z5264,Z1210,Z1210⟩,⟨Z1967,Z6280,Z1967,Z1967⟩,⟨Z2779,(R Z7144 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z522,(R (R Z4550 u63 63) u127 127),Z522,Z522⟩,⟨Z1408,(R (R Z5520 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2230,(R Z6458 u88 88),Z2230,Z2230⟩,⟨(R (R Z3048 u124 124) u127 127),Z7351,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4973,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5675,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3467,(R (R Z7456 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R (R Z7663 u88 88) u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5148,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z6060,Z1829,Z1829⟩,⟨(R u49 Z2579 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4227 u106 106),(R (R Z7775 u64 64) u104 104),(R u103 Z346 103)⟩,⟨Z1307,Z5421,Z1307,Z1307⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7198 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,Z4607,Z554,Z554⟩,⟨Z1440,Z5546,Z1440,Z1440⟩,⟨Z2251,Z6508,Z2251,Z2251⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z5006,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5724 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3545,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7691,Z141⟩,⟨Z1121,(R (R Z5186 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1852,Z6128,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4355,(R Z7804 u104 104),(R u1 Z408 1)⟩,⟨Z1348,Z5449,Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z6350,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R Z7257 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z574,(R (R Z4708 u63 63) u127 127),Z574,Z574⟩,⟨(R u29 Z1477 29),Z5588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6560,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3318,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5047,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5782 u63 63) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6783 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3620,(R Z7509 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,Z7591,(R u65 Z32 65)⟩,⟨(R u84 Z968 84),Z5102,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1761,(R (R Z5865 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u113 Z2519 113),(R Z6840 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,(R (R Z4118 u63 63) u127 127),(R Z7731 u64 64),Z244⟩,⟨Z1191,(R Z5240 u106 106),Z1191,Z1191⟩,⟨Z1930,(R (R Z6234 u16 16) u80 80),Z1930,Z1930⟩,⟨Z2734,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4470,Z499,Z499⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2210,(R Z6418 u104 104),Z2210,Z2210⟩,⟨(R u62 Z2965 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z611,Z4954,Z611,Z611⟩,⟨(R u29 Z1502 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),(R Z6616 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,(R (R Z7444 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R (R Z7642 u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z1031 84),Z5127,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1815,Z6012,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R Z6868 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4175,Z7749,(R Z297 u72 72)⟩,⟨(R u8 Z1217 8),(R Z5278 u106 106),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1971 u104 104),(R (R Z6296 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2785 u126 126),(R (R Z7173 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z536,Z4555,Z536,Z536⟩,⟨Z1412,(R Z5525 u106 106),Z1412,Z1412⟩,⟨Z2238,(R Z6468 u88 88),Z2238,Z2238⟩,⟨(R u60 Z3054 60),(R (R Z7376 u64 64) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4979,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5693,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6676,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3495,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R Z7667 u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),(R Z5158 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,Z6074,Z1833,Z1833⟩,⟨(R u49 Z2589 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4250 u63 63) u127 127),Z7784,(R u8 Z357 8)⟩,⟨Z1323,Z5426,Z1323,Z1323⟩,⟨(R u103 Z2029 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R Z7203 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z558,(R (R Z4620 u63 63) u127 127),Z558,Z558⟩,⟨Z1445,(R (R Z5558 u63 63) u127 127),Z1445,Z1445⟩,⟨Z2255,Z6528,Z2255,Z2255⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5014 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5737 u63 63) u106 106) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6755,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3569,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4054,(R Z7697 u104 104),(R Z165 u20 20)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z1859,(R Z6138 u104 104),Z1859,Z1859⟩,⟨(R u60 Z2645 60),Z6998,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R Z7812 u104 104),(R u65 Z446 65)⟩,⟨Z1354,Z5458,Z1354,Z1354⟩,⟨(R Z2133 u106 106),Z6360,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7269 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z581,Z4904,Z581,Z581⟩,⟨(R u93 Z1486 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6572 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3335,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),Z5060,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5798 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6787 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,Z7524,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35481 ok35481)
