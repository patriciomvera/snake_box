import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 1360112928808026126) (lf 138550143057966) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1024093) (lf 134151559610406) (lf 1024093) (lf 1024093)) (lf 135805995245751)) (node (node (lf 40133315338245) (lf 16913031292) (lf 40133315338245) (lf 40133315338245)) (node (lf 1107989974220161174) (lf 9372026953419035902006) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16443613413) (lf 3244303)) (node (node (lf 1237015) (lf 139646432968720) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 9372026969911710318676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943787) (lf 3293515)) (node (node (lf 1368103) (lf 7896107275837910876200) (lf 1368103) (lf 1368103)) (node (lf 1071978770662473870) (lf 107761669537806) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986896947) (lf 10939269136))) (node (node (node (lf 1335435) (lf 963870386754863158) (lf 1335435) (lf 1335435)) (node (lf 16174669993) (lf 1116991671687970868) (lf 16174669993) (lf 16174669993)) (node (lf 17114587351) (lf 114362497499206) (lf 17114587351) (lf 17114587351)) (lf 136905775554793)) (node (node (lf 909820592747806859) (lf 1117024662070427760) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 417835) (lf 1080981565829988416) (lf 417835) (lf 417835)) (lf 6912794663) (lf 3440927)) (node (node (lf 14429708439) (lf 1144030862041055248) (lf 14429708439) (lf 14429708439)) (node (lf 44535120453701) (lf 6124994647185017716744) (lf 44535120453701) (lf 44535120453701)) (lf 1080994218402152620) (lf 3440993)) (node (node (lf 2751782949) (lf 810742495222071340) (lf 2751782949) (lf 2751782949)) (node (lf 16309215443) (lf 7305793440084505690132) (lf 16309215443) (lf 16309215443)) (lf 112434676557187077582258228) (lf 774708756708950046))) (node (node (node (lf 10000343173) (lf 116561319460928) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 9150593965840568942644) (lf 29140480991253) (lf 29140480991253)) (node (lf 876611) (lf 129757942218856) (lf 876611) (lf 876611)) (lf 1139544861982818492)) (node (node (lf 9961448974183116652550) (lf 1144006672784883728) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (lf 108807751488355205487820872) (lf 3326251)) (node (node (lf 1279072875734794252) (lf 963857187447767070) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (lf 17114734831) (lf 3211631)) (node (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 65426781003799) (lf 107762206408726) (lf 65426781003799) (lf 65426781003799)) (lf 139104664461493) (lf 810740302842593320))) (node (node (node (lf 2617434119) (lf 1144024269602144328) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319459988) (lf 116560447045686) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1990819) (lf 3219847)) (node (node (lf 1225023080250834952) (lf 1008905279020367888) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 581699) (lf 138552827412566) (lf 581699) (lf 581699)) (lf 132506789159081) (lf 3408193)) (node (node (lf 1351843) (lf 9371729708147047514152) (lf 1351843) (lf 1351843)) (node (lf 14027415695) (lf 134149814779916) (lf 14027415695) (lf 14027415695)) (lf 1657386792662171752) (lf 3375485)) (node (node (lf 59926403915789) (lf 8264952088618760306734) (lf 59926403915789) (lf 59926403915789)) (node (lf 761939) (lf 107763145932836) (lf 761939) (lf 761939)) (lf 69826975260727) (lf 1008900885470511148)))) (node (node (node (node (lf 548871) (lf 963869287243235380) (lf 548871) (lf 548871)) (node (lf 11745452199) (lf 819754092523339828) (lf 11745452199) (lf 11745452199)) (node (lf 138553499295956) (lf 108864805060676) (lf 138553499295956) (lf 138553499295956)) (lf 135805189939383)) (node (node (lf 11342520455) (lf 963886881576763476) (lf 11342520455) (lf 11342520455)) (node (lf 4362526773) (lf 1117002666804314176) (lf 4362526773) (lf 4362526773)) (lf 16443547813) (lf 3522833)) (node (node (lf 30238650327047) (lf 1135017065582231568) (lf 30238650327047) (lf 30238650327047)) (node (lf 12027664485213765386246) (lf 9150666042126304673878) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 68727060930661) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 131952670539816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843385361) (lf 9076689875064563744782) (lf 62127843385361) (lf 62127843385361)) (lf 16443662515) (lf 548880))) (node (node (node (lf 7158066364012550996100) (lf 1080971125167358006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107552936) (lf 7896107282434980642868) (lf 16107552936) (lf 16107552936)) (node (lf 17114587295) (lf 135253218738246) (lf 17114587295) (lf 17114587295)) (lf 136905708437736)) (node (node (lf 24740152582149) (lf 1144050655733727352) (lf 24740152582149) (lf 24740152582149)) (node (lf 1548459) (lf 1117015860944044096) (lf 1548459) (lf 1548459)) (lf 15638257831) (lf 3178789)) (node (node (lf 100615985488019) (lf 1144050653250650128) (lf 100615985488019) (lf 100615985488019)) (node (lf 44535120453641) (lf 90169080578056) (lf 44535120453641) (lf 44535120453641)) (lf 1957999) (lf 3539297)) (node (node (lf 7046766631) (lf 7379517379178834346028) (lf 7046766631) (lf 7046766631)) (node (lf 64327135043605) (lf 108861583835156) (lf 64327135043605) (lf 64327135043605)) (lf 136905641320661) (lf 10940039198))) (node (node (node (lf 13221601413) (lf 131952334995520) (lf 13221601413) (lf 13221601413)) (node (lf 7852171285) (lf 9298276004821570879540) (lf 7852171285) (lf 7852171285)) (node (lf 1925349) (lf 1900648) (lf 1925349) (lf 1925349)) (lf 210015244632158)) (node (node (lf 11745222795) (lf 1135001672419213328) (lf 11745222795) (lf 11745222795)) (node (lf 12685058221) (lf 9298122893429356281928) (lf 12685058221) (lf 12685058221)) (lf 136905372803303) (lf 3457327)) (node (node (lf 157236471259150) (lf 131951999451166) (lf 157236471259150) (lf 157236471259150)) (node (lf 128106595131529) (lf 130851011411976) (lf 128106595131529) (lf 128106595131529)) (lf 140203773485231) (lf 3375473)) (node (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 8707754997987748134934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298276040563618513076) (lf 954855490918711336))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (node (lf 7986405415) (lf 136351656640566) (lf 7986405415) (lf 7986405415)) (lf 7852597349) (lf 3326211)) (node (node (lf 945853788350218387) (lf 100059853537296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1630403) (lf 138553498501216) (lf 1630403) (lf 1630403)) (lf 8855486620552901755048) (lf 3547567)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (node (lf 16040845521) (lf 6124994650483552600078) (lf 16040845521) (lf 16040845521)) (lf 1657386792527921232) (lf 3506557)) (node (node (lf 11068532865973856059404) (lf 8855256906177794457646) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1810643) (lf 114360215797796) (lf 1810643) (lf 1810643)) (lf 113038991888536552793096246) (lf 819750800632234030)))) (node (node (node (node (lf 1204357) (lf 1135006073083625524) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 8855256909476329340980) (lf 16040452263) (lf 16040452263)) (node (lf 6510338079) (lf 129755526299716) (lf 6510338079) (lf 6510338079)) (lf 9150697582724241866934)) (node (node (lf 13490266249) (lf 1144030864524427348) (lf 13490266249) (lf 13490266249)) (node (lf 8120705079) (lf 16107044928) (lf 8120705079) (lf 8120705079)) (lf 7449944167) (lf 3277079)) (node (node (lf 10256777044239291965458) (lf 16107044880) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 14430052551) (lf 9298276037806919712880) (lf 14430052551) (lf 14430052551)) (lf 139104396091627) (lf 3359067)) (node (node (lf 127005875314855) (lf 8855392010868080934952) (lf 127005875314855) (lf 127005875314855)) (node (lf 16175079633) (lf 127552879132686) (lf 16175079633) (lf 16175079633)) (lf 2007157) (lf 117653516083216))) (node (node (node (lf 2483101701) (lf 1144014371850010678) (lf 2483101701) (lf 2483101701)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 193520556818512) (lf 9076870049835984470086) (lf 193520556818512) (lf 193520556818512)) (lf 1711436585662906428)) (node (node (lf 94567463469188) (lf 756691601501437968) (lf 94567463469188) (lf 94567463469188)) (node (lf 104466222563498) (lf 1135043453861691456) (lf 104466222563498) (lf 104466222563498)) (lf 16577781959) (lf 3309861)) (node (node (lf 7896026205551422750854) (lf 9371702681051725103134) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 69826438324271) (lf 3309923)) (node (node (lf 57727112224777) (lf 11543248940) (lf 57727112224777) (lf 57727112224777)) (node (lf 134705007206597) (lf 134150351650836) (lf 134705007206597) (lf 134705007206597)) (lf 134706483601589) (lf 963859941058854942))) (node (node (node (lf 7231862348606289805445) (lf 138546787147840) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573461) (lf 1008906378532094006) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925351) (lf 1998964) (lf 1925351) (lf 1925351)) (lf 140204243271902)) (node (node (lf 783713206178758790) (lf 1008901980485435408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819292335) (lf 123159530176596) (lf 12819292335) (lf 12819292335)) (lf 128108608430249) (lf 3178809)) (node (node (lf 999903581552427150) (lf 9298167906335885885470) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1044945627757707400) (lf 9002749775282748817420) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911023) (lf 3277173)) (node (node (lf 11745468587) (lf 9371900847131911159852) (lf 11745468587) (lf 11745468587)) (node (lf 135804116066455) (lf 127553416003606) (lf 135804116066455) (lf 135804116066455)) (lf 9298276040562678857908) (lf 1144006675268616232))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 9298113876334496874550) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3514795)) (node (node (lf 5704687637) (lf 1080963973643681808) (lf 5704687637) (lf 5704687637)) (node (lf 46734143692805) (lf 139654083887216) (lf 46734143692805) (lf 46734143692805)) (lf 7449976939) (lf 3162439)) (node (node (lf 99517413531813) (lf 7379517376979811090472) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729743) (lf 82472901722126) (lf 13624729743) (lf 13624729743)) (lf 16175194345) (lf 3408255)) (node (node (lf 12684992677) (lf 1008901980485582894) (lf 12684992677) (lf 12684992677)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 140204444672231) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 100060054945846) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 12080119860) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101321431) (lf 1605700) (lf 15101321431) (lf 15101321431)) (lf 8121147509)) (node (node (lf 2885804043) (lf 1135024764781297750) (lf 2885804043) (lf 2885804043)) (node (lf 8120705065) (lf 1080980466318344256) (lf 8120705065) (lf 8120705065)) (lf 7986864231) (lf 3490077)) (node (node (lf 12282159251) (lf 1008922871206674448) (lf 12282159251) (lf 12282159251)) (node (lf 15503909063) (lf 76974940848136) (lf 15503909063) (lf 15503909063)) (lf 132507057823917) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 9371954888128416448552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 129751902421006) (lf 5839167571) (lf 5839167571)) (lf 68727597867061) (lf 138549404860432))) (node (node (node (lf 2483200005) (lf 1335360) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 123709958095056) (lf 1704016) (lf 123709958095056) (lf 123709958095056)) (lf 139104597410012)) (node (node (lf 17043571204107) (lf 810740295393411088) (lf 17043571204107) (lf 17043571204107)) (node (lf 532541) (lf 117661166649416) (lf 532541) (lf 532541)) (lf 1908841) (lf 3309863)) (node (node (lf 10067542152) (lf 810734798640676894) (lf 10067542152) (lf 10067542152)) (node (lf 114912455614661) (lf 108860778528776) (lf 114912455614661) (lf 114912455614661)) (lf 16175194347) (lf 3309929)) (node (node (lf 11342766217) (lf 1135001672419377196) (lf 11342766217) (lf 11342766217)) (node (lf 1098999269653364884) (lf 90170020102166) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641205973) (lf 1134996726899245086))) (node (node (node (lf 2617319431) (lf 13422362659) (lf 2617319431) (lf 2617319431)) (node (lf 1098981675319574692) (lf 109963377180726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990891) (lf 134155988795496) (lf 1990891) (lf 1990891)) (lf 1148553160883421374)) (node (node (lf 44531361882121) (lf 98960341893136) (lf 44531361882121) (lf 44531361882121)) (node (lf 17114325167) (lf 139652204838996) (lf 17114325167) (lf 17114325167)) (lf 136904835899561) (lf 3391803)) (node (node (lf 303139) (lf 94569274638376) (lf 303139) (lf 303139)) (node (lf 1925323) (lf 114358605185036) (lf 1925323) (lf 1925323)) (lf 62129856946281) (lf 3424633)) (node (node (lf 15772016811) (lf 9371954890327439704108) (lf 15772016811) (lf 15772016811)) (node (lf 1108003719927611542) (lf 1228822) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69827109511255) (lf 11543085091))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (node (lf 135802505322663) (lf 9150593966940080570422) (lf 135802505322663) (lf 135802505322663)) (lf 15906709733) (lf 3260681)) (node (node (lf 12147925125) (lf 116553870213136) (lf 12147925125) (lf 12147925125)) (node (lf 125908377215173) (lf 8855401042256591503444) (lf 125908377215173) (lf 125908377215173)) (lf 7449960491) (lf 3424585)) (node (node (lf 125906229502117) (lf 11274813480) (lf 125906229502117) (lf 125906229502117)) (node (lf 999913480043151502) (lf 91268994875406) (lf 999913480043151502) (lf 999913480043151502)) (lf 16175145169) (lf 1335363)) (node (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8389402717) (lf 108862791794726) (lf 8389402717) (lf 8389402717)) (lf 136905775440055) (lf 1135002771931029550))))) (node (node (node (node (node (lf 90119) (lf 12080930868) (lf 90119) (lf 90119)) (node (lf 1360147563759878182) (lf 9298113871936450363438) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 15101305045) (lf 135251071254566) (lf 15101305045) (lf 15101305045)) (lf 140204310323415)) (node (node (lf 40134926016521) (lf 17046986878) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107986125593821334) (lf 13422362688) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15906676933) (lf 3293455)) (node (node (lf 30238650327059) (lf 13422362640) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670170696942895236) (lf 9298276022413756923988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1071986469458493610) (lf 3342667)) (node (node (lf 30239724216359) (lf 8855337967672552390696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 108861181181966) (lf 1712209) (lf 1712209)) (lf 7718199347) (lf 109955994902544))) (node (node (node (lf 1597579) (lf 963870381587324982) (lf 1597579) (lf 1597579)) (node (lf 16174653609) (lf 1135006070465888308) (lf 16174653609) (lf 16174653609)) (node (lf 14967038111) (lf 127556637229126) (lf 14967038111) (lf 14967038111)) (lf 136905708437736)) (node (node (lf 1155085) (lf 1135039058432458864) (lf 1155085) (lf 1155085)) (node (lf 172627352502314) (lf 1117010363385823296) (lf 172627352502314) (lf 172627352502314)) (lf 16040927463) (lf 3473695)) (node (node (lf 12282159239) (lf 1135030259721961488) (lf 12282159239) (lf 12282159239)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (lf 1135039063399415980) (lf 3473761)) (node (node (lf 22542605918217) (lf 98967589650476) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 112434528969722038816768052) (lf 810737553727979550))) (node (node (node (lf 11074084997) (lf 117658683621440) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 9298167918430513791028) (lf 64324987412501) (lf 64324987412501)) (node (lf 942147) (lf 130857453863016) (lf 942147) (lf 942147)) (lf 2089087)) (node (node (lf 9961448981879765196810) (lf 11543085072) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 499757) (lf 139651399532616) (lf 499757) (lf 499757)) (lf 108807751488355205487820840) (lf 3391789)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 135249057988616) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735727) (lf 3244399)) (node (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426780905495) (lf 7674737329858134196246) (lf 65426780905495) (lf 65426780905495)) (lf 139104664330421) (lf 819747502097350696))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (lf 8929278100447367282850) (lf 3227907)) (node (node (lf 1543675923) (lf 1116991671687872528) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 139652339056726) (lf 614467) (lf 614467)) (lf 136904835670185) (lf 3473729)) (node (node (lf 1368227) (lf 6715425583125804515368) (lf 1368227) (lf 1368227)) (node (lf 14966988999) (lf 1146892) (lf 14966988999) (lf 14966988999)) (lf 13577312605488510992464) (lf 3391869)) (node (node (lf 11068316684945203691532) (lf 9297969756748374245422) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 778323) (lf 108862657576996) (lf 778323) (lf 778323)) (lf 69826975162455) (lf 1116987276527599660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869282075697204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452175) (lf 7379517383576880857140) (lf 11745452175) (lf 11745452175)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 9372063017957968363734)) (node (node (lf 13490004103) (lf 1080980466318344259) (lf 13490004103) (lf 13490004103)) (node (lf 3691421737) (lf 14227767360) (lf 3691421737) (lf 3691421737)) (lf 15369543845) (lf 3178773)) (node (node (lf 47830836371463) (lf 14227767312) (lf 47830836371463) (lf 47830836371463)) (node (lf 12027736542807803314182) (lf 9372026971011221946454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129722662957) (lf 3408215)) (node (node (lf 88859811120685952352403462) (lf 136350717116456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192721) (lf 114358739402766) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243) (lf 1597456))) (node (node (node (lf 1089541) (lf 1116992774085738550) (lf 1089541) (lf 1089541)) (node (lf 16107536552) (lf 8265042163909842763828) (lf 16107536552) (lf 16107536552)) (node (lf 1843297) (lf 1622086) (lf 1843297) (lf 1843297)) (lf 16712122600)) (node (node (lf 3020038157) (lf 1144052854756982908) (lf 3020038157) (lf 3020038157)) (node (lf 1564851) (lf 1135030259721961536) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3195173)) (node (node (lf 118209782145171) (lf 1144052852273938448) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574827) (lf 3162467)) (node (node (lf 57727112241161) (lf 100067101294636) (lf 57727112241161) (lf 57727112241161)) (node (lf 12544308438262509879364) (lf 114359142055956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905641320629) (lf 10603749406))) (node (node (node (lf 11074183301) (lf 131948912074816) (lf 11074183301) (lf 11074183301)) (node (lf 64324987297813) (lf 900819985864589366) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 135255768875116) (lf 1990885) (lf 1990885)) (lf 1720444884563640414)) (node (node (lf 10671480967) (lf 95661806960656) (lf 10671480967) (lf 10671480967)) (node (lf 16980091061) (lf 9372026963314640552008) (lf 16980091061) (lf 16980091061)) (lf 132506789404873) (lf 3506479)) (node (node (lf 10671546511) (lf 136350046027806) (lf 10671546511) (lf 10671546511)) (node (lf 128107132035209) (lf 134149546344456) (lf 128107132035209) (lf 128107132035209)) (lf 16040943791) (lf 3457393)) (node (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 135804116164807) (lf 8781541974282720559126) (lf 135804116164807) (lf 135804116164807)) (lf 9298276040563618382004) (lf 1116985077504344104))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (node (lf 7986405399) (lf 138550679928886) (lf 7986405399) (lf 7986405399)) (lf 7047258181) (lf 3416479)) (node (node (lf 1220629) (lf 12214255632) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 139653010145376) (lf 1663171) (lf 1663171)) (lf 9150634525732254580904) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 7822230227550390878248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966988943) (lf 7305586271203111387150) (lf 14966988943) (lf 14966988943)) (lf 132507192107241) (lf 3539325)) (node (node (lf 11068532865973856010252) (lf 9297978763947629002798) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1810635) (lf 127554355527716) (lf 1810635) (lf 1810635)) (lf 140204444672243) (lf 95668450885678)))) (node (node (node (node (lf 1335429) (lf 1135006070465912884) (lf 1335429) (lf 1335429)) (node (lf 12819226767) (lf 9297978767246163886132) (lf 12819226767) (lf 12819226767)) (node (lf 8523604055) (lf 130855037943876) (lf 8523604055) (lf 8523604055)) (lf 9372063017957162926262)) (node (node (lf 900812293645844612) (lf 1080981565829988419) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8120623145) (lf 16643981376) (lf 8120623145) (lf 8120623145)) (lf 7986815079) (lf 3375389)) (node (node (lf 10256777044238822162438) (lf 16643981328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15503794375) (lf 9372063014101892137072) (lf 15503794375) (lf 15503794375)) (lf 132507057873069) (lf 3391835)) (node (node (lf 100617059360903) (lf 9150539916047970631720) (lf 100617059360903) (lf 100617059360903)) (node (lf 132506252353737) (lf 135249460641806) (lf 132506252353737) (lf 132506252353737)) (lf 68727329415253) (lf 117660831105040))) (node (node (node (lf 4630585349) (lf 109955995164736) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 193520556802128) (lf 127557308317776) (lf 193520556802128) (lf 193520556802128)) (lf 1711436585126035516)) (node (node (lf 11543879818) (lf 86865713807376) (lf 11543879818) (lf 11543879818)) (node (lf 1548349) (lf 1144050653250650176) (lf 1548349) (lf 1548349)) (lf 16577781927) (lf 3162407)) (node (node (lf 1237141) (lf 94568603549726) (lf 1237141) (lf 1237141)) (node (lf 57729796874249) (lf 107761266884616) (lf 57729796874249) (lf 57729796874249)) (lf 69826438291503) (lf 3342691)) (node (node (lf 7046766601) (lf 954857684640202796) (lf 7046766601) (lf 7046766601)) (node (lf 134704470204565) (lf 1212436) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028069) (lf 963877533244899358))) (node (node (node (lf 1105927) (lf 138551552344128) (lf 1105927) (lf 1105927)) (node (lf 134702859460773) (lf 1080963973643763766) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990887) (lf 2015350) (lf 1990887) (lf 1990887)) (lf 140204243271870)) (node (node (lf 9346855575561) (lf 1116988373152940048) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292319) (lf 131955623329876) (lf 12819292319) (lf 12819292319)) (lf 136905372803301) (lf 3211577)) (node (node (lf 1843359) (lf 9298275992726942973982) (lf 1843359) (lf 1843359)) (node (lf 1044949476249747592) (lf 7231871351402665394188) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114718383) (lf 3228023)) (node (node (lf 11611234443) (lf 9371909854331165917228) (lf 11611234443) (lf 11611234443)) (node (lf 1108007568553951430) (lf 129752439291926) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023543) (lf 810742501865848876))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 9371900852629469298742) (lf 100617327796375) (lf 100617327796375)) (lf 7315693605) (lf 3547567)) (node (node (lf 10182981059645083369476) (lf 1116992771199516688) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55531042021381) (lf 138555109113976) (lf 55531042021381) (lf 55531042021381)) (lf 7315742795) (lf 3260743)) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 14966907023) (lf 7305649321597894688782) (lf 14966907023) (lf 14966907023)) (lf 132507057856721) (lf 3473791)) (node (node (lf 15906218149) (lf 1116988373153087534) (lf 15906218149) (lf 15906218149)) (node (lf 122060556353738) (lf 107763280150566) (lf 122060556353738) (lf 122060556353738)) (lf 140204444672215) (lf 954858789453594670)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 954862082686713908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843423) (lf 130855037943876) (lf 1843423) (lf 1843423)) (lf 8121147497)) (node (node (lf 9597722763) (lf 1144031966183538774) (lf 9597722763) (lf 9597722763)) (node (lf 1405189058061565992) (lf 1117009263874179136) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 7449927751) (lf 3522845)) (node (node (lf 14429642899) (lf 1080980466318344208) (lf 14429642899) (lf 14429642899)) (node (lf 14430036103) (lf 9076437670186895654920) (lf 14430036103) (lf 14430036103)) (lf 139104396091565) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 9298275998224501112872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430150867) (lf 82473304375316) (lf 14430150867) (lf 14430150867)) (lf 66528305913909) (lf 138546787147792))) (node (node (node (lf 4630683653) (lf 548928) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 139650057355316) (lf 16308953267) (lf 16308953267)) (node (lf 942181) (lf 127557308317776) (lf 942181) (lf 942181)) (lf 139104597409980)) (node (node (lf 17043571204103) (lf 819747494782369808) (lf 17043571204103) (lf 17043571204103)) (node (lf 8389140541) (lf 123158724870216) (lf 8389140541) (lf 8389140541)) (lf 66528037642313) (lf 3326247)) (node (node (lf 156134677839884) (lf 98966650126366) (lf 156134677839884) (lf 156134677839884)) (node (lf 128106595147973) (lf 114358336749576) (lf 128106595147973) (lf 128106595147973)) (lf 132507192090799) (lf 3178861)) (node (node (lf 15637749927) (lf 109962706092076) (lf 15637749927) (lf 15637749927)) (node (lf 1098995421161226388) (lf 7305658333195195957270) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905641205941) (lf 1135014319085289502))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574676) (lf 8855337975369133785142) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925315) (lf 135255500439656) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 1224988445433233416) (lf 900818886352863248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 17114325151) (lf 123159664394326) (lf 17114325151) (lf 17114325151)) (lf 128108474212521) (lf 3506491)) (node (node (lf 319523) (lf 9150359772062875484200) (lf 319523) (lf 319523)) (node (lf 1663115) (lf 9076734909961325903884) (lf 1663115) (lf 1663115)) (lf 62129856946257) (lf 3449251)) (node (node (lf 8633859947400709554314) (lf 9372062976718496792620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1108007568553853078) (lf 91270471270436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 69827109511223) (lf 11544059948))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (node (lf 135801968320663) (lf 9298167919530025418806) (lf 135801968320663) (lf 135801968320663)) (lf 16443580645) (lf 3326217)) (node (node (lf 14295408773) (lf 123151745286160) (lf 14295408773) (lf 14295408773)) (node (lf 117111478853765) (lf 9371954912317672259668) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 3457353)) (node (node (lf 8412526040113757855906) (lf 954855485616947240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1071971074081079438) (lf 91268994875406) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1085498367919587536) (lf 98959536447504)) (node (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 794717) (lf 114360350015526) (lf 794717) (lf 794717)) (lf 136905775308983) (lf 819754099167117364))))) (node (node (node (node (node (lf 155655) (lf 12080144436) (lf 155655) (lf 155655)) (node (lf 1360147563759878158) (lf 9298167915131978907694) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16980386013) (lf 1359910) (lf 16980386013) (lf 16980386013)) (lf 140204310323383)) (node (node (lf 9740061023700435124228) (lf 17046683715) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1107989974220062870) (lf 954873077803057216) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906676901) (lf 3408145)) (node (node (lf 47830836371475) (lf 954873077803057168) (lf 47830836371475) (lf 47830836371475)) (node (lf 1026937276495052932) (lf 9372062998708729348180) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941613) (lf 3424597)) (node (node (lf 88859811120685952419553314) (lf 9298059825442386935848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 62128917192777) (lf 8560181040999756775438) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 286736))) (node (node (node (lf 1335443) (lf 1008906383028650038) (lf 1335443) (lf 1335443)) (node (lf 11678351528) (lf 1144013269854847028) (lf 11678351528) (lf 11678351528)) (node (lf 2089183) (lf 130855172161606) (lf 2089183) (lf 2089183)) (lf 136905708437736)) (node (node (lf 1140957195) (lf 1135043456478969976) (lf 1140957195) (lf 1140957195)) (node (lf 1564861) (lf 1144031961552699456) (lf 1564861) (lf 1564861)) (lf 16577798375) (lf 3490079)) (node (node (lf 14429642887) (lf 1144037459110920208) (lf 14429642887) (lf 14429642887)) (node (lf 40136939708425) (lf 82472499068936) (lf 40136939708425) (lf 40136939708425)) (lf 1135037413930598572) (lf 3490145)) (node (node (lf 57727112241189) (lf 7822230229749414133804) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929188018558074372242) (lf 8781541973183208931348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 112434676557187076642734132) (lf 819744752982736926))) (node (node (node (lf 13221568645) (lf 117653516083264) (lf 13221568645) (lf 13221568645)) (node (lf 3557072917) (lf 9371954894725486215220) (lf 3557072917) (lf 3557072917)) (node (lf 106994141370981130044981282) (lf 134155988795496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 210015244697710)) (node (node (lf 9961448981879765196806) (lf 954857684640038928) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8389107757) (lf 9298113886230101524552) (lf 8389107757) (lf 8389107757)) (lf 108807456308923179341512744) (lf 3457325)) (node (node (lf 157232243326990) (lf 116558836432926) (lf 157232243326990) (lf 157232243326990)) (node (lf 128107132035269) (lf 1114120) (lf 128107132035269) (lf 128107132035269)) (lf 16175194287) (lf 3285391)) (node (node (lf 15637749897) (lf 131952938975276) (lf 15637749897) (lf 15637749897)) (node (lf 12618104422856248672326) (lf 108861718052886) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 134705544077493) (lf 92369916002344))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 3691405351) (lf 123157516910646) (lf 3691405351) (lf 3691405351)) (lf 1876069) (lf 3260675)) (node (node (lf 12013723795) (lf 1135006070465789968) (lf 12013723795) (lf 12013723795)) (node (lf 680003) (lf 131956428636256) (lf 680003) (lf 680003)) (lf 9150666052579048063176) (lf 3506497)) (node (node (lf 1400995) (lf 810740296198815784) (lf 1400995) (lf 1400995)) (node (lf 16040730823) (lf 129751768203276) (lf 16040730823) (lf 16040730823)) (lf 1657386792662171728) (lf 3416479)) (node (node (lf 11068532865973856059428) (lf 819750793988456494) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1558297154291384394) (lf 8781541981979301953572) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 69826975031351) (lf 1135001675037114412)))) (node (node (node (node (lf 1106053) (lf 1008905283517022260) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (node (lf 6510338135) (lf 114362363281476) (lf 6510338135) (lf 6510338135)) (lf 9372063017957968363702)) (node (node (lf 11342520453) (lf 1117009266760155220) (lf 11342520453) (lf 11342520453)) (node (lf 8120623157) (lf 14362001472) (lf 8120623157) (lf 8120623157)) (lf 9003074085041038983332) (lf 3277077)) (node (node (lf 47832447049751) (lf 14362001424) (lf 47832447049751) (lf 47832447049751)) (node (lf 98531217821732469624815622) (lf 9298240000213807661152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727060930605) (lf 3424599)) (node (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 15101206729) (lf 9076734911060837531662) (lf 15101206729) (lf 15101206729)) (lf 16309182643) (lf 116559171977232))) (node (node (node (lf 872488965) (lf 1135007172595253302) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 9150485879449511854132) (lf 1466419) (lf 1466419)) (node (lf 193520556818524) (lf 8781695123058330501190) (lf 193520556818524) (lf 193520556818524)) (lf 16712106216)) (node (node (lf 9887652990688889487364) (lf 1144052852273938499) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564843) (lf 1144037459110920256) (lf 1564843) (lf 1564843)) (lf 16040911047) (lf 3227941)) (node (node (lf 100615985488007) (lf 756691603112132638) (lf 100615985488007) (lf 100615985488007)) (node (lf 57729796874309) (lf 7674593206973476683784) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574823) (lf 3195235)) (node (node (lf 2751766537) (lf 7822239236948668891180) (lf 2751766537) (lf 2751766537)) (node (lf 12544308438262509879316) (lf 114359142055956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664576213) (lf 13087522846))) (node (node (node (lf 13221666949) (lf 136350381572160) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 12214337590) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876163) (lf 1933420) (lf 1876163) (lf 1876163)) (lf 140204310388959)) (node (node (lf 11745222791) (lf 11677319184) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (lf 136904835915977) (lf 3277107)) (node (node (lf 14966579351) (lf 138549069316126) (lf 14966579351) (lf 14966579351)) (node (lf 1044949476249747652) (lf 9076437672385918910476) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114718439) (lf 3482023)) (node (node (lf 7181017131) (lf 8265096202707324796972) (lf 7181017131) (lf 7181017131)) (node (lf 118211661586583) (lf 9076689879462610255894) (lf 118211661586583) (lf 118211661586583)) (lf 9150688575524852891828) (lf 1134999473396146216))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (node (lf 65424633258023) (lf 139650191573046) (lf 65424633258023) (lf 65424633258023)) (lf 7047258149) (lf 3449251)) (node (node (lf 3556941829) (lf 954863182198259728) (lf 3556941829) (lf 3556941829)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (lf 9150666052579047833768) (lf 3195205)) (node (node (lf 88255274414891845003001860) (lf 9150395800859894513704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040730767) (lf 7674521152677973508110) (lf 16040730767) (lf 16040730767)) (lf 132507192107217) (lf 3359103)) (node (node (lf 11611234469) (lf 11677466670) (lf 11611234469) (lf 11611234469)) (node (lf 1827027) (lf 134151425392676) (lf 1827027) (lf 1827027)) (lf 136905775538391) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 1144013272338382900) (lf 1597573) (lf 1597573)) (node (lf 16040452239) (lf 9371765743541136310324) (lf 16040452239) (lf 16040452239)) (node (lf 6376054815) (lf 134153572876356) (lf 6376054815) (lf 6376054815)) (lf 9372058511608756486326)) (node (node (lf 1138699) (lf 1080981571400237142) (lf 1138699) (lf 1138699)) (node (lf 4362510377) (lf 16912449600) (lf 4362510377) (lf 4362510377)) (lf 7047274567) (lf 3391773)) (node (node (lf 10256777044239291965446) (lf 16912449552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13490512007) (lf 76974940848136) (lf 13490512007) (lf 13490512007)) (lf 139104127639725) (lf 3473755)) (node (node (lf 127005875364007) (lf 9298113868637915480104) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429430984) (lf 1163278) (lf 131956429430984) (lf 131956429430984)) (lf 68727329415221) (lf 123156241842192))) (node (node (node (lf 1409392645) (lf 109964249595968) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 15101321425) (lf 134154378182736) (lf 15101321425) (lf 15101321425)) (lf 14020088509751603462204)) (node (node (lf 11543879812) (lf 10603446288) (lf 11543879812) (lf 11543879812)) (node (lf 4362575925) (lf 1144052852273938496) (lf 4362575925) (lf 4362575925)) (lf 15503777959) (lf 3211559)) (node (node (lf 1237129) (lf 8264916051025648255006) (lf 1237129) (lf 1237129)) (node (lf 12101532530700077023300) (lf 107761266884616) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 13503521126143666995246) (lf 3178857)) (node (node (lf 11342766245) (lf 1080958476085624876) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269653364932) (lf 134150351650836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104933028053) (lf 1116979577059827742))) (node (node (node (lf 1006706695) (lf 139648916504640) (lf 1006706695) (lf 1006706695)) (node (lf 134702322458773) (lf 1116992771199598646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 129757942218856) (lf 1892547) (lf 1892547)) (lf 140204243140798)) (node (node (lf 44531361898509) (lf 1135002771930857488) (lf 44531361898509) (lf 44531361898509)) (node (lf 17114325175) (lf 136353669906516) (lf 17114325175) (lf 17114325175)) (lf 132506789388489) (lf 3277113)) (node (node (lf 1835166) (lf 6715389554328785485864) (lf 1835166) (lf 1835166)) (node (lf 1044949476249731208) (lf 107761535320076) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 15772000427) (lf 8855446056262632734764) (lf 15772000427) (lf 15772000427)) (node (lf 999917328870719638) (lf 134150485868566) (lf 999917328870719638) (lf 999917328870719638)) (lf 69827109511283) (lf 819749701120606252))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (node (lf 135801968418983) (lf 8855401025763917086774) (lf 135801968418983) (lf 135801968418983)) (lf 7852564517) (lf 3178761)) (node (node (lf 12147925139) (lf 1135007169977434128) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 139654620758136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7315742763) (lf 3293511)) (node (node (lf 99517145063557) (lf 8264961092519480180776) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040648847) (lf 90169483231246) (lf 16040648847) (lf 16040648847)) (lf 16175177961) (lf 3506559)) (node (node (lf 12684992653) (lf 109962840309806) (lf 12684992653) (lf 12684992653)) (node (lf 1810525) (lf 107763280150566) (lf 1810525) (lf 1810525)) (lf 140204444672183) (lf 1008913530592428078)))) (node (node (node (node (lf 1597575) (lf 12214362166) (lf 1597575) (lf 1597575)) (node (lf 11745468585) (lf 1008905279020466228) (lf 11745468585) (lf 11745468585)) (node (lf 17114603743) (lf 134153572876356) (lf 17114603743) (lf 17114603743)) (lf 8121131113)) (node (node (lf 13624254603) (lf 1135030262339436640) (lf 13624254603) (lf 13624254603)) (node (lf 1405189058732654632) (lf 1135023662652096576) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 7449927719) (lf 3359007)) (node (node (lf 10671546503) (lf 1117009263874179088) (lf 10671546503) (lf 10671546503)) (node (lf 8486466154191170060422) (lf 78074452492296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127590573) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 95669054717996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309199059) (lf 90169885884436) (lf 16309199059) (lf 16309199059)) (lf 68727329300533) (lf 139648916504592))) (node (node (node (lf 4630814725) (lf 1597504) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 8265105214304626065460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 942183) (lf 129756331606096) (lf 942183) (lf 942183)) (lf 139104597278908)) (node (node (lf 25840603766799) (lf 900812289282998288) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074925) (lf 131954818023496) (lf 4094074925) (lf 4094074925)) (lf 66528037642281) (lf 3195179)) (node (node (lf 156136825651220) (lf 100066161770526) (lf 156136825651220) (lf 156136825651220)) (node (lf 110514274869385) (lf 9076734907762302648328) (lf 110514274869385) (lf 110514274869385)) (lf 16175194343) (lf 3244397)) (node (node (lf 128104447402121) (lf 7822320301741961707564) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269653250196) (lf 7674593214670058078230) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905641074869) (lf 1144021518340046878))) (node (node (node (lf 1543626759) (lf 13423370312) (lf 1543626759) (lf 1543626759)) (node (lf 1098977826827436180) (lf 9150485880549023481910) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 130857722298476) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 1225023080250851340) (lf 12080021520) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 21475369020) (lf 131955757547606) (lf 21475369020) (lf 21475369020)) (lf 136905372803273) (lf 3350935)) (node (node (lf 352291) (lf 9371720700947792756776) (lf 352291) (lf 352291)) (node (lf 14027415751) (lf 114358605185036) (lf 14027415751) (lf 14027415751)) (lf 62129856913489) (lf 3187075)) (node (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 91270471270436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528440148023) (lf 11543273516))) (node (node (node (lf 22541129293831) (lf 16912769148) (lf 22541129293831) (lf 22541129293831)) (node (lf 855784546461073558) (lf 9371954895824997842998) (lf 855784546461073558) (lf 855784546461073558)) (lf 15638241477) (lf 3178765)) (node (node (lf 14295670933) (lf 136347495432208) (lf 14295670933) (lf 14295670933)) (node (lf 1026937276696404162) (lf 9150666041026793046100) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906726091) (lf 3162443)) (node (node (lf 8412490009117514285188) (lf 1080956277062369320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1071978771065159822) (lf 107761669537806) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1990771) (lf 98966985670672)) (node (node (lf 25841409253391) (lf 131953073193006) (lf 25841409253391) (lf 25841409253391)) (node (lf 8389369941) (lf 127554489745446) (lf 8389369941) (lf 8389369941)) (lf 140204310421719) (lf 98966985769012))))) (node (node (node (node (node (lf 286727) (lf 954862087988478004) (lf 286727) (lf 286727)) (node (lf 1360147563759845390) (lf 9372062977818008420398) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16980353237) (lf 127554489745446) (lf 16980353237) (lf 16980353237)) (lf 140204310192311)) (node (node (lf 9740205152082650513412) (lf 17047249022) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653868811560468630) (lf 1080973869248479296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443547845) (lf 3457297)) (node (node (lf 47832446984211) (lf 1008916274136809488) (lf 47832446984211) (lf 47832446984211)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (lf 68727060930667) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750363153) (lf 8707754993589701623822) (lf 53331750363153) (lf 53331750363153)) (lf 16443662547) (lf 1335312))) (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 16107552940) (lf 109963242962996) (lf 16107552940) (lf 16107552940)) (node (lf 1826975) (lf 134153707094086) (lf 1826975) (lf 1826975)) (lf 16712122612)) (node (node (lf 1140957189) (lf 1135043458626453624) (lf 1140957189) (lf 1140957189)) (node (lf 1548467) (lf 1080987063388209216) (lf 1548467) (lf 1548467)) (lf 15638257863) (lf 3522847)) (node (node (lf 14429905047) (lf 1135043453861691408) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 90169080578056) (lf 57729796874311) (lf 57729796874311)) (lf 1135039063399366828) (lf 3514795)) (node (node (lf 2751782921) (lf 819749694476828716) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 9002902902068126203924) (lf 1744981) (lf 1744981)) (lf 139104933028083) (lf 89620801388574))) (node (node (node (lf 10000375941) (lf 123156241842240) (lf 10000375941) (lf 10000375941)) (node (lf 7852171301) (lf 9298239976024551850036) (lf 7852171301) (lf 7852171301)) (node (lf 1892581) (lf 135255500439656) (lf 1892581) (lf 1892581)) (lf 210015244697694)) (node (node (lf 10671480971) (lf 1008900880973791248) (lf 10671480971) (lf 10671480971)) (node (lf 1024061) (lf 8855401035659521736776) (lf 1024061) (lf 1024061)) (lf 108807751456828358694338600) (lf 3359023)) (node (node (lf 157236471259158) (lf 117658348077086) (lf 157236471259158) (lf 157236471259158)) (node (lf 114912455598217) (lf 127552476479496) (lf 114912455598217) (lf 114912455598217)) (lf 17114718443) (lf 3309935)) (node (node (lf 1044928033423917192) (lf 136350985551916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12617996332616565440534) (lf 8560181045397803286550) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9298276040563618513108) (lf 11275624488))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 3691307031) (lf 131953610063926) (lf 3691307031) (lf 3691307031)) (lf 7315726437) (lf 3293443)) (node (node (lf 14161207443) (lf 1144013269854748688) (lf 14161207443) (lf 14161207443)) (node (lf 1614019) (lf 136354475212896) (lf 1614019) (lf 1614019)) (lf 9150666052579048063144) (lf 3522881)) (node (node (lf 1466531) (lf 7379508369780556333096) (lf 1466531) (lf 1466531)) (node (lf 14027382927) (lf 81373390077966) (lf 14027382927) (lf 14027382927)) (lf 1657386792662138960) (lf 3441021)) (node (node (lf 11068532857727317475340) (lf 100067235512366) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 113039213253971786519593014) (lf 810743601377476654)))) (node (node (node (node (lf 1138821) (lf 1116991674574110772) (lf 1138821) (lf 1138821)) (node (lf 11745419407) (lf 8264961099116549947444) (lf 11745419407) (lf 11745419407)) (node (lf 8523620447) (lf 127556503011396) (lf 8523620447) (lf 8523620447)) (lf 9372063017957968232630)) (node (node (lf 13490004101) (lf 1135023665269669972) (lf 13490004101) (lf 13490004101)) (node (lf 4362526761) (lf 15033172032) (lf 4362526761) (lf 4362526761)) (lf 1892455) (lf 3211543)) (node (node (lf 10256777031044682629126) (lf 15033171984) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027736550504384708614) (lf 9372081019704308629600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429734148749317144620) (lf 3490135)) (node (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948553) (lf 114358739402766) (lf 16174948553) (lf 16174948553)) (lf 1108019665060905138) (lf 116553870237712))) (node (node (node (lf 1409359877) (lf 1135007169977540662) (lf 1409359877) (lf 1409359877)) (node (lf 3691421747) (lf 9371846808334429126708) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457348688) (lf 127556637229126) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072701)) (node (node (lf 9463480452) (lf 1144052856904466556) (lf 9463480452) (lf 9463480452)) (node (lf 1466539) (lf 1117024657037197376) (lf 1466539) (lf 1466539)) (lf 16040911015) (lf 3260709)) (node (node (lf 118209782210711) (lf 92369580261406) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120437257) (lf 91268592222216) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574767) (lf 3228003)) (node (node (lf 7046766629) (lf 9297978762848117375020) (lf 7046766629) (lf 7046766629)) (node (lf 134704470319301) (lf 127553281785876) (lf 134704470319301) (lf 134704470319301)) (lf 139104664576181) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 138549404860480) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573477) (lf 954863182198341686) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876131) (lf 1949806) (lf 1876131) (lf 1876131)) (lf 140204310388927)) (node (node (lf 11745353871) (lf 954858784151683088) (lf 11745353871) (lf 11745353871)) (node (lf 138551150149804) (lf 117661971955796) (lf 138551150149804) (lf 138551150149804)) (lf 136904835915945) (lf 3309875)) (node (node (lf 12819095695) (lf 139648580960286) (lf 12819095695) (lf 12819095695)) (node (lf 936859236700815496) (lf 78074720927756) (lf 936859236700815496) (lf 936859236700815496)) (lf 140203773452463) (lf 3195253)) (node (node (lf 90068884478223274941366282) (lf 8855392013067104190508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804653068487) (lf 114359276273686) (lf 135804653068487) (lf 135804653068487)) (lf 9298262528114529304756) (lf 1135014319756378152))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258007) (lf 8855392018564662329398) (lf 65424633258007) (lf 65424633258007)) (lf 7852630117) (lf 3482023)) (node (node (lf 5704425477) (lf 1008906378532012048) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (lf 9150666052578913616040) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 9297969753449839362088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040681671) (lf 82472901722126) (lf 16040681671) (lf 16040681671)) (lf 16175194349) (lf 3383707)) (node (node (lf 11611234445) (lf 963865983540789294) (lf 11611234445) (lf 11611234445)) (node (lf 1827019) (lf 1343524) (lf 1827019) (lf 1827019)) (lf 136905775538359) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 100066497396790) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 900818886352961588) (lf 96218744414351) (lf 96218744414351)) (node (lf 8523603999) (lf 135253084520516) (lf 8523603999) (lf 8523603999)) (lf 2039929)) (node (node (lf 1006739467) (lf 1117010366271782998) (lf 1006739467) (lf 1006739467)) (node (lf 8120705077) (lf 17046683712) (lf 8120705077) (lf 8120705077)) (lf 7047274535) (lf 3473693)) (node (node (lf 10671546515) (lf 17046683664) (lf 10671546515) (lf 10671546515)) (node (lf 127008023060679) (lf 9076428662987640897544) (lf 127008023060679) (lf 127008023060679)) (lf 139104396091621) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 8265105207707556298792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 127552879132686) (lf 1728595) (lf 1728595)) (lf 68727597867093) (lf 131952334995472))) (node (node (node (lf 2483134469) (lf 524323) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 136351522422836) (lf 16308936883) (lf 16308936883)) (node (lf 15101305041) (lf 135253889826896) (lf 15101305041) (lf 15101305041)) (lf 139104664527069)) (node (node (lf 1171471) (lf 1116979577059786768) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (lf 9076870068535266164902) (lf 3260711)) (node (node (lf 1220745) (lf 9150359766565317345310) (lf 1220745) (lf 1220745)) (node (lf 12101424440460528091144) (lf 108860778528776) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 140203907735787) (lf 3211625)) (node (node (lf 92919941079177) (lf 1116987273641459756) (lf 92919941079177) (lf 92919941079177)) (node (lf 990909030104334484) (lf 7305649325995941199894) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104933028021) (lf 1116982328389730334))) (node (node (node (lf 1543577607) (lf 139646432993344) (lf 1543577607) (lf 1543577607)) (node (lf 846776247694688404) (lf 1135007169977516086) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892515) (lf 130857453863016) (lf 1892515) (lf 1892515)) (lf 140203706269886)) (node (node (lf 44531361898505) (lf 819754091852234768) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819226783) (lf 138552693194836) (lf 12819226783) (lf 12819226783)) (lf 136904835899593) (lf 3359035)) (node (node (lf 1335331) (lf 774711499179786280) (lf 1335331) (lf 1335331)) (node (lf 1486246156182241290) (lf 108861046964236) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 1974385) (lf 3277175)) (node (node (lf 11745452171) (lf 9298167914032467279916) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951382) (lf 135249997512726) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 69827109511271) (lf 94568939257900))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (node (lf 105015642742935) (lf 8855446061760190873654) (lf 105015642742935) (lf 105015642742935)) (lf 6778560549) (lf 3211529)) (node (node (lf 14295408787) (lf 524304) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565910645915652) (lf 139654889193596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960523) (lf 3342663)) (node (node (lf 99517413499013) (lf 8855256902879259574312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1071978771065159878) (lf 7305658328797149446158) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16175177937) (lf 3539327)) (node (node (lf 15906349229) (lf 116559910174766) (lf 15906349229) (lf 15906349229)) (node (lf 6510321749) (lf 108862791794726) (lf 6510321749) (lf 6510321749)) (lf 136905775440087) (lf 1135002774548742190)))) (node (node (node (node (lf 1204363) (lf 954863187500105782) (lf 1204363) (lf 1204363)) (node (lf 16174669997) (lf 1080962874132135988) (lf 16174669997) (lf 16174669997)) (node (lf 1827031) (lf 135253084520516) (lf 1827031) (lf 1827031)) (lf 1693419988264583272)) (node (node (lf 11476787339) (lf 1117024659922944112) (lf 11476787339) (lf 11476787339)) (node (lf 499755) (lf 1144030862041055296) (lf 499755) (lf 499755)) (lf 7986798631) (lf 3408159)) (node (node (lf 12282224791) (lf 1135023662652096528) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 81372987424776) (lf 1646665) (lf 1646665)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 1384489) (lf 8264925065921484406828) (lf 1384489) (lf 1384489)) (node (lf 14295916691) (lf 91269397528596) (lf 14295916691) (lf 14295916691)) (lf 68727329169461) (lf 756694358199435294))) (node (node (node (lf 9463472261) (lf 116559171977280) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 843843) (lf 130855843250256) (lf 843843) (lf 843843)) (lf 139104060407996)) (node (node (lf 25840603750411) (lf 11274616848) (lf 25840603750411) (lf 25840603750411)) (node (lf 499765) (lf 136352864600136) (lf 499765) (lf 499765)) (lf 62129453998121) (lf 3309867)) (node (node (lf 156136825651212) (lf 10603724830) (lf 156136825651212) (lf 156136825651212)) (node (lf 128107132035271) (lf 114358336749576) (lf 128107132035271) (lf 128107132035271)) (lf 132507192058031) (lf 3309933)) (node (node (lf 11342749833) (lf 116559775957036) (lf 11342749833) (lf 11342749833)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 139104664461525) (lf 774711505823563816))) (node (node (node (lf 2617368583) (lf 963880284506996808) (lf 2617368583) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 9298059833138968330294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990851) (lf 135256305746036) (lf 1990851) (lf 1990851)) (lf 3195139)) (node (node (lf 1225023080250851336) (lf 954862082686615568) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 565315) (lf 136353804124246) (lf 565315) (lf 565315)) (lf 136905372803241) (lf 3375425)) (node (node (lf 417827) (lf 783718698434543656) (lf 417827) (lf 417827)) (node (lf 16040730827) (lf 127552744914956) (lf 16040730827) (lf 16040730827)) (lf 62129722695761) (lf 3219847)) (node (node (lf 59926403964941) (lf 98967723868206) (lf 59926403964941) (lf 59926403964941)) (node (lf 778333) (lf 107763145932836) (lf 778333) (lf 778333)) (lf 69826975260759) (lf 963864889196724268))) (node (node (node (lf 40133315338247) (lf 16912449603) (lf 40133315338247) (lf 40133315338247)) (node (lf 1107989974220161190) (lf 9150666024534118629430) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15638241445) (lf 3162383)) (node (node (lf 954862087049461892) (lf 138546787123216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 954873085387358340) (lf 9298239993616737894484) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040943819) (lf 3244363)) (node (node (lf 8412526037914533249156) (lf 109962437656616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1071978771065127054) (lf 8560172033800502018062) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7986913395) (lf 100066497314832)) (node (node (lf 61026049777679) (lf 136351119769646) (lf 61026049777679) (lf 61026049777679)) (node (lf 761941) (lf 129753513033766) (lf 761941) (lf 761941)) (lf 140204310421687) (lf 98960543318068))))))
set_option maxRecDepth 524288 in
private def p21877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x600080570012016c5e2407f85aa194a004c00101b2015c5e78b6f0003036402d80091842002402c805b00022fe203ec3af07620fca029c42b02a900060048b83001201f403f805b00a6052c04f8b6d041e03441b6836106d6007c099813104f609dc1398053000e0004614861b1845001e0b184a903760662000c00700020ac46698b77036a07c46188c2d17ca26a45d241f198521aac61741b5836a07c411246ab893218ac003800119ae2f9c23684c70e6e1984355816d047e091c1228ba71742121c2c383af0b992dde2bc81bb04512db6004807d00fe016c107836d02c6049c6128cda813f027c10b80d096d711ec27340098012036402c8bfb00122e4a177c2e9067e129c18e4209846609fa028c2bb05b90026104827b00a2002406c807d00aa04cc5c584b502c6014c1078199037606d417749a989262f2a177c2ef0dab30cc30d8c3685df001c0008bab17d230cc122846d053605b4106ccd90da5082602880d900aa014c667849080a312d402a805306ce0144104849105d2014c093831d06722df2104c053041212d41748127023e331c18e4209896a014c0b1819b043a002403f80a300f632f405589a880a30d9c25a816305d2014c36a831d06ba0e3c1048491033206d417780a300f6014c099811900a200a405081d3044d082625a805305d21b5418e838f06ba0d9c5bb8273031a0bbc051807b00a604cc08c820902c60284106802900a207c411546d58146014c36a812709211b5618881271991123e3a286d48013098c06c807d00fe015c02c805b00aa014c003800100122db45e18b6b1776083c0b1819d032e111c228848f096612a40da8bcd178e2edc236861b098e1cdc33086ab02d607740f08cdd17912db6131805700b201540298b6f177a2db42484b6f80ae01545b7400981b2016c5bf800918412dce173830480132dfc02c805b17ee2dfc004826300fa01fc02d805500a6001c0008163199a06740cb844708a2123c25984a919b62e245c281b516e611b430d84c70e6e1984355816b03ba07845c38cdd8aee148266dc16300a60674259814b01a20dac007801f02620f4c1cd8c0908aa111c1824ccd96fe3332669c3f3086e05525bfc26301b2016402a805316fe12445fd826319a52dfe02c80d916fe2e4c5fd4cd588fa0bf2668c48305f9331624183049727016402a8cd096ff036402a8ccf04c6014c0b184b503360ba40048055041e08840dd8b9316fe0ce4665831d079b0d741b183cd07e52e4e25a805305d201ec02a80a304c6083c65e831d07a2331430d8b92998b028c25a826300a601ec65e82e9063a0f446624cbd86ba083c09982e9071a0ce465e811702a933160b184b5033606ec10e862b18c92f2e2368245098e05b466c873696d3122c02783008ddf1c6c3774009998a098c00480d900b6308406c805900a612445fd4009998a098c03e807f00ae016402d805319aa2da45dd8163033a12cc25784a9179a2f2c0048bc696d3098c6628cd500ae016402a805309220d9c5b44cd580fa01fc02c805b00a633545c1814b01a200841b68bf9184b014c0ce84b30952308c66b8c2499b31d7c3554cd79852002630d80089707016c02a8b8299ab016402a805319a71244668c36716f1331613180d900ae016402d805516ee2db46628b6f86ce2dba5bbcb7701b2016402a8bfb199f083c5c54b7781462ddc6648ccd00b2016c5fc4ccd80b601541078b82999304cc177805900aa01ec029835d06ce33245bc4ccb886e0e52664c2e902c6082425a819b063a06d408d8051014200a25bbc13305de028c02c805b00aa01ec0298cc7019e045c6648b7706a13326177805900aa01ec02982e906ba2de465ec163041232f405081b500a200a2106c20d04120ac2663c38d02a933165b5820f17752dde6628b7696db2db41078bbc998b06ec65ec1631979162612784890b12173a65ec19b095212d41a8469d997a1a72661c19d095e12cc32c4cc18966066a65fc163033932f63b7871c997703dc07d8028997332ac2174cb7884a154c32b449182c612d40ce400989220022346c7450d191cf63aa873c996b16142e34cb3880a0b2c31f4cb1896a066a657c71d0e131dbc3844cad8d2a1c7a361c7650d8532ae63f871e8e1f1c9c387470d8cda1c32004c009000211ac17a84c70ddb1bb43af873698e31114638873a8e93166416086308acb1d242b24ca9894a1392277c4470c1913b6276844709dd1db633887688e9712ac30647498eda1dbc3a4466f8cde1d2a64ac2c31929329e6398760994b31fc64fc2bf193d328e157821a994305940b382b0993f10042cc863081bb19bc34380dc993b1b8434ac7650d29326e17582ed07e532661cc83c8992f03ac2c883b8992b10042868632992708cc648c1d105920ac2647c4010279323663f86e0991705c41144c89880218c2643c48706051cae35486e78eba1aca339c6730dcd197632e872b088932163b986c98e9a1b22363c76f0d8d320e1cd83b8990305d40e34c7f8eca1d8a63ec2dd18f7052463cc6df18ef1dbc34e4c758eea1a9639386a498e71dbc3b64c718eba1caa637c2dd18db1db43b786de98d70ae416e80ab0d331b9409f86718ce21a62634c0ab18cf04fc06e86858d2a1d943424c65938e02ac4894c6387f60ae409e44338822051a218c43307be10c2630c35906ed) (ReplayFast.packedGroup 6 0x13a2697c48b02f934b620f83d2997f01b41a180928d1b1a3435744af892e06ac0c34219843212bc65f473184321cc2695c2d3050134a621686db0e3d349e11982569a4b12cc0cc4d2384762e220cec1d908c503161f683f106f9030e0ce8d1e8007031400180c287670ecc5b94d2188a2147a68fc42702a1347616a82b09a37101431c46b98e3633d20c5c6b90315346634a8c6299db01846764d1788060eda68ac42705a60542340c6810181344e0dc80928617099c1854d1186fa027604e80ae9a1f06f40358092998708e407446818d02198a399c1b900d61cca634c09704e530961d98bf88edf01b4022831d088e0c023b2c06d0e491d7e23e83008ebb10a40a8475b895a0c72185c30b186232da3abc62d0b0a18aa3aac48306011d361f683f106f11d161ad80288e670844398c4af03311c6e1f3871a8e5f1a3400546d78dae14d2393c4b506391c96253831c8e370fac1bc471987f610b2073cc9b01cd1c5e1618c688e2b058c66146e985ce30920b7c15902dd05b60ac816c85ef0b7c17b418b82b6062a186c2e10619061e0ad8186830b056c0c2430f85c20c3a353c6e90d4d1a6e374869a8d131ba434446fd8e4e1bf236ec7270e49199636e86648cd31b74334467b8dba19ea366c71b0d99199e38d86668deb1c6c37a46838e361a0a37dc74d0df51a1e3a686868df31d6c37c46db8eca1b6a360c7650d811bfe3b786fe8d7f1d1435f47138e8a1d5a36cc7550db11af63af86bc8d9f1d74367465b8eba196a222c73308891c4639884448e071cbc22243e58e320f92380c71507c91bfe38883e48dfb1c5c1f246db8e260f921abc70306ad1b6637f83568d9f1bf41ab46cd8e020d5a151c6db05451b0636c82a284631b3c11846bf8d9a08c20e7c6bf039d1af635e81ce8ccb1b040e7400b8cca002a331c6630015196e32d800a8ccf199c00546698cd2002a65bc065196d0a161748284833b058c0ce416b88e605aa185c065061511b60d7846c86d70b9c1b54cd185ce3342662c2e7198933561738cd483b705940ed419982c606620bfc16102fd05ee0b0817a82fb05840be419782c6065a17fc2e705fd0c76174831c847b059c11e43a585da0e92644c2c719110c06173830085fb0b9c17e4cc180ea3302004c42500112f2e2588bca99c701c4671473785aa1cda248c07909212da61738b689a1b0e6c1e94d0b822e00a2684c5850c29341e03581630372083c0cc4d0587d60df2681c4fb0a3d34061148c910455324e1688c928d771b7435d4ced835233b267fc4fb18c107d60d481f49983058c13d8cc081cf161c1f980e7074933f60ad81ff030d06260ad818899db056c24b8cec99f70b2c1584b9380ea058c13d8b928cff0324014467589fa0fca1e7c6750cfd00262a9800887970f3c1e54cf98d76111436e873286e70dcc1f94bcb85d201dc1e8831c970b01845e541f1881e07c21bfc2e708fa0114180437b86f60fbc1bf474384d21acc5c246d78eaa1d0a348c76f0dae0a8a33cc6910e8a19e267bc2c904bd33d620d843899e716143054bc382c62f0a1dec5fb05050eee1dd83e9077933c62fd83d886070b9c1814cef87e20fbc1e945e984d617a2676c267031133ae1f883d299d30b9c024830083df07bc0594b8582b62e12673c4f10a1d3396071811299c7083c0034c3198621bd2670c057010d0f2e1e583f299bf107c1f943db8d221d141ed4047808e02ba66ec5eb08c5336e21286588e5b1d7c39684448337058c0cd4cd7894e0cec669c47d09d5333e0ad8059170b127c5c24ccd89f61482617cc2f0a3d332634a869e998f07641584cbd82b6127c1388188996f056c25081889963098c1df8610990f013409c41f584ce187412486b3179907be0fa81ef056130c638d86b8985f11642e3430985c20c221edc2e10de60c221ecc3d907da0f6a616c39b07ad30962c2848708c52f965f2811297f30b9c6434be584c21bca142c4b100da0c72141c28305560a12236c15908d92f360ad8bcc8d031d543404bcd892e01840c44bcb82b6038c133818902261adc130c7450d21097613082a704b92f2663a8146978f107c18883d2978701e46584bbd8242108c1eb45d1884a150432845cb85b232da293c5d10896172a291c5270892148a362c74d0d892ede2cc859b1539067616982d703392eae168827c974b2e946194ba7888e11242aa416b82b200dc0f0816a974b187461a46138b0a1732307c60f08a6184a5d0c163172712cc0ce430585ce100c182409b813602ba5c4c39d0b1d1d3e3af874e970f05940e98028970b09a40c44b838036118a185c4a105c20c2a5bfc6af0ea31d143a84b7d84660ac23b3c41b06f11d8e3b188e50b2e237a3b1c5990b36247a39ac6e70e6919d63ae86748e0b0eac3b3875b0e091d6625184e68cd71d8c335871f085919b6336875885eb0b7c17a46f18eba1bc25bbc15902d5161e2c383f288db0914236803902d91ace14d86b30eba1b425b7c5c30c792db6090842302a102d621482db0cad02ce059800f016926a633b842c8e6f108430386548e1b16fc2d684628d571034350c42f0cef0b7439287270dc9198620385b50c81197e1e4870d0d41194e1ac84250a8e195c1568502876318f431f85850902118a1b5c04d05fd09de33b82738016198432f41f1885e06d6324809f98e61c72004c2d90cb1)) (q (ReplayFast.packedGroup 6 0x86610c871500ea0542737cc95133d39b66c686289c7308cc6b24c8d991a113422784491c7132361138c8d1cd7138c1144c8d8c5a16ac315864f0c9a3232645cc8b04b9323625582c919420aec2c8854708c6326c02883f5191939a62e58aea9ccf0abc154819c9ccb0abc15482589cc708dc2c74e618a0a397e15d84011cbb18cc72dce330ed5396616c8e3d03a2033c697821d1982086a71cc5bb1c71395e1ac85029cab10a409981509ca71504728c0b502a938ee3028e3a9c9f0fc41bb419d994206741584e4d846e0ac2725c0bd0291392622584470c21391e70e825e9c8b1cf43564e43856232840ea84629b8b0bac6e24e4180922dca71fc4250ca138f621482db0cb1153e2a784629c7717fc2314e398c5a189c26b8cdc9c6f32240758591077538d620a81489c6719cc16e4e3185a60ac2717c1d50a0538b60868e2b882a051a714c0fd0775389e16e86e11c4b1a547104e2393b238862008ccc9c3f08cc08f8280992b3254200876d1999387615781f8849b09340fc4e1b81d6323a70cc1f903a208a20f3c16903cd17e62f785f908c514e629c853d08c534ae1198d2a9c2f107c1be4e01871e15ea29fc31107b114ee29d853f08c534ce20d8e00836f06dc6994c99881a326252ec2d514b935a61648d689a8711f46a144af80b212ba118c15f04611afe0af86be839f05740e7466582ba199235ec15d0d791b6617186d886af0b8c1ab46cd85c61b32367c2e30d9d381e20b86469bef0b2c6fb4df1858e37c26f7c4251bdd37860368de09a9f01946a74d8987fa3622697c4271c0d0ece24383b28e4f013c697437f86920dfa03cc0790e4d385663b8c73082e191c0a385d302020f5a709c67300a1359616384010d2a31fc09e8d651911384616580fd0b86096a707c18d1755354e2098d529c1b107416a86549c170ffc6664e09882e31dc639814704d6191a703c2d7019e0542702c40f0859380e20687188a87150c05a4d15825e345232fc65f028d09b6639864504da1a42590c1491642037a700c3911bff0df41f584388e5f025c01a872e9bfb10b404fc09f0c8d37ee21482db0ca937e608f82d304f937de2db863a9beb150405a4df3857635626f8c401027d37be2a685f10ca137b609f869b0ed618ca6f5c5f30c4d37a61c884389bcf01c45d04de58a8e118a66ec5f119b91d7616d875c9bc7072c15182650401344e0358d1282fb010c0df817c9bc30d046ea43b3809a0eca6efc4b3033537761a1837e9a6701ac2598d32985f12046174ddb8b6a18f2037c06f026111de01e847716ed2e0e00e8b828eab0d143aa4dd986721d5265cccb90c6507ce228852082fb07cc0be468d88ea092c3464dd788fe15e40e084e89bab00fc0494dd3917e02ac4ac4dd1882e05226e7c401058e18ca33ec0790cf9373636286e28e5f1cbc0794dcb8be60f4a6e4c4a1061d371e2508b849b8b0ba41bb4dc390e6118a6e0c5a70b1d358620b8d609b7f2f2c09c456d890615b26dec2e705d20d426ddc4fb0cad1496228852483d710440f54b6f880e0b2c5b74db9890612041da44ff89fe0fca6dbc5170a22118a6dac5af0b82118a6d9c40f1aa2027c2164db187f63332656c3fb199a32b4216469d87f63334656842e8d131a2439441eb82921a7421641e783d60a7c0f34ccd858602ac09f456d8ada33326d7c5f3084219526d6c5f30ba136ae039831c9b4b06341414d998a86369252ec6071b3128b652e8a2d0522282a52ec297051229726d4c2d50c21187e25c861e9b4f10746d2c2d90cad368e63686469b431b1c10040e9874603a26cfc3e907ad367603881969b372f2c393827e9b33049c1404d97882e19226cac35b014105f6242817c9acb03ac6b24d938a5e19126a8c40f1aa136462db863c8327064c5d545138a32144c2314d8f882635aa6c6c5911911362e3b58d569b130b042cf86309b0f05c411a82569ae31014166841d05aa18fc32a86570a2a35c25ddc4150bb22eec6ab4d75859a35d26c2c17104ad360e29786489b0308cc12d4c8d991a18c26bfc5d302020a0a6bec4171aa135ee64686329af30b346bbc4050c7935d62028d629ae7121c1804d7189560ec26b7c39f01d135b634d87069ad7176432344bd897a15a26b4c17104b1359e1cd83d49acb164412d45658a5e15926b1c51b0c7d15962b286489ac3191c63a81489613176c2f28b089abf1dc463f87489abb0e6c1da4d5b814605026acc3fd0b2e18c26abc5971911355665386309aa717943234d518bb6191a5ddcca70c8d1c3e387877496570ee41da804d0ea92c8e08085d3050105ee23f817a96431a1c351405b80b62c8c032806316412c8e02d8b2b00c22c8a02dc05700b2016c5dd476586861d92106cd45048e08326a7c4a1030d33ee2e685c7046633ea10cc0710431353620e86548e6301c43984d478dbe0b72245c48b1a8d34ce245804f1a65352e02482fe9a93122c0278b729a8f013c181468d8d1a05b2257c1ff095d309623e834519d10dce0268c2486e30dc41b94d45848e11d40b64d438af20d142744d4181fa096a69fc4a709d134f61198280841b083414d468d8d1a03ca376c0490ebd19f625a8198815b196c33e80ac85eb0bd437684c49a77018413381889a7308cc16882809a6f0f9c1eb4d35823603a266fc39b19bd34ce0cd819902fe324c0be4d318af2) (q (ReplayFast.packedGroup 6 0x1dd252ec23314b909de13b80869cff39fc710476b8d361daa4e6c38f13993bae240847b0af53b1e2518ec69dd317741cc865f882a197a771c5471dc51a1634280e09d130ae4744419397860e02091c12303253b9e6fd80b5085212ac74d4ee5884a195c32a85471c753b8e2a68db49dc30b242e0851d0c7536362e981011b193ae62528eb90c19377e1ec806b1bbd3b7e2948d969dbb17646b04edb81d63b661638c8e9cc70e842f685ab1cc53b5e2898ed59cae118a5e4c4171792365a769c0cf04353b46119827c9bdb0b1c2008dec8ed71dac31a4ecf9ce2347a766c3e707d60e02765c5c704b13b263ac84e71d8f129432c4eb782023ada762c3111d87107c1bb47f5883e1fd2760c47908f6391a75fc4b300e206626c5c2c7191e1a6c6c5406780ce024c00780d09d7b12ec2b340db9be21a1406d4de5884a37bc6f286569d7710546a9810d17913ae622584e69d6f03ac09c4745884e39c40a8837d023a1d120edc1db151d3ab625c8eac9d6b028c6e14eb380d634920cdc06b0335131e18f84c69d6314bc7378c751b2d3abe2fa8dfa9d5b14142b44eab8826360a754c2d71921079e20f82d50c0e079a753c74d07a9086621482db04313a7e37080509c9f0abc12f4935857618c20f3c5410cb1076e0ed893505720b74370869503cd076e72781db19260ae416e86df18e629946a98e5115b5393e49a8e4f0b6e3a9c0b88e9f04b93a9e49a8e4f04523a8e28d8df69c9f393c74fc0fd01d60ae424283ff15a139d634a813c9cab04cc6974e4f9d46324c49a82cb1d4608cc12b817104b617042d78e9e8bff16f42ff4e118b7a03f412e4dc38592387412b4dbb80f604e24ecc281023e05524e6c4dd06a51216734813c83b72bac49a82cb03b616dc6fb863d07ce2734729848501ea03e40aa80b505b6395427d8ca11ce21134290448584ba096c24282ab1b7614824e6c93503b60b2c6fb851d0a2a055405a8dfb05b612ac2f58ca11b8524d649a8ae892a3076472b47f59c9e0f5210bc3590a8e140a101c311069d076e49a8ea303b62734575823305960554168811f1bf20ac410b875c83b73a8c11989511c22080c4ec82330596076c0aa45018d3e3a020edc2d5023e02d4158875d0a02076a101cea312a22bac0aa82b905aa0b2c119811f1bf202d46fd842919420ac43ae8181096614a428081c90e623a6c0b88d6907ea095c6da80eb0fea04f473a820293af105463e49519d4608cc49a8b0f140a0b5452e82b9160e275c16e82c90dbe0ac463b86c70392254274dcc9b076127362e58b0e8e2b05d412e41e78572273434a87150d860b2c74d89c30b8602ac0f349cd81d603f409e813b07fe02ac4e64ea5814607e238ac4071d35079e320825d0a0a079a10cc715043238f2751cae705222992750c2ad03f13a362a08e8c95f706346fc49d993b22bec1ff8c6a93af2c3c50289d714ba072c58382dd0dbe31dc36389519d02254408f8df90eba060405b82009d3f055408f8df905a60ac414084b303aa2e0c0cc4e9d81f2095a74dcad11c16270a744c3ff027d39f612f8b69077539662e986269ca327540aa4e2389c618b249ac9351cf93686188837a9b1b2f247034b239c0e2c8c0a34c8b9bf205524ccc0fd046a3a224cbc6e105b925d609a875d02a924d649a8e73126a08744cc893502aa0aec4ba828f14c925d616b82dd0dbe31cc4ba8d53132e033c5b649d5824234ba4ccc93513aa39cc53e821d133127560aa8935133f154c72c4935926a089c645893593aa363472882bb1c460b743708695133e0aec16e86df18ee39bc3708695126a0aec16e86df18e608cc1698df9023e060414085d30c8e102c0a880b71b41388e02886e10d2a388a728ce511b193a660ea82b09d2f0b240bc85bb04b139be20b8e4a9b1b363473e426d84da080a70dce090ec1342e08e8d0a93330a3c4cc4d8d84462994147898693ab394c15d82dd0dc21a5474b89d51cde386c15d8e5305ba1b8463f8e970d2a363412e816913aa1b0c4e1850d039607926b2c2bb1ac93a5e7298c8b8576322c0758e959cd2323a645c2bb05ba1b8463f8d8d19153a4e09b825c9d2316ec269862c9d1f05e42dd825c9d1b109432b4da19b42270a06ec0dd0d453a2e26f8224926b388449a499f9c42267a744c1171add39c60658e708cff31e40a340cd819a19fa743c2570b2203ac742c401058e39fc09e4e8382ee03e412e4e25817a10540a48e250d3d3a0605e8e349cff1db464446c58d8a1a5a128c2511ca62baa0edc0c703b539f671389c29cf716443184519859214640bc81f89ca308cc15d8e509acb0b746b286e09b4301440e58da10dbd39e62e3825a9ceb1b1c3494e278576389a739cc8d02a939a664e82dc991b047c697464d98f20b722ffc25d0e4e0eea128c2bb14662bac7348c8d04a2109416e86570dc20aac1528d6484a339cc2ff82270c9e193425582bb05ba1b8463f82c9194208a412882b11ad207542c28e7484a308a40b884ab05760b743708695046e184404882511c360972128c251027239de09081548bff39cc326864f0bfe089c11984ab05760b2465082b103aa08a46b48e5b1ceb164431883f507fa326c23185c515a139ce6fd81549ca30b7437082c91ac932365758c8d1ca139c606380288e2b2e4c38a80710eb9275671089d4991b2bac5198e691919) (ReplayFast.packedGroup 6 0x3c8e206842c97b7052c09c4b2f81f23c8a593c387117d06ae79281ab034a06c459741ab964e06ac5ed4f2597d62d040d18bfc9e4703d47384f17859201240268e469e2b0ae409f4f1398d626ea787c0f501f20332784c12107a93bde1cd8cdf06ba0f52773c38715813abe0b081671d5d3b2e1f583769d7b164472dc2bb1cb624d2757c461089e3b2a755ccc506a939ee1f883809cf3096c2c2814d1cf1363636e84309a8f10341e245a99e0e332471645a58b521692684c407084a194c31c863f0e1a0a942a686569a0b101c78b4cfb86320f7267cc4070e1a18f2653cca70c65323e11782bc97070a8c5c1846297330e2461c4b5d81a62d72037c39506f5006600c806e96cb2d940698b98813700fc04d4019803e00640684b839706008c0684b0f8a3a16cc31d423d8b1608f2583c40707692bae08c8f148ed716f46a0400782aa001c3b58c8d000e08a253dc31907b1294620b8a43817a2c82003c19f000d158624b849d0ac1290636f8ef8830b056c67c8184947f39ec3134a2b856a0b7250ec5ed07420f4a507c5ed0bee144a4fdc3a307e50af60e582bd0d81261e168818d082e383c6c6827e8c870b342d3863c81cb0b341584007800e172c4c380e502a90946782869e84833c2464740e581ca0a9400384290cae14a412082cd0566190c0ed822313f628745218a3f04a20b7451586e10dc60e2463f866f0ace322425c84bb0b2218b452049fb81ca090416682b313f62a3c16e8a0f0dc127ee12080e5059a27ea522c2b91cd1283e1448f0514f50396072815488bf121c67d42a38042006c06840e583b628cc00380e503b62a3c1518a0f057e376c52242a39d5e0a5c57342a185b63284575863e83930a841168ef7040105ce2f98c2c81cb05540ed8a3315d22c1c003824103b6283c15f81db01ca072422f86950ce21b840b9822f0545117e15f8c8f151e0b7436f86e10d2231fc789417380a22942072cdfb0bd6086416d8ca10562117c11e80e50eba02dc6f2817309b2071c03d80db0c5a028c24081f8960f001c12082230c86076c4fd8a43143a28fc163825105ba28ac37183890cde2c1a586c11f05052c1e05a8eaf0a523af45204a05940a0a0a4fdc0071d5e27ea575c5151dcd2aa621284631c76153432c4a798c0e30b22c6c58d074608f2003c007130d283e53c8a1d1e4a283a53ccaa91e4a29e2554caa9051a2942568c3e71a09001e003821d04812a9e3158d090c5918d64f8864888bf117c013823c822b0ae416e4007800e0552088c5050b2218d2003c987000e3c8a002c115000a04420a8c31106a5001e5758aa7000e076c51982d3057e2a3c16e86df0dc231cc34a8f0715ce2b446c7842715b605440978aad880e0e6c1b883d4954f001c0ed8a3313f72a3c15c82dd0dc231fc5738c9f15d1001e4fd8aeb151e090400382cd1bb6076c5534a778d2a3c1a003ca8f000e090411181db05720b7436f86e118e631fc53b8a43147e322429785911cb2191253bc2b905ba1b8463f86df18e60a2453d8a771912174c787476d9e0e1db46c44aab85ba327478340078482001c16681db1bb62a3c553ca33056a291616e86e10d2a3c1c5684a3d823e347a502c0b71e4d27c6782877093c30db468f42078bf618aa003c1db000e2c3c5228e9f1559001e0ed8007140a278474f89f0800f047c120822305a6076c0038a43143a28fc028852f0dbe347c63986c7016e3aac1038a3d03020ef2003c24104462a9c16982bf000e2aac5838d46800f14bc08f82d31e0a1dc432285d31a3e0a0c06580070c552a9e5868aa71d3f3c1474f4ddb880e376a057c03f015d3ca611c82809e27090c6444b078d8e31cc5868b070a5e054409780b71e263c9e0c08206960f2c347558b069e4b0a241488a4094f30a5c53c4f1d98ee31cc6e88d97016e3c72120c2411e472a3c0ed8a3305122992636cc6d05b93c8678e864a9e3f16d431342418482055278ec5290435090664682409e3716143064f198b6618e2120c24113853a2e1c185051d15090612089fa9afb16d43164241848235f278bc5b50c71090654781cb04821b8477c424181560b0c34a86c30d8204ec0f1c24103c53c161638f049e2b08e4707417f88fe05fa5c4c23b0b522e22789c283077a174c58384130c953c462fd8127077a19f41ec4ca5994a1a7a787c5910c4d3c3623e83ba9e1711ec2e74f09849632222dcc5b90c591dae3b589869e0f0afc1ff80f102791dae0ed876a9b27111c2e44d7d83b628ca6afc017001a02ba53ec4011abe35f253bca771b2629f2782c69518fe323c1248c888ed71dac507829514a11dae145828f143916962dc84628b431004163876b1be1153e0108013015d10ee2d2843b0b41079615b81e48a9315242a74e9d89be18b20bac1751d393c0e20b81468327064c10d4f0183522cc277fc47f08f6097277ec3111d4f107c753445988b211443084efb83ae3652776c35919bd15467768648825b152c2a88462825304b4094802895f708cc57d426f882e381c13781469df30adc16e4ef7830209f277ace7b04b921ce4378873005131b66368d529647105c63b8c731645053612b848904b5039e0a680e69de7018c1874e31846638c2362cc731c0d07a636281e884db1b1c136471581f21c52778c4dd0c593a2e745857a82a3108c09781509ddf12cc3064eed8ce2)))) (q (q (ReplayFast.packedGroup 6 0x660c9801902db06ec6024019803205b42a581c5032505b63108c5102da064c0e08bee82db0c7c5e58bd904ce064c0cf81410c2e091c23a816d06060e9c14d86d30da21d3c373816e82db00ac1064059809a00de022813880330c7c01b80191bba0c7c5e58c86806f050418040198326071400c86170c4205040c9819f09be06ec6028c5105ce0c7c2528cd506022da41d3802b009a2fbc1068d450f863d6c23a82630d521abc37387510b4610f42be8f3700b2061c0fd839508363dcc30a8547016a3cd41c040198c42314430b81410326137c0dd8c25033e0c7c2528b1916622ce46eb8bef048e11d401b847702da098c13282670d521abc59286e7091e1d446a7829d03f6335418083a7009a10ec7ad82bb00a21b7c665869119be07f458e814b003111de3598cb68327064c23b804d008a12946a1831f1b7e152e5a28c2b065230e223bc193002600540a084a5063e13a423b86ef0d621d942f685391dae118c2ba854b04491ac63588c2a8f8709141238bb488ef0504252831f1a61064e0a084a5063e13a40c984770af21bbe5a28c19065e30e22c9cb45064a30620c9c141094a11dc2c981930d6330641908c388b2732fc615447782820c7c18042f18f861f1414487c083270d2c0e28d3082df168c21e8d3a8283129426c846505e21d942fd819b09ae2f2c0b789670282134c23f86210c2e08a41158cbf032600ac23b8389117d11de5f48c35179e3c9c5fd42f198561884628847f09a613640b78465094a11f460c84770d521b9c30b8bef007a08a40fd820d1a9e098c178447788fe134c23e84d902de306411581dd08ee2fba232c47d18322d1426b896702de136423f862100660c9430b8bef18a208341318b0082df11fc1b1862108f211f44b88c1905be050426c847f08ca12945f78c51189a05640d0803d048e141c2868c0502de1ccc0cd86a90d62313c2fd86ef0eca0bdc6158593093619724c0c5cb045125c626b847f12e20d8c5f781a1130201046878c04930311f43108c1918a225fe1d48bb292e318844b8861708fa11fc232897e8327074426c847908fe37841b2819303f125fe5f78c1918a200f4123843b16fe05ba4b8c4d909a60774115496789ae2a0c26c84d712fe188426b847f08f2259c26c8295144e37dc4c2828f12e2174c2fd85f51bee09745648acd01d6384420982b9158a191c1ff8e750ee125c652f8df71415259e26c847f09ae188452d8a83130225c44b3828f141525c64c084d709b22a0c14a828912e1260626b85f51586174c31084d708fe136452d8a830bf617d45148a2f052a2602517c4d71506174c4bb4a29945e25dc5144a5b9506264612e80eb13070aec74a49778826368c028414189b211e4269847f09ae18842e98f7f1ef63e0c12e80eb0282260c543828f14b617ec2fa8ac71f0a2b2a0a0c47d183205047c1862108fe134c26c84a512ee08cc7a78d0092ef2fbc1b181a105e3066c602414182820bc4310847f09ae134c26c8991168a0c9457c8977160330ac5e58bc317b2099c6024af98c2e098c537cc51041a2fba4c8c62108fe3a4c7c141418c4211fc269847909b23dfc7bd8f831f0e0aec12e80eb0ba638444c88401051e29bc2fd85f504662be45808e970826273c7c08c4d0c8e07843b8869502813e1e7088a989f0b104c32387710d2a3b627c1c4d3146a134c548829509b2134c4c44f8188fe2fba7bfcdf71522262414a8a349efb0a941538bcb00f209f27bdc4d315dd2cb60d08b2c9ef310646b343ed87da10e27bbc911070e2af204fc40f013d3dd61c5838512050666035819886c72fbc0d68b4483270aa415284d909ae0d741b383630326086c2fd80789ee7100c6414e47859205c472346759b7219d428f4f719db2332666481469df7186449a4d41846635026bdc2bb0a1a35ec77c4de3857e04f24dcc2b913712c3e1668b0e92a3032477d454b8a962542365c6cb1bc532e61fc8cb89b3701dc6cd41b5881e06d42164ceb883e33aa7b7cb33065a2d027b6c2c3027d33c60938cf08bff03f42ff49b9858626e27b5c17704ad3da614c8a68846b03d411a4f67890e2dca7b2c41f07a939ee1f68e7a9ec701dc18e4ed582ce0abc11b8ed49e8f33041e9404f809e0bfa76bc46303aa3b5a7a2cf451e8d3d862078f509ebf35445304f4796663d1c5a04f5d888e0c727adc3f107d60ee27acc40f1e2f0fec78b4f578596190204fc09f085d3d5615c8d1985ba34643704f53881e191a7a8c2b90d4128f61698a3c9e9f0aac15282589e9b0b0c692c40f0d4101c60388d2493730b1c4dc4f4b873e04c27a4c33118191c5e1fd87169e8b3d14607832518453d1e1918b369e8b0cac1988c089b3b0fdc5454235874608d233cc679021d34966ce8d251a793d0e0938ed0964f2c9c4bf4f4196d20bf41b5848704b93cfe23d847f04b13cf623e83029547176c2f28aa29e7731e477c4f17857226a2027c04f1e2d3b2e1f38eca9bfb103c6fe4f3982c2058c0e34f378602004c2314d359c5a210a292c23305aa09f211ac2351a690ed6223852484ab1c9c1db825507693cd6007800d01a1390e1648e429e6716c41dc46998d320b72798cc2118660cac59d4ceb99d60dda720c4831c813cbe15582a504bd011e057804702713cb6036804301253cae6a4825c9e4f099c1064d1d84663472792ce491969) (ReplayFast.packedGroup 6 0x17cc2d385470ca310843284a0f880a282e1c68cf49303101420c84391a0a16d47b98d5d1ace01346ec49658d2a31fc76c8c970c610eb61d6813c92c7107420286550762195a453c3ff01e2229a2a3c54d0a8e118a321c0070f29022e047808b005117d63a68bc689f70b343218b0f0c7e145423143b1895618fc27d83b0810b17d4706405580aa00b404248af87ee10b2397ced90e5e37c2450c42506b2151c1be46118c2234743054015802a390a44dc0151dad222600a8ed4910f00545974881802a3c3a430c01519f1217e00a8d088b4b00542d24129802a04a242ec0151a15210600a8aa8907b0054507412d802a04b22a4c0150a9120d600a8ee28e8b00543a24539802a14e2414c0151bc9200600a8ece8fe3005477240cd802a03323dec0151ce1067600a819c8f5b0054733478b802a38ea3b9c01519b9144e00a85128a77005429d45f9802a17e2395c01519751c8e00a8db68e1b00546da46e9802a35c236bc015170d1b4600a870c876300541d84463802a118a014c015005119e602b80e30cf21b4221ec045087900761fc840f00391b4e02282fe8da300c467046c9892e2e12355c21d012518664b18965052225b2232c4470c15102e15c83fb0d310bb60288c791cdd0ba61c586a083d70abc1548256804f13b4252846509d1005617487ad0e56009c1fd81eb016e005441e872b004e0ba42058f1685d3054c1748887004e0fec41e86191c090ba617482ed08523c240a9802707f620f437486198e52159e339811488ab103c1fc86d2884f0e2c2184379883a1942175c2d50cad005600a82e905d610941c042e7881e360a14ec38b05390816075813c803b19ac3194015802a1cac01340158f160074207801505ce14a417482eb0a8a1fc432487730eea1ddc36486a50ce639bc3d6842706f202dc102883c803b1154173401585ce00742b3838f002a21822b3c3fb08b70e0c29481f088ab0074443444d994e365a1b6c36d0c3a186462d436d98be186c62c436985963642173c52908b61154173838306da15541b4872b004e05544ea8c9b07ea20f415c81f10d56226a1b6c72b004e1b4417383830a520db40aa8975147a20f41ca8dbd097210c4391866f0ace228414888288817103c20887bc85cf102c00a885d05d20b9c226440b8e56009c294845b08aa1b442aa86d7110e1eb439580270816365c3ba86dd0e561c64013479387f607c236bc2e905d6109c067837881bb03740a4444d869e115422682e905ce1b5c1a646d3857626a214dc3fb05351b463688a0b07f61e4c369888910820ae43a9c40d13511b4e36883fb002a1e4c17386d310be20d4206842d18321c7c34a8f0718c61d4c40046e98dd210c23a9c3a90b6e3142369c753003a260214dc2b90535008e7ba8f76803b1b4436983e71b320ba400e82eb00462a22369c6d30aee22bc31f46d18da22202562c2cd0c7d2a262a083811bea034252fc2db1b5d296e0d28b968da70ba417584250da5292e1698e1e94530b3428d863a930b0b346b148af854a3a32453cf07075b35b41d648538b6e0b2c12d47cf88463c223ddc17104b91d3e38f8c7f1b11102e205840f082210343a747b38b7a38a2395c83d0e561eec51484e109ba1ecc20286d1114e0a643e747bb88360ba400e82eb00461cac1c683790f76172c0a980d08f771cac1c6841b0872101417482eb06f202dc4c2845b08aa155406786d10f7622bc4298417145f0ae463e4a2d880a107421c4a2985d20b9c3958a17871a0d32395c01510b911b62e7862c82df10641ea401582de0b9c514846d002a071450b4471880a10d620c8438802b28a40b781c50e560b9c21a846d1452067c0b7831f002a303c6208471037e344c5f58bfd007a12845168b770d521b9c69d813517a128b600a802303ba07840588b5e886b0c7c21a8c490e570b9c2368323183110d62b9843488db05bc51482e908da06e45fb446d85d228b45f18a2902de07146118135026e2f145d18ced0e5611b221ac435072928b651481bf02dd28a600a801d063e024c0b74a17942e30341918c32942f0c9c1908c0e82df0b9c174816e941716d417382ed160d1e4e2128792930b106c6e249718e5635124b3c19305b9225611982c91b09219e0ae815f0d811f0e05e8b808f67106c64d479385d20bb46e5474f85d20bb43a7475385d20b9c3a8c4e301220d423a7c7b31b961ef2377cd8d0ed110d621b84348dd31ba42164027804e007400a802310e51b5e04884e68da31b44370805110791b4617386d710ce1b4460c46e9881e1034205838305d20bac44d83770a8222541c587928daf1a5463f8e371db11b4e2a083768da31a5463f8ed90752322221ac43519350bde1d482f684f716145c9827b0b9618520f9c44703e5021606980848b87170c6a046b3876e35cc1dc46b18c3a25b2357c61d0419168e25886e88b2717dc1e9457d8ab6339a2a5c1a7199d123e36b875288ef13c42ac850e88eb28b45258a17051a2a2221ec33d060110ee2438f72858b156c27881e10a1d0a7e1fb8e04840b0b7414f8204853b14bc0f8429b88221a82132c2c50a1a32e20fec2cb080a36420c9c6e50dba1c6200cc01902da064a0b7c5931855006630b8621032600640b7819f063e129460c8c51187207142c98b45185600cc5e58bd904ce08340c3cdd717dd05be1c181c50ddd)) (q (ReplayFast.packedGroup 6 0xae4208829b05ba035463d426b87f63d820fcc67f10dd006e00d82cd19421e9400d82cd02ca05843aa82d705a609ac3db87970a9e07e4282887511061fb420785648f6f006c166816502c2146c2a781f884d709ac41281db101a0a2442347b1856a0ba23d2c01b059a1ebc3aa436f87e20dbc1e9475584d6055200dc01b0cff1f6c41c802587f631aa00dc26b0026006c012802110e517d63e887fd051e1fea2b0c16302ce322a25cc3110be909ae135883885471014351426b854609ac25c85610cfd12e6151816302ce12e4152827f0eaa09f225cc56104d6101431f85750aee10d45c081350971158616585608eab09ac22b8461024e3a34305467f8eaa20ac144880e8973058c0b081ab1e7212e414b87ca8ac3101431f857719e90a8e0a987b1059a153c0b281610f4a1f1c10e82a303f214140b182b905ba1ea43f6867f10ea1b7c37086e3164a2dec63b86950cde0f7c20a8561028a2e1409e47a58f620b340b2815302ce067c11482b105b21e923d8c22702a6172c3d2c88304d60ae416e86df18e61edc2e9887918e6058c0b28d8f0f7e1e9478e82d110351e960b181670f621e9409382d1050d1efe2ed87b79c0e1ea23d1c81b11061ea475d886a84d707f413547a18fd61e0442487a71d6221523cbc38b10e91e36068889c84af059c0b082c904ad1df60b181671bf117262c8880684a3367c21c40d18a4a094406885c910f91d5614b82910ff51726200844f08c2172415c82dd1cb61b843aa869510211496135825182c21e7443e40d181a221f4128877d0a49193615c864c8efb115c23085d11b523a3233fc7ed0f5202f43c345258a4a225c44f87b90fc61e344078f0505121a7c415815317021edc0808e2a8a4b0a4414c82970cfe14940ee82268a4b19fc0b1877d0fbe1f4c3ea80510a4a054c36f81010f4231dc715477d85721e34404877d02a61f9c4eb87a28cff1e5c33f821d0f821e36164878c8cff058c3ef87d30faa1efc2928afb02021e8420a867f02291e5e20087b918d61e5a3dcc4011af51e7e0b3816119ed0346128887d01a209ac3c682c90d8b172c11340d184a2223400d802102a60344355425184a21b1413581610f3b1e742c889908f3b100472d46c582c209ac70882b902c6059c44c88ab111e104c1ff81530f721e743cf86c5054a0b2413e87e50202051c34f8695199a1e62362c26b0572059c0b0825701d604f436286928f3f22ac44c8ebb10591e76209816302ce05842e985e5105a0a0c13f8101054a051c12b869f01d639d2128c45708c2182c410879d102a225c20988a502c6059c141827f02020a94169879f0f6e203c1288146902b1e7423084570c16058c0b38297050609fc08082a505a61e7c3d188091b1e31d4781479d88c2115c30588a902c6059c0b0829704fe1e7440a4821912220844528897105617944bb4821852220b441085d912ed224641882911151223620e8d988f3b0a943ce483f99563c8a40fc10d1dd1204676c880781d63dca136c1cb0a5e09b2125cb9b17aa092c5dc47f3815604ea3e4c3f91cb51ebe16d8ca08f3f059c0b0879d84ae03f4757478d82ce05843bfce8704b11d563aa88a51022166c44747558eaa201c2cb880e85eb0cb417a47558b32167c44644b982c6058479c84b884d709ac43e88031d3e20e2355c5411a651a8e20d8de88ac7100c21c44b983561f02135c153100610140b1826b09720a946ed863d0f5e16443d382890f4a0ef43d88399114d12e63d38289052a1e943cf816702c609fc13e813502c605840e3879d0c4235e2135c8030d5609ac20e80851b5e195c29484b911220a243bf88211d02172c3f444b9945a0e0c042869f0d461a54337881f1a0a35f42828573097109ae355880304d635e42da8839051220fc0b181671036220c13e81011e0509ae3c6816302ca1f243f984170ac61f5c40b82bf01561d543498c7718e63c0c6e88e6f04d602dc79087ea8ac70ad414487d501561d5434a86e10ac51d56009881f027603ac3aa47f390aa0a2441847d185160a5440b47c980261e34202816302ce09f413f8101026604d43aa879d04561f2431086390ae633d23e4c16302c206ac3e887bf0f92105c6648e0a8f3b101422e844f02c605840e384df0c42148431c478d82c6004c0b387810f3a0a2420b877f04fa040409981470eaa20fa355c803004a004c1528ddb01fe101467a82a51bb600945c984050c7e1174227801300360e441c68521107e1e3434a86e10fe604c409c86ab11220a24410877f1d021fa2448cd35102d1fce1688a2b10861e0474087ea8f1b207c04282d11e0e22443c68e6f0fe520fe34f8c770d2a1b7c515883e97270a946ed8163077a2e4c40fc83f05123c1c40f483f9e0e20fa5c9c163077a1a543708563051220e22b1c115102d0ef609383bc897312e42b18a67051221225c3c5b519051d562028d050b6a0eec31683b90eaa0fb20b9c42102e52e0622b816308c2059c13e828305aa182a3f3c7a3017a1f9a328c2a504f9180e301865096ff1ecc5b48e10965f0ff436d4b258c9a392a583c2b918dd2c061c3843095f33a9c1bd81010a522f22566c47b19691a2634480de9597103445745fd8c0617f42314ac987f63812563c41b07b20f5c1b283e9087107a605581e91b6119ae15d8e5c87ef103c1fb866b1b112aa61888f649513) (q (ReplayFast.packedGroup 6 0x2012382c2e505c61c122a4c2b9078e216c16f82e107fe219416e86df0dc631cc37d87810efa14142a488851b2e156419a4781878e216c1c487888efb0f1c42d82dd0dc619bc2b484bb10f616d400c477985b217e23b9c7ab080235ec1e387dd05760b7c17282e300a2396c36f86e10b221bfc34a8c7f082a04f443680eb1ee621946c48805009e30623aac59b114d0f1e1e3874582a61eaa3a0c3110f9d1cee20a8a2e8a9f2c1c6c743c7941e0f1a1f0c41707c202dc0a48d610d4a174c3ba8edf071a153a396ccef1d891b462e587ee8bd3165c72d4443888610fc3b8869f1c0e17a40a346a78dbe045234dc2e505c60f94353869b0292035409f43c7878e1b42387c31105c230aa368c2e10da221b2385c26717ed1c1671983e48da30c44615465f85be0b942cb83fd0e0a37ca1f0c31115f10f1e1f08415078e1c3c36843c7882a0b94170869f0dc21c2c71683c7078a04042e9865f105e014440c465f8d3e197c20086e1022a214232fc65f0f36214472587f91a72369440982950f99197e17282e307ca1bf434d87691cda138c32f8edb0271197e04782df05c20d2465f8c0887c321ec17283e10bba043432f43e187c2105417282e105c620bc40c84010e5a1bf41e287691df50f8620a82e505c21cec2ec83c50e160f84368473b882a0b9417082e30e1e1cec36d86fd0e161da41e383c50202174c3a48efb10ae1ffc16a8d3c8e771c3c45682d5083a105417282e10f36214415c872d078a174c32c8b250aa61fe2396c6d10e151c3e200887e87c30f843878d8e8e570b542fc47238846359a386c233029a07e469e41a7968e069c60346e99dce2ba2368c2e305ca1b6a1f0c3e107be17641e2407380e61c9235ecf4f1da11a662028cd10c263c6417e4613880a334431f8639054a0b2c24386131a99077e0ef869884e330141388bd88d1b075c050467f83a2086a32ec2ab1945190e24084fd02ad004e009867e8117004c04545478026151a2fec0130bf90ec600983b089f7004c27d463580262a222fcc01312c5168e00985a28bc3004c3d245a58026221a2cac0131101158600988608a93004c42f453b80261692094c013025114e6009885c8a4b004c3cb4513802620f2096c013025913d6009854888c7004c41a446180261d1222ec0130a71113e009882886d3004c40042f380261d52066c01301990bc600987bc85cf004c3c5427f80263a6a139c0130ee50996009851284af004c29d41f9802617e20d1c0130e55060e009872282cb004c386416380261ba20b0c0130da1055e00984628053004c01440d180c232f2058c0390d1902a615a8d2480432b441b4401b8342301a00acc0517de068c5a24013907207e400a80d10f0e006c10f82bb0a8a058416e86df02c6004c0b2802101621ea44418f1d05a2206c6398c770a8a058415d855703f6113c0b1801302ae37447818e071b2e09bc05d80b904e2040c24c85e10d2213e429a87410d7a1de43d187d304e61cb44318b7301520bcc5a9416182c6059416b8ed28037006c43e40d1803621f40c181610f02212406881f902c20e2c12b801505ae03440fc816107f22154207842f0e3e328411582c91e0a200a12bc015043a1f5c42a840f04c907e62e580148307014c068416182c23a7c3ce880282cf10ac4cf815481a3190c00d8256802b060c0b38015003607e440b8831105a1fa4413805101a21b7c4128c7305cd07e600d8015030609fc32181f905e21e643fb88ab1146115e297838b0f250bc61fc82bb0fb6396c16e85910dbe31cc441840f1ea6354469286490ba6156c313889e83f300540c1885503f221243c087eb07f20a7213fc01b002a060c06881530f41060e00d818304af034441c41f98036213a0c1c16703f205543d782c91006060c42382891049060e0fc81550f5e006c1648803056620e443e8d1907f6092472d41678ac2054c0c181f90036058c0b382f105aa09f413f80d10c0e04cc3c0884f0fd621343d3884304ae3a0465287fc85e3005400d80d10f41060e00a801b010a054c29287a0802b13d40fc822308ae113c230816703060b6c00a82f10efa060e0fc82230b2a1f143f5878109ea117422b844f08c205845c187a7017a18d40c1881705aa055420d865716ea15c452d463582c62dea2cac4f50036034472944f5910620e400d887d0036034402886e118fe1a5436f8c73057607e42ab81dd1db232246e780eb0b2211bc3cf88030b2a090c34884f50a1e1cec0ab886f0ef23d4c31a84990cb90e4e2018393087107e641c81f9003603443c687951c4e1f820fcc42b03f21e1a132c38b04c91f7e6aa8d8e8fb70fe433547d598ee31cc7818d7f1c0d006e00d87868e4f1c9c02583ba8b270e6c20f83190b251f4e72887d188061a8a3e5cbc31e8d1a0602e80970d011f1e11c80e88d1b038c34642818bde08ec14047c1828216e200cc627003218b2239c47b08f218e2162c47302d639141624635881e18d22fac4210f810dbe1f7836e8967103c6b542f780760bda13dc4b304f511de233847685e317d417847c1824e29e221ac40308691efe2018a0a8f5b101c5c345c38596170a156c2ad0f591ede20f8aac84830afc120404f99a2013a3d2c53911351e5e16a884085430b34150475585aa1fc233fc4210bfa19522b2c39b15510e7e1cf83b68a9f3b141f88bc68537) (ReplayFast.packedGroup 6 0x31ac4e94109921a1a2c08446c3921a1a2c10f8109928e04244fc468b9bea2b8a213c2331d5228f408f82d300e237e215ec42715b5078e36182b50396078c15e465b95c6251c75889f88afb038c2be442795ba2a34213890c8bd705c46e144278572109a2a4c5490dc915f6089852184c2002a27ac5eb09e912f610d81d90a41126628e851502ad102e5858b0914e90bde5838e0684ef11bc340400181be15a425e8001097609da084c41105722c92079cae1081603cc2e58a8d0576243420081530cd6396c16e8ae3128e21a423786df0dc2105c5838c770d2a381c3248149028e37c476c857f093213c405d80b9014e1e32079c40b121a03cc54682f70afa10741c88563021115f60a9857c8c0f0ecc09c457d87221a843e886a30a821c1456884dd1e6a08942bd80911d5504262008e5b15be165c56740f381e60424205890d05ef2b8c4fc82ed02a6251a084c0f3081624345528aa113de3ac40a9894081e7102c546890d05ee054c38182bb05ba1b7c3708adf13f221a43cf894718ee1a5463f8401052e0b2405e81451e2a04f46f9863101c602940538acf0b2203cc6a0868b14c6042432d42f795ba0aec04282dd0dc231fc34a86df18ee24340a9870314c6251c4fc88691be23b646448dcf017a051405280a701d6038c2c885050a120424303865b14621bac3b6824105ee2b3c5f78c190f7e2da2205cadb02aa2a342be890d0df21cbc546890d05760fe4205472f951a15f4486872f0df3087c37c472f921a1e6c381c72f15ba1c0c6f6479b933e15f656d8a8d0f36055448686f903ba37d41fc82bb0afa1e72340c68119cd1e6e546890d0f361be615d82dd0df21b823cfca31052e2b7a3cdca8d0f261e6c546440b88161e766928ae28f3701443708f0514611e4e15d80510dc21f243ed8d190b22141407586068f2304cc1b4478f84c20012387c6cd0e1d1e36071877f8cce1c3a37cc6950df11c361648233023e0b4c51e8e990b4a1c320d9c1b31e011dce5718adf0bb6298a397c0ab13811c0e28689c08d031cf438143a5874a0c0a0b9c1730d011c460b9872e830b05cc0c2427782e609da331c1730cc5002e0b9800a8cd305cc334465b82e6196a381c1730e051c3e0b98710888b05cc222466782e6199a383c5ab0b761172380c2d51d1915f60b983f913f22b8c4348051081e396c3ed86df08de31cc32486470a6614c42be857f18e11bee782871e8df338844e046119c9a1842205c38b15b90a6e14d840a8d430e4419a468f859a17e2227c425089d1956587844e874b00441d246078d2a37c40518e470451113e32a85eb089d1746164817104661dfa2b3cc6f1b050eae6ac8cab115d0e161fd86a0866f37bc27d43358ba215042f58def04ca1784269857a817f017405f80ad8d2a02b2172c383145902b60b982c708023b6409f80e3006a02b2116c691045a2c8a137cc7718e609bc34842e38466261a170c2a516450b7e0b9859900ba327c742876901c603b433881131be231a4347417382e621ec19b879305b63a343b982e3081a0b7c422884b05c21c3c41942df8ee60b8c2068793066e0b6c16f82e51d1a0cd2172c793066e0b6c3a486070522207216fc2df10fd0b8e3b983fb05ca0b8a16fc83b0ee60b7c436840d07090b7e41d8297077e1e4c19b8df505be0cdc3c982db100a21b409089d5046a0da438a822885bf1dcc1fd82e505be0b8e1718d2885bf20ec3b9840d05be0ae43c983370ee637d41d5888b0f1e109e33b842687570cdc3c982db0e0204843db8b6c85bf1dcc2c883fb05be0b941d585670e0d110e1cd874082e71e340b98884870b0ae44b3877282e70cdc52f8773070a174c436844302e621921c2cdfb066d05ce0b9877307f60b94171886d081a34a20b9c173066d0cd644986fb0f210b863b982df05c212ec1c286f906691e6623e85468f2f10f409c40138842004a32bc4210736101c31c863f0b7e004e152801309fe195a19bc33702a91e5624382fc8f2722143c6c77307f60b94171840f1a5108ee11d8dc08f17398c6fb85b7030617dc31347898bee17b40ab47878552395a3c0c4fd0c7d1df628e864082e704840b94773866e21c23a4c4250ca91d160468aeb011200a2311c5b51a0a3ab4311465f9df2197c36f472d8622192432385290ba61cb239bc31b1ec91c0614882971046170c40546fb884e384c39446f988621be4390469b85b62db234cc6dd1c09197e3ea818d045517261fc883f0e91152636e8426891f0d24611444385ca0b846a38caf15950cde19b883a888331fc34a8ed90b92322219bc3370e8910fe20c8c2c866f106c34c887707220cdc2b18864866f1a6443b839108360cdc32f887f078f101421c43378a9210fc1e3885b0f1221b435183f5080a21fc3a282bb05be0b9417082e3082a1a6c38086ff0db61bec349869f066e37c40698148887f1524220843f054621fa220c54910f636b4442443f8a92054c1df855708020b9421f844105c61e243d582ed082e2c1c36d8d97091e110a2a4c15310ee15243d54705883a15042e883911bfe10e476584b11b551bf617f82fd001a3d72368c2fd19a2121c31c4699828615263b982e505c621fc2a487050d321bf437281148d330f1c16f82e1082e221451686990da2302c3c483670f851c162a482b90e0a105c20a888510da1cdc5b7881d0512))))) (q (q (q (ReplayFast.packedGroup 6 0x140a7872e87bb2b547af8ad881d30b2411982d3025e03a47b5836886e337d40c9431b8326297c00282b90cee0ae44cb8ea307f60b2434a8f1518c6028c075843107060fdc26e8311139a0d346a4804516e616ec7278518832727540c942e5894e0f620c9c193000a10ac143c04d0f4909fe1488a6683270ae416e80050dc21a5463180eb032616dc11a81211d06214c15583688327297c00281930f262bda0a7c38f0622275409082230f9e3bf43fa83d91d7e0e840a78f430e95013618882c902421f3c02683e904663454213817506e1079e0a585a50271065e3778d5682131e0413f40c38a52154203acf1109be081a025c2cd07d20e8431e851d0c7d00162158155000a110c2158155000a01d4084804b07360fec5de85d3050e1a2c218871d18e63d4c54b404b82120014025821f00ea065c1cd841f07f604845de8d670ba60c6418d836506ce37f462780c3172a28ec602829703fe281a0cbc0050096065c28d8407059a19042df85ad0bc2117418c837b02421eda0cbc109000a0e6c03a83fb177a065c2e98286832f0424002839b0096107c0908bbd1ace0c6418d81971a2a180406383750bc209940d1857b1dd63c320cbc39b177a174c3b14109800a1a6c05b80cb018e04240d18bdb00f623dc34586888213012c34d80c7019602dc00281e700ea068c1118bdb00f604240cb8688800b10ac0aa804b00ea37d400288f707f6245c702871f0d2a237414b805b9e0e2472002c005009626141f4874107f6016c34584310e3e1a5450c8de301e22a2a02dc04b1bea0fec03a819708623d8402d4197870e2afc14b8a2680b71c7c34a8ad91e0e28ea002c42b02aa0fec03a804b1bea0014172805b0e3e3812002c04b032e0e3c6fa807506220c7c0a183bf185604843e78bd907b21fd41d0800504c61d2a0cbc0750a4e065c3d08c50832f012c6fa807507ee050c1df81971872098c1698d15025e0f745ec878f0de50fde39781930cf10f765ec89e106ce313c615849b1de5065e23a838708621c7c39486950ce6065c0288f0714920a44509419780a22c0c1488a70821f146c682407580ea164c025839b00a62ef42f687c10bc101d621581550096043c10f841f130a2c3c51483e90b4e178422e85f709920c6425b83dd00ea088c0978196821f0fec025821f1b5a043c3b983f713da048437c879b03e31a2c0f88dfd1872174c1ec831b06ce2e5406181ff1809043e0258dad021d1dce025877302421e6c09086f9081e0fec0c98679085e1c746398f530ba62ef431583a109a617823b9cdad14762b6409087730e3e1ddc3cdc311071e2aa477e89cd0746023c17847778e5e10c23b9cc7f1b122bda3b1c3fb0ec6103c32387750eee1b743398679085d1d8e51d86e9851229b233dcc6f0c8d0fde54f8a250eda2ad2087c05b021e236447c83f711fd043e20783fb085a1c7c39486950ce60144087405b80b6248233cc42b00a21ba20c9c40f0325156661d855918790f6e05a83750d350586203835906b605840d183b88617348c24c404b80960c2621587a508860552172c69518fe1e6c3b9810f923e3c1c47240878ec62474471876d124d016e473876d1255012e21587a5009605541888127077e050c131831f18562f64002c00500c60f6a025c7a50856012c3d58155009b2aa41d083e906220f6418f814300b63bbc3a5860d1cf612941b880c7011e013202dcaa907420fc41f480b50d360b6c4f08371011e1e62025c42b02aa27543d587a50df22aa41f484fb009614fc2f98311083e28743d7404b95520fa429f8311063e39ec6f38371011e04e4025801517b230ac1858c04809b016c015841f077e0b946a4804d03562f6433c83090de61bdc130867b021e021c0718b1e8cf32ea45f3867916711ebe5d385cf1c4608a23d5c42b1ced1df616685b30ef91ea61338bfa8f4f0d4c1a7847d16e51dce3b9876312691e661888ec504061e641a941098f4e042445c47a7852a0a3c46b47a588560e543d1c02318711cc65ad8b3d01a62e32172c7f507aa0e541d182e483671cc40d947a18f422884558859f15351e865db8a230b2e286a3cfc38b15211e7629b85028f3723e447f8d8911b11e361f48d368ee7238c6c4891c850f37f44808929052e239a126c2af049906ce1198286834f06cc0d347519b3a27946d989f28d131a24218437185e20e8c1b88f648e5f0e1c5614703899a135c0ab46f9863217dc1ec46eb87420f5a361cb3f16ba2e3a345c3871505116e7b28e7b08b61d3232dc3110ea1046e092811a8b9b0e2c51a451d8a3a1732072c23901c9188e1fc8af68237046c01442e581160d42084c289117503b6071811301da1482000c0f302120a8c0008adc857b0b346ed4001821200042e58a8d057a2b7c15c8ae305ba1b7c6398c7702a6251c7818e070202174c3b98d39052e28c215ec90d01e604245468001080a07f42e58a0b05722b8c5188ab902a60e2416e89470dbe1b84371841718e61a5433786471e0e174c3118ace80032b744868a8d01e60424202886913f20ae415e8adf044e0b7416686df0dc21b8c31f8c770d2a1a1c337850502a6251c32d80bd164a1cac0a283df14c6040c78a80a5014e0b9400042bd921a04240a9865b01e604242028337044d04260848ada84e72c3c1394109951a3d6454682bd121a1b0c1fd81090b96) (ReplayFast.packedGroup 6 0x24041fd88fd1bfa36cc2e98a4b11d101c654b80710cb60fec3728a9280e301c4000809f0ba6292c137409f87f637f2038c235024201c404f82d3147a0da42d2808d17b5027e207809f081e0fec6568db3136d01c61fd8071152636cc526407182420b4c51e80711e85027e65689a6803b152400e8a9701860014000870d11ee0fec14e8a530bca1e7c04f40c391ee103c1fd829d136a072c6d8869d04021a4c1c1838714a631cc5438d530e5a000200ec549152e15241fd80c3000a1c34000801d0e9623a200ecea30e1a155c1fd801d0e96295a00ec3fb1bfa06d42ef85e30a620072061c54911ee26c42078db1018607a213bc7a9179d07a60e5869d1d1607a2100c233147a292c6fc80b70ba606043238c85040100762078cad081e0fec216871f18fe06d4163801d0c62219c13b46af85222832094c1291a4d186e629861b189115262a486af044e37d478b840f122d1b962ec8dfc8a931abc2a446999d061e4412e454987f61a646fa82b918d60b742a489c48d330fec15c8c6b05ba272c34c86e48e9b2c1470589da8e9717946fe47419c0600021c2c38b05720e122f7c71f1c05113e2f78b8883cf37ec16d81e7089d1abe32d8679881a3c5a329c9211aa623b2278c4f10d01194608c8f28817f014436f86e118ee052405f81468b1f02dc0e4413180220034098450b9ede2cea1e2c399078908e6153865081ef08e407b8d6e875b323c3b8425987fe08cc693825901d616441d644258b6a0eea19bc50b0efd03be07180ef02e5078e34a81e302750c5e79d814685e718f431f848105e507960e58ef91b9a079210bc2331ac9075618b84ec81f3075410b40f581ea03e401442ab87361aba139cb0f059a37bc2128337055609cc32986790c7509ce1f48515093218dc139858e82bf0e643aa415d82ba057c348472f8b320b043ef417782ee00a22fcc2cb0bf1164e20b85931c291c8e20183b88e230b1c4b242e785ce383215bc6a5056d1bbe68a812f1409196617386588dbb0e3410146cb86ba0f2a072c1d105a20392364c0e30e2118162f984ab02022b1a255c5f306f11166080843e81d303a446642098e0e15ea0f6c9c9199a24520d9c2cd04663a640d941d385b60b246fd80b508b2392425581570c2216140f68e64836708cc16a8208825305c41648e3103a60b541198e9902f205dc17381291c7a06cc3ae42099ad20594302819104111a2e0eb868a85530abc154825a84df2a8c2ec8a5483bf290415d8e1b04de077c6e742df993e1d8463b8f0305be3742357c4071b72195a2c9c3970dfd14ee2c9853a8d170b445be46798b4e055a025c39b0095110e22184ec849b0b2412646558592361a247c33d091d109621286548cb70014000423b8bde08ea320c621159918d620f8ef6856f0adc36542f588d60bd2306c41b1bfd07a616181e88c0f06bc3574603816e031470a45f78a7a17dc18c8cea832f36840cb84ab097116fe1cd841f06220e3c26e8bc7143a0d3417c878908ba31822c6c5b30c69097e12f85051c39159609985648aab129c1e943ab858e0eaa2a8c04516e50ac65d781a9173d0a1e0358135050d065e188841f1b420ac43a681968a3b06a4364449189220f6218bc31709cd046e08d8aa88a3302ec05c866689ff101c66f4317862e12941ec44ef86a60d3c23e8758896f112c277449b871e0542248c3a10c1902860e980a08083011402083b688eb01a40368d6685630c4438d412b82561f1a11ec4750c59053e158814f047a0f5a23ac34d07ee0d4a236cbe9035a2cb2221c5f7028213a2218c31909463b0a1fbc0451ecd0f6e1ed81a9035e2f721edc01b17e10c6e2238d20861334fc1ec428789222e841ec41f18eae11b20cbc4ff0aa9064e2c38f0a829f163415840e9871627f2026c54d0c0500162158155000a01340748df507ee001418d804c81d30c24026c42b02aa01340a783db11fa0fec143800501d237d44748db31201053e2158e51085605541438df5000a03a420f83db009a053c0908197145226140c985af07d2183418c8f64832f1a2c0908df507f6065c3a88dfd0ba629ec0f84197953e2acc0cb8ab4850f10ac0aa83db050e00121edc43108860f6c00244438856055422187a488b7022c5ed4443824208a432d80910c0e388a218c42b1ca10f6e7488e6307b617dc2f043db8c4e18ac2dd84c90bc1079e2dd81410c5901362158155009a001418d81e707ee0c2402641e788560554090842307360f6c1ea41939dc228a44c285af07d233ec2f0404d809a079c21581550242064c1fd80051bea244c48b8db31bfa23ac2e98d2a87bb12c42528352809f0bf4243804e809b079c215800507ba0554026839487bb079c2158155000a01343d1437186221fd20f3c005085605540f381211cc61be474885e083cf10ac002837102aa048411a819307f60f741ca81e708560e54188845b122d0f76215800502aa048411a87a51dfa079e063808b03cd0dc652f8154832710ac0aa800503260f741b88df507ef03a41cd82c9029e03f40908bbd0e4612c43068f1b046e39f21eec42b02aa064c1cd812115521e921b8c42b02aa064c002831b81fa1ecc0908e8f0f2e1c8a0c9c42b0326055214fc3e3115d064e0c9811481d334542d280e883270dc418d81930dbe1b843728c730d2a1b746318431000a03ac07483dd053e)) (q (ReplayFast.packedGroup 6 0xb3420382f282130fbc084420183ba0092084c3eb0211072e1fe85e8839329f416f40cf98ee37440678690836b380c53b871e834f13dc29a86cd0e8d05863a78e028233049c1b840f7823203da012c02500a5027e2d183b8804b00946fa86c5004b027c01280010846048461683fb0ba637f44e5809f004a00041cd842302420f5461684b10e6e058431181b482c30e6c0b084fe804b027c00181a7004a230c1c389a3137626c414481b31355009616182011b62009434986c718e610a408f82d3191a28f44f680b7039607243484201881a3c5c47b41b5922e31ac54b41b3823e28f407b80c70196068c22d41a7834e272c1fd800313460afc69289b0834f103434e83fb11ee3d3448b40e7871609aa04fc0e7034e06d447c81b30d3626cc05b809f040106ce0d381b511f200040d989b2840337d454c41b5836a069c100825304360072127c2370e3108060738a5f036a007415a81a701ce00042068201118a0fec1748df5139d0806012890a836b069c0da89b30402069c0da81b311f106d64ea8001081a06d210dc297123906d60d380e70a86242c0128385139d069e07381a70d3602dc10d824f04aa297c6fa81b484370ae410d8aab0039095678386950e3e0a7c3aa4237856a19da10dc9d5034f069c0018001081a380c38f86951e0e32b44d141a7921a380c38f869500063c1c46e40e781ce0fec0d3821b046e103c12989b31b621a743498383070e31cc3968a8484a700944df4237846e2a7a10dc0e712423d6447c41a7834e039c54541a787f6039c15c8001081a086c00e81a7046e009414489ad05ba047c16986df1eaa3d4468f8c7301d60e1c0638f53027226f42e986510115069e10d801d0572039c46788c51df2072c0d386df0d22047c1698a3d0d8e163a10dc0e70006086c01289a5051232344d6423798d6274210dc0e70006237c1448c8d11d9039e10d8a97081e08dc0738f06846f08dc54b424f93aa007211bc40f0006236465689a08437086c00e80f11ea9086e33c820193aa00020d3c8ed075a194a0cec2ad0a0505d61708e38800708fc0018128823b1d843b48c770ce2051c63b814902ba052a07ac7030c51039e34a871f115d033e28c81ce80df02ac49940558466048c34580f480433cfc2754003885605542e58c8d004234bc09a89d5019e067c001402182ea34bc72a8135004218b431382a9033a08aa010c0211a5e04d408e89d5019e10ac0ba85ff08120fec2dd85ab025a039c1ac815700aa1334264872500dd0156000840d0c5609ec25881a700aa0dea0cec2d717b604e46608571043501561c18055085d05d60598d2f13aa39544a881350a7205d412e8727040105d64ea8001081a395406782d704020eac0ce81eb04362f0c1bd838306c605d20cec9d504020eac2d885c500021034697811d019e0b5c129824f033a08dc1898bc30e4a069c5938174846f39ec766825480ab1c7c34a871d18e60b6c6d8895d1aa62552001c021028607ec000840d046e2e545a280d30006015211bc3fb085a1c7c34a8369046d05d61fd8427085d008616580210466047c0918e311756075c0ca80f504b500860ba85b700421c546978539086702cc4a84429952e354c526402182ea16dc16580cf0456063c2a2802082eb05d411089d516de0806000840d07f610b438e871f084e10a463986950402354c6d889aa8403080414c8a9688531c7463989171aa612cc47944278e3e1a5438e8c7305b636c44ab89550522256a0c7c5770c7505d616582d716de275411580b3019e34bc4a885390e2a05d42e085af055e04b410d818f1112190c31b80e688232f0c6ef43cf8652308a001c3cf00050f2626884db02ad0eae2e285b102590da638f86950e3a31cc1fd8ccd1be226bc6a989dc85b722ec6a988c084df305c1e18bc084b70b5c663816504b508de6f88f6d1191086624883d484031d3449441e989c20d4a0f3c14b028d030e0618dea83a71d843b48c770ce2051c75b8ed8817f1ee405f41b3881a32b2077c3fb08221c7438f8c770d2a3d54219814901de3c520a5c05d0d9204f2094c01d00a5045e09380b58c120a0c25a83d8803b00742a489ec80e3114c6c9401d803a152450c401d84de152400e820100e207a405a861701fa045c0e940b580e202d45494117859204a205ac99901fa0b2421482db0ed616f43d98e8f1d0608dc7ad82f10a8e2dfc2308339070101c60f4800105b6079c03883ab0e8206cc0f381e9000201c447485dd04320eac47c8399081a0b6c38e87210e1219b423183c90b4a04041b4822880e307a40f382db016a06cc0f481e700020fec791871d016a1c84336870905b6086403885a507f63c8c390866d0e3a045c1c580b70295045e3848a53153217741498c9912fa04041b440718c2e0b6c215875d12ea118c08b8a4f0bba01c40b886990e1a071a05ac61705920b6c3a480b50a9a18441578427147a169473c44278c2e074a0d9c1b3084d0da60b886550d320da42c8808d0c3e32020f3c1e71525118e16482db0eba040408b81331932174c71e84630d32096c0bc82370a8d052e0a58dbb0d111c362c8861e8757103447f83ab11f109be00e854903d2000447b840d195a26c2100cdf5003907a60028df5044d06d647e89b7013e2aba061c5bb0a8d027e1c5871680e3293c54d829312f500762a4801d00e2) (q (ReplayFast.packedGroup 6 0x6341688f0304fa37421c3caef080231ac4e28295043a26221c2c2b901ea021457881fd15de05d60ba82dc86af03d40428af102a625241c28a3503fa2bbc1ab8a90870b049c07a84190bf630b456983bd02a625240428af11e0e1a4c63b8dd1152203d40a98949052a26240c689fd017a24421bcc98102661eb21b4c1531291030e06184aa86c7398c25585f30c56189c23d854683cf10540f3435780a205d611986df02ea1b8213ec0b70202369413e82a7076219721a4c5d305ed0c4e1c683e08607049c29f405580aa349a074c05b06160c0c074430b80460b0a181c29701cd0bce200872e85e30b2476042e98a261bac13242ab869201141814013896a341a003c39b080a106432b82ab07e613f400985fd0ac20de42568d0c8007000c00342e1800623ba16fc00311a10b6e0018ae885af000c47d42c38006243a160c00314c90a7600189188537000c470425b8006231a12ac0031385093e0018922846f000c492421b80062aea100c003120d07ee16187f281cb039464141f9882e11043b8869f1c0e051c2e9845883b7357c6ea41d188f2340a0d9c4d702c21374735416182c206ca0dac40509f506ce16c8d4c82c313d46d34129800623ec477828911c1048e0fc8b0c821f01b418e40f580062b92077c5b516563412074c00315cd039e0018a3281cb3bb429d40cb8a16032c619832f181d032e1998f48818f031c4ca859912d5031e2cb859b12dd02a6717815680b7000c547405385222852011c00303b5007615a8005882a2c92001c01d0046000c10f80a9000a0b5c15c8c6d0152001406380e70046000c00e81d100a6016c53340c7800a0ae405482d718da008c001801d03a2014c02d88ea800b23dc1fd8023000600740e8805300b60b5c20680050f3e10bc38e8c73085102a617982b907f60b5c206800502520ba4578405b859238c2012c0e50245008e0118025043e0072011c0a90046016c0638455143d031e02d80ef0046039c50c40a98046016c07780e905ae10341fd80a900461734217871d18e6031c6a980ca81df008c46e40e9948e039c51140c785ae009400e80e9191a031a074c2cd003a0b4463981d10046381c6c7829b1e3a174c0748a208153008c02d83fb081e10b438e8c7305ae354c065801d191a008c06380a911be0a6c50d40cb9412235c0738a10818f008c49d40a9804600740fd80a905361dec07740a98046286202dc0051476008e01180cb05ae380c38f8f0505ae380c38e8c73018e354c535402384aa008c00e802505ae016c1fd8e030e3a31cc6a9821f14ce043c526405b85ae103c1fd842d0e3a1ca463986731aa628ac474402384aa02a400e802507f60b5c701821f0e3a008c012801d03a20b3416884070c7a18fc2d68499032a3c74646805b127d008e012801d07f60b5c701871f0d2a087c6f180eb0e3a074416682d1080e10ac0b085b50cc21df41dd8515077207e41ce8629093203d425484cf06fe008c1ca8b69161a3c7423688b082c3009400e82d71c061c740e882cd05a2101c31e863f0b5a12640ca8f1d02c20a5c64688b682c3007464688b281d306542da830b0cc1031e00286e905e502a61fd80a9081e10b439486731456031a065c01d085639ca054c2d705e60a240548005036a29ca054c00505ae0c4c179829b129e323400e405b84b602a200ec2d701d20584065805b00a600744f68a0105121bec4f38b01036627d2065c05301d2032c02d801d05b627b414b89fe82c3014c07480cb00b60074465821b05b60b8446a40e985ae016c029801d036a27da065c35701960fec074410f881e1ec2074c40f00b6014c00e89ed0f6227f2065c35700b6014c00e83fb119603a4054405b804a196c33c805b06ae032c1fc829d00a60074012865b02c208042078005151620dc0878b01150606cc4f88428821f0b0438e871f18e631fc32486470c6218cc29985310bbe167434040cb86ae103c029801d049e009432d835708ae2a4406583fb0dca2a540878a928197014c00e80c785be1c7c34a8f071515016e1fd835700a6007402d86fb1c09016e06380250cb60d5c029801d07f61b9402d80cb046e2b22065c8ff021e23f202dc3fb004a196c02d80cb05e206d448f42f18a362c3c51485a708ba1784264857b070602a2065c0250cb606d447c40c786ae009432d83fb0dca103c029801d11ee245448982b50ace0a244788a3d0196031c0da891b0b6a03dc0d18bdb05e201141dd435780a6007412ac0250cb60bcc15a8254862700140da892085e7001454b417798fe1a541638df11912373c433817685b7043c012421b91a60a5c4654177814a11bc387416787820d5c37f4129922e0016002812902ce000a091c2c90d1601541198d27024605da002c21b000a19e4000421b84360b6c49c8129133e009216dc14300a504a6094821b80a637d416d80250cb6086c1fd840d152223dc1c586fb085d086e012821b04e62a5216fc0050e81086e10d8a9305b70ad4002800104ab0fec3a9405b80b61a542f7421b852e095416d8025051a086c5264255852e09545454005800a009216dc2df05b60094002800105c3103416083f913510b7e16d8025000a00042e48a9285b72bcc14b8a9485af196c012429f89520a0a135c1f90c55096e1c5894884a717cc31541e58a0a07920a6c2330299046e1d1811a8437) (ReplayFast.packedGroup 6 0x1084129818303660fd421b80351cb62e64472828911e9079e1b1830a8007000c16141d98bda1baa0e7cbd10786311a0cac38d0e36282a0c9c0ab1339063e12789ca8197032c1aa8034825f00d427680ca8217101418540ed867e375a067c353058200d2056cf45006b2a0c0678ac30436054c01a8abf015a0ae416e86e1128603b4000810b025e072c55b412f815a2b02085c12f043503b605682b9031e042c20a80050f0602fc4844035815a063c01a821a815b086c15c82dd0dbe31dc48180ed0159063e0c789f48217042c52c80cf15861c0400e410b82160a4455f410b8216007410d8dad0e09064616e86df02ba100414b86e10d2a31dc0f389d6831f172c08541558b2a0972097c4411581042e56180cf9206042c06784011e25042e0858ac0819f042c56082bb025e033c0aa801d082e2c9410f89f4825f04bc0858909019e244410d876d0fa22412097c12f14b2033c4888223051e22f2097c8db0592042c10b89088217033c55e82a30435033e10d812f12060ae416e8859148a250c36f86e1082e3ac463b8c73021631fc324864718fa051c63580ad1e2a04f4296852b017602e456080a701c6033c6e786690b02142422241838c4e064c3154165882e31dc6398f030c8e363c08085d3087e00020aac943025f054c10d410b843631cc63b83df08020ffc5608ab701da2b0c0aa8647157e174c2ec85db0002296420c839b087e3854097894281db0f7c10d80ed02a6250a076ce4b0b9627d2056c6e10d2a10143178f1502160b340768ac30ef20a84056894281db1b8434a8f15021635d400e80a5014e333415c813d10b21b7c6398155157e363c000805d0032250a02ecc7318ee0ae46e88f031c0e365c758829100ba038c2ea852b01da199c11880ce82ab0ae40fe8155057a39a45138f07156d0556059810b16c5048e1f483ec81e31064128406f80de22d2011c0f10546008a08fc0ab137d03c607885110a2e09ac08f840501e215cc264818307da08ea08fc15501e2146c288851705a6047c0918281030606440ca822481e305940788b0f046e26141f58e2f02ae132413540f1839e076407885b304d503c60b281cf0af60e0c0c78d1b0c720f9c1f583f51de20b0c07882b3040e18947be8381016e319a0ecc165039e15ec1218405054e341422482fd07d6140c0ec82af044a086c0aa8a3d1bf20d9c0dc8f44854f05940e78e00848705943c3863e839f08dc0b284d30af2132426f8157044a073c15684050a060fbc21c42378b4e08ec1f48638839f089416881d90a060fac31c863f0c420a9c4ec41658ae218b43ab85b308b9042e11b89ba815b2b044fa821b080a0ae4592800507be105c0008c6b158626ec02682cd02c618fc31e8a590a2a05941448a26806b054c56082b900a21b7c481894318ee02f400281450c0a03ca005c7b90802105415d89d705ba260c3358e5b0dbe1b842838c7702ba1a540a38df10216041404b8035001602b43338663000a073c36c86c10db6160c12186be834b0c0421d82fe82d706940b581e10d5a1cf423b42e188a217820e4c2f30391093615c89351b9e164428287bb1ad203ac6ad824c85bf28dc3d08ad51e0e1a543708a2a853728d414d8b110b3e2bf2011c02305850b5e00c815485833cc41b48385166d09b65898b0914fd031e063826d13350a762258464853716642cd8afe84db18bc06389930b3e25b212dc01d131a14344ac424f8156245a11bc0ab1205080624e8cfc825302ac4d841218806337a061c0c30ab2156c2ae8c548033054c00c80e880eb0f7c635401982a6006400189d500ea054c00c80238046016c0738289058103c60558254806f0dac01b82fe8033054c52f89d501e2048400c85bf09ba0c441c7823c8243275452f815300ea03c200cc15304020b8400c829d16fe04a200cc9d514be054c07882d700321e2c144829a8033054c1ff82d7049e3af400c40f185ae0ae416f82370242108c488852f0ace0f7c16e86df0dc231cc36386950c8a04fc09e85d3014603ac61686ef02720a7417080f104da0a6c12d8229037e1eec12f85b7049d0e1e15c848484bf0b2472d866b0b22097a1c2c32716810da619983ce86af2fdc60183c3177d0bb616a865882230a9475040f58c4e009c31640c398ba315c2af8c3e803b244407a801d146a2a440618add05da04445338153070a2522088c0f51222030c56e82ed15220da407a801d146a0a3c4c481fd15de100415c8e2d082a043434f8f710d2a31fc0758ccd1be2271405181710f7604446e142ed95222bb42a78af101ea007451a82b905220a64533898902a60b544a485f915de10046358005070e271213fcc6f1b1d030e48880f51522030c576827f15e20da400e8a3505720a4420b8a67164a049c11989fd1c1e0a644c4427f95da007451a8a9114ba09fa061c0f51222007451a8e6305da030c57842ed81ea007451a835714ce0a3c4c481fd15de100463589c502a625241768387843a27f200ec23f152228d407a8911072a2b741d5815312920a5c5768295131200745698f070d2631dc74089fd070e08741c5401d875a00744fe43ad870e0af41c543ab8512299a1cac395052e2bb21cac28906ae299a1c5c9c5057203d405580b302a60a544a4898901ea10140428af104fa1a7c34a8f0702762b4c12482451afa16d40e08b5084fb)))) (q (q (ReplayFast.packedGroup 6 0x106c00142398806000a10dc41d0005054e0a98002840f0e4400141e58872000a0efc437000506e6202800282eb000c1888a1682df0e340014169849e30aa097c20100b502b61a880ac823f1cd426341099416000a01ec4ed007a139207dc4e901d3050423d8626801b1c94006875e818f120c2a840b58d0a37c2025c3a302dd01066328df08043049c16b8041016a00841c8843701f6042402580c7044e08a401b8161026e06e444a82830a4e1b2c60c8c49049e03a2063c391086e107c11380bf859a35dc31f84990b0a1baa025c12705ae00841c880fb021210dc05a8041018e1b4402580b312a208ac6d2818d0e8a08e405f80ac8097031c16b802101f610dc09380b5083e324c166804b0c7e0f5c3008498818f049c16b8021072203ec0848041018e02cc4a8822b0e8a00dc0b040c79926087401082d700820e4407d81270212149c62880c7053600d462440fb85ae00841c88127016a0ef42fd82070c4e11ec0dd84e88043049c01085fb01e303c416b408781aa016a021cb5f03c23102010c08701f6011416b803f008604dc04680410032107c093843901e2069c20280210c120484084811f00ce15c4306411f843e047a090c12f033204842a280131a6504be2938c5107b6031a07dc08705ae107c093843900b203ea043c2d702460b5c20f812707ae17ec39b804108720bfc01080fb0126107c21c84050a4e31443d0808702420fd41118c6b05b504862938c51010e080461c411f8a4e30646288b631766021c1d4811e81f704bc065404185ae049c07b839b0e6e0104014835b0241010616b8403024e0e6c07d804102710426276803d021105865a28c19055a3122084c0e7053e1392074cba3184e308c124861d146d039e276803d195102fe08483ca80b723dc02d88b5017e105c15c80e911ba0b0c0738915059607f4489829111d60a6445f85c305c6242c46683ff0ace39a409e891101d635d46938cb3118605a40f240e781d2237402d88b5017e039c47581df1186386c200828f1c1222fc349824c81cf02fc15c805b116a03a40ba88dc817f245c05f80e70e022442073c2c3122e02fc042891301d2237416a821b122a1ee446185d1053222fa05fc91711d602fc1488912817f039c48880e911ba016c45a8785058607f40c18915121a1ee420a810d118602fc7b888cd01d63a3c0b040e981d20a5c47b40e991ee244c16180e9122e021414488ea81d303a448a89130046016c45a841711ee244415a8567119a0a5414488bf11d6087432f88c281d33a7c47b40e79bea22d4161888d119a23dc14889130306000435088c301ce02dc35540e7856e38d202dc1530585000e07480030046039c02d42ab882619ea100c2ab003900f61c0847f08fa11ec26d84d9033e07140dd803d166a30745fa8be10062351435486e70de2152c60f820118160d9c1b28bcb070a306a100c447089632dc6588368807b11f4128847b08fe11f41b38365007a00cc627836708f611fc5ca8c0504022fbc35a8cd91a8a314201ecb1d007a2cc21c2c49d040234ec5b84381838a11f426d811686df0f347b141e183c20d4a01ecb4916962cd45948201007a25c2128cb4518320944615436980ca37221b1cc0d16760944610435385b626c2108c67d0422183219fc3ff15150cce6f88f1507fe280a198c4830ada12f2197c41917861f2c0b7430b9a920cec0e3425584aa102a16dc05d138d08ee624823b187104be0978cd5022d0a962fd81270f1904be20182d6822f306461c82a71689042e1528d2680430fa409383e706160f5c2fd8403006e045c085823307d610dc16d80cb0c8200840978e0f1ad2089a010c127046615c41978f430d7a0a940e08020865f338c70b42db8616042c201812707d20f9c1eb85fb07aa08cc09b8e79054a3d0c689808d1a02004c3998d3281cf0c2c16d82b905ba1b8478280e684cb2d1461582a1189102a613280a8865b106463b86031ba1007e047801f01150cae2a2806685d73dcc7a5872285cf0b9c29b82ea864f058c2938cb50592053204ec41b013a1d6c688409d813a1d9a136c58b0c15095613683270bb22a020d3c12302dd017612a81150dc231fc02e89cb05720a4414b89ab1346054c16a8a5d1266086c00089c91ab2064202ec1150dbe01746398d8f1382095400c81651265017608a89bf118609541ff82b90fb21b7c3708c730d2a363c78a813d1382029c052841900ba054c499405d98e6363c20b8b251c0e365c02e85930bae069a194ca9303fa2862193c5dd04d90c9679a860c86470c440ca4321855608dc2b4431f91421492002c2b900090c3602281a485e3309c61a824318290b4e20186b284df09bc60442c1863e1302159c31f09890abe18f830c806b12fc01a42ad866200d2041c08300690206040803485570e2401a42a7865e00d2151c32d00690a86195803485030ca401a4253864e00d2128c3250069093e191803484870c8401a423b866600d211bc4bb0069073e0e78c22823711fc178401f803e046a076c4a701d9080602f820083a315ac0e8423188fa0aaa10dc5f90615085e0858f5683fb07f4185411d880204720a5c2c70295078e15a81e283cf100438841df8802077a0c1c1e705ae17cc255836f024237ac2c6818314322a543b68a8a830737ac2c68dad003a164416b85f309560dbc090808503ce) (q (ReplayFast.packedGroup 6 0x3c4188844281f72fec6198277035225ca00fc0c7016a30640218135026e054c14a801f03b20ef40d383930aae0f6c188854508ba0dd479684d3091a16ec07d81d100b602f450089f70eda277a00fc393018e04dc1ed8043026a0a54095801f0a8a150429e8021015e08647968571044a370c090412b8086005c2b8817481f72de45b38b8b172200ec24b81a905e902d609a80430822008418881350086104409b812b0042022c1ec8f651d6609e413a83f1041e02d206fc0e317ca0aba05ac1ef0d1902360d089728113081c07d84ec802f003c00b80928087010c044808d02d200a406f80b482d304d40de8002816b02440108287038a023409b81a5033e04d41df80b5183205a45e88baf1846371c5fe40b5808602d40e281c10c5502d605a80430122064a0e0c1df0d95064e010819300df29a40378a92837b077c14a835d13f505ae1278c48816b022404682350052010c09b8091034a008409a8153016a05ac0c9c207026a0b9400e817d846e31220b5c50507b6252c56a83ff040e2a4c0ef82950cd62bcc0b580bf01662544113416b809a0c6457a834907b102d602d8383034a0f6c03d83c702fa05ac5498ad515e60ffc103801d1af60d4c05a81711d6905f610382e482d70f1c0b58a8b152a165c6248e7f046e0d4c111801c82d70f1c0b58291039629aa0b5c29114c1010e0218c3881bf0874219406f851228da021c09100b608041c98137011a06941ed806f018e0084044813501be08d40be82230052012c0598221050e06fc0f58d9506ea010c1518b5517e62f7c608816b1825010e0218bea81bf149c06f82df0f420a5c35740df87aa2ec45ea81c3037a2fb4600824504ce2832037c05b01be060c14a838d018e04dc048808d034a0f6c010815300f6007426f857b044608840e0862b0a52174c03781d1032629b454b82891475074649d893f051224f20c9c4170c961dc43ba86950d4a374473780d5066627b2037c0b316b2063c0c98a5100dd037e0c18295071a054c06f8af7129a2a540e881150a520cb436f40df8122023409b8557025e016c0c180c7004202240a9807b03da037c49f8eb1192a27b410e89b081bf067c03d82b905ba1b7c37086e30d2a31fc34380df01c2025c05381bf1b9e14245f48295080232546448dcf04822ddc2c885070d5209743678593127507b602d8a6d152e0a243dc8a3b139602d411a817105921b5c75241d195ee253454a8b071b2d070606384df04123a720bec17d05ae0bf408b8127094e05f40e284ea82fb00840be84b71dfe04cc078417d88f6049c23f84a7007a3d3c746412782fa3bfc0be812705ae031c15481c103da129478d80e71d72085c0e841c1855205f416b8295056e0c6c1ec83d3026a0e842e3825d069e0704276434f852a0f4c1d08cef0f310c6e15b84a501ce139c0e8c09103a20d3a154c17d05ae031c14a83930636079409183eb07a619042fe82a90f390c6e1c9817d024e0b5c18d81ed094a190427581c104b907b614a81ec86370e4c14a84cb043204d41a781d103db048c1e941d18c823caa0bec133034d049e09381a6818f0ab40f6817d079e031c0e8812f174a2a4a156c2ad00b507460ea803d07e210c2063c1ed02fa0a54063838d03a10ab614a838d079e07b40be850503a2031c1008ba51cbe2bca063c311018e0ab20e8c31b08f2074401e851f09fa3b12156cf65026a033a0eac295007a039c2aa40c787420fc41e782ad03da05f414a83111d8a33fc1e48135018e02440ea817487930c440a883c909dd0ab611c839b055a159459543cf83da05f414a82d707970e3461742e982a624fa0f6c153052a0e340f6894d03060a541c681ed15ee07b414a838d079e1b7c08a8a9483db0ba40f68505058e10046e7844d07961d821e7cc731b2e0f2e294832c85d3060c2828e5f152d07b60a98e61127d05f602d83cb0aea05f43168393026a0a542c881e501e2069c25882e903060fd42b781530a0a0f3c4a68af703da0cb434943cf8b42396c094417d852a07941fa83cb026a03c40be8137079e0f6c1c9850507be09741f08a390cd628621f0c393079604dc0be83cf07b604d407883df04ba15d40ba83d505be166c2cc8ad687bf120465a43db87360eb21eacc35188a0a8c60a43cf879604d4022848316e610f41d843cb87960f3c16b8cd0879f0f2c14a81510ad60cec76581e487970e2c08b41d588f20752172c03d01ce0b92025c04b181a30241298c0e8097012c610824f1865012e12182a31845000e0258002817f02fc00141218242000a197c32f000508461088002878f32cc00143b99a36000a192c32500050c36186800287633de400141a7834e000a193c32700050b9e173800285a70b4c00143ad9a2e000a04ec09d00050c8e1918002865b0cb400142eb85d6000a1d5c6b900050e56507800282cb05940014195832a000a091c123000506960d28002872711c400143918ac6000a1bcc37900050c4e1898002800f001c00141b38366000a1c6c3c7000507e60fc8002836b06d4001438b8dba000a1c4c68f00050e1639580028703110400143698c26000a1a8c70500050c161c9800285c71f4400142db911a000a16bc43500050b363df800285871a8c0014085810a000a15bca2d00050ab67b98002853f34cc001416382c6000a14dc30500050a5620c8002849b) (ReplayFast.packedGroup 6 0x1a5443386a50296051a031ca9300a3005c1ca82b900c2016c02880670556155c031406785722bd4030805115ee01960e5819080a3054c030805b0aae253c15c841304fe1ed44a98065080201444bb81dd0cd6396c36f85e30bbe11bc63984f10c9101964a98e27126d018e15c82dd0dbe31cc63b841513ae38ac08283c100c62bcc6c78af680c70ae416e86e118fe1a5433986df0802396c7108df11b9e05741f2846f014e1464279873f0a1d01860148000808708e407e8f32807f005c1c7809103d1005e1038016807730ac0b58c18802f00a400b803b02aa00fc02582850c5500fe01d801702a600a426f876507560cac031403b805200fc021803b05c63352021c0730ae20a7a01fc029019e032c16182390df9007e549893f1dba2a5a00bc029002e007c01f807916d200343b781c6807f007c03280cf008a00fc00b80290602121c11180f118c900fe00b803f00860714033404396b22d5c1408b14803f005c014803f003e012c0e2803a803f00041268351071a007c0658285021e088c1da81bf008631940c786d50bb202340f08c4a808701b45ac4017808600a400b80b5003f1d9408b4017808600a4000803f009600ec09a801f01be374c034806105060d5c00b897280d312a410f8198803f010c01d81370096007c25484eb08f602a477f83bb01360bc200fc043007604d461c802900020184141826f0486007c7b48a4c80c3010c02580290139010e61c8029000201840858043019e0114180809300d201ac0ba8070821700a4021898b019e0114180848701e305d41b64071839e094c0d48bf680c3018466b802900f22da437e81ab049a0d440a9838d01e2262c1b68373075e04e41698f63026201c4085812a81e32f2c14e80590601010e0218cd2813b12940ba84ea81370b7c14c87a0807f03c401f80291abe026c04e40f181e200ec37680ce81e300a46af831d0e4a111c67480cb013600fc04e4029830204840bf879501e23354014815305fe0b6c79a836d1d1a193c14f4029824206040bf82fd0f2a33540788029004212dc1b640f185c606040908b6900521e541b58d4b19a20ee4078818918ca2d847468f2f05bd06266688d4b16d2044474640f1824200840c082fd005212dc6688cd5040e00642bd80f10a5204044a58bc915e9060600182070242045a0bfc20705ad00a609082e3040e000c0148e9d09be1e5406540298006048410382e30052032c0bdc7950c5900a616183e90242008419782070bee000c1f580c70032134c01485711cc60a7c0c0817f02f6087c79a4181802a25e44b4828912e504861c780030406060426a838f05ae054c19d8b730756048403141818006126a0bac29d0e0239220b4c73101aa036458d41598ab619220aac0450da61d7c2dc830081a3124c261873501a1053e1268376828308ac33f8228825708cc03c8d9b1da104862a28f34815306e423940298ae2137c01480a90449044e3ca824d06ba01f2033c06716b103ee61c8b45050230aa06fcb5916aa090c5ab408d811a2faa05acc4918320a8c61c40af888e050401e40a5894600f204ac24d03c902361518bde80db2d541518b5e80cf2d5c1298b5e80cb15c4031cecb058500ee1b1803b1666090c59b405f894a314a021c4a50af2010c61b8043094a30a4140824316860dfc60b4043894a15e40918d2d000230ac61c83c305022f6409a8b4480770d8c14082a7181100e602f87428053055c12b819c803f1c2c5e24003826e04d4021801100c20ec41ec8f6500060e8400f80290076022c6a48be317ee123c5d184111d6609e401c826319e2075c303845f184d00a60088137061a0efc09b81350022010c03083b10462007c0148b9f068e031c5ff8bbf17fa2fec2338063092a157c03382af0dea1ce41608293056500a609a8043002201847b283a107b20ec41188003008a04dc1df81b700d610447598279012600a41318cf103ae025422f825d00da2f445d78beb00c6038c032406d80da2e745d881af048e1ac2036c49500ce2ee45ea80390c0d019e03180de80cb33940ac80390a4100ee00881370619007e0218011026a04dc00f803a80c30114036833d012500ee0228295077e00ec049847500da08c45fc8bc51746308c0fa8c2680770cf42478bc50a3a2e8a00fc011008a010c09a8137077e0c1c03284a1076208c400f8bd1035200ec1a382af018e2f3c37a8bd30e72119c2af82b280770c1c1d8802109162fe4125825d0c5a186200fc011026a0c1c1d882310942019409b83bf061e099c0c086f30dee098435d81130312038c1584011803e004409a826717b1007e05a8c04802302d4602813517b2056c0088c19026e010c09a83bf00c200ec0108bb3003e019c103805b03b600744b98035014a2d7a033c20709da110c0748308807701840ad8011183204d409b83bf06820d2c001808b012a007c5d18baf09420abc6188cec803f00ec2be401784ce09a45eb4011803e02d4021813506e21fd40108f2d00222fec13b808d17d1004609a8043183202d4063801f06e200843fa8f2d002e02bc07d813707b604bc1c9813506e2010c3fa806d01260044796802102a60a54078829f0c82019c105821302aa087c167814e81f703ec1518bfd1882310c5f58b5f03420b1200fc0b5008604d400f812102ea008409780fa8243007c0218135034e))) (q (ReplayFast.packedGroup 6 0x2a2c6ab87690ce204fc051876d1432362c0758005003a32544d88037152e086c01f811b008e293416a85d11d91011e01f8153127e2a5401c8a931516355c3b08c770eda2864716800102de0c44093403f82a624fc002801d00b62a5464a89b115161db450c82c900722a4c6ab876118ee362c075803f1b0229347168001000601160b78150807f016c54a8401058e00e45498a8b1aae1da4338813f01461db450c8d8b01d6001400e8c95136230bc2f58005007230bc02d8a9508020b1c5498a8b1aae1da4338813f0146007464a89b10eda28641648037152e38642c4822905b2324201cc2e900b62a5420082c7006e2a5c0428a4d03060004716869f18fe18c42c88415021a3dc40758005003a32544d8862d0c4e03a40d985f109d23c143dd8a18806f016c54a82c70802001400e8153127e325475889b113da00dc0fc80011d7629341688c93143200e43498761027a09243184039882e31dc639822d1ba23c0c3238d97013213e43328166806f016c54a815315161db450c8037000a007464a89b1127e105c01c805b000a007475889ed0626000475d8c93149900e61638401001e013c09a825103a62f2c51f4037800a007402d8a9502a632544d8893f106e2a4c03381c90002286418981f9046e003c0278c49026a008c1284017806e005c36180d9163900de00b8b4e806733540bd402d826a003a013c367040e01e416883650281006e0b782d680270b3400740118006003c1a0833d06863064624846b0026174c258824d02120b340dc8005026e02440a980110036185c30e8c5107963c946798c4d064e096a008c0111891006e007809117b2262c00d8c0503360214030401b892e099c08f8bcc8027003c1a18c4906820244315861b131600460d48c0500260842007c02d189200b40188027001e00ec1b2801100d20a14141862b1c7e006c629402d801e01ac0138031001e00440008037040e039c3108c51007e070c0cf803317b230644bf802c806f314c0538c2a806704dc0074031800a04bc61c4027801e04dc022875f0602121c6288d13004d00b65f780b11765009e5ec8c05189207d45d9400f801e003607d8117001a08ec5a2400d801a0b5c66a400f97b2003c0b08b451892009c6298c49054230ac0898b69049a0d941b3836d18a22fbc6278b9508d215fc0d8802d00d230b401b402d89262f64602827101a212bc0ff86b7030a1c4c29585e6804f2d141508c2b06ce12c40e08b9516d201e418e836517de30146278031092e07fc02b400f801e0c1c1288c2517b2081c0198001014e314c07384a5004e188430b8c51030e067c5a28b63005a0834133816c80670ec402c8f3c801f00cc0078b4518560d9c5ca804716c6034c02d403397b22d146158367172a1d7c60c8033007201e43928c0506ca313c0ff849d00af056c02b80011abe2d8c0698097018205cc3418107031500e65ec820700461d7c30b8367172a129c1df8295015e11ec31084e918a60f5c616819f074606ec6028039093e08fc5c280ff176502be1038c51015e314c221819f02da2d1460c8033040e008c30b8267041a03b45f740af840e396401140a9847218d2053c3c317b10276253836e80fb161c24383f300fa0e9204dc73102d22d3406b8b16812704440a0408d8472039203dc24d072101ce79a87a680e3001400e406d822a3274744406b80061d92034c16f00f1018e549898315e501864bc8051925e0bdc4c7401b8002001412a8237003500fe1a584a5015e13a2014c0e7014a38fa011c4a70079006e53485e515e9005e36180d501ae2c62002c051000a005c171803f004613741c780291de218ac3ab823d0b2212c400d83b307ee3524243813908ba178413d857b035614146e985a080a300fc0028017071e0b6c19a82248037005c002838f09ba0d5409a813700f60b8c11e862b0962174c778810907d600fc011812302a6018402d8029154e330c045805109123bac2a283750e6608945f780a10146018c0d7801a80c7036c031897712c202f44984063925a02f44af4051800a005c171838f09ba08f431584b10eae042401f845d0bc22b440648224807f001400b84dd01220e3c06582211d3a121c3ab815305c611741928b728047005c00284dd071e00a40118091007e3a74065862b076604e413d82e30615008e030805b000a008c0318a9500a202ac4e4898d00d23a0410f8a0080d3005c00284dd004631dc36f8a2b051e28e45358e9104d61d5c1704063800a008c54a8051002e0014011806100b604241fa8f150d261a5463b86e11d0238d451580b7053e3bc42a2870713c501460a9800500462532002c153002e0e3c02882b700c625340318017071e014415b8af300d2018c028821b002e0e3c18282b705b6018402d80051406207c38089ea80d30184031801700a2086c182838f056e2ac454e881f0e02295a031c05100c601a454982c7002e086c18282db00c2016c4f68a8b1c4a0e6440f815f1362293450c82c905ce05e412c406980c2018c15d806500c2018c20a801700a2086c18282db00b62b544ff8e251c96271c34f86951db23c1c0758a370592088c4c5828f14d205341734063802e014410d830502a6251417481cb129501460a98051127e018c028801700c201a41ca8a9480d32a5c033c401058e10542ec82f31776363c6b087710eea) (q (ReplayFast.packedGroup 6 0x31dc34a8c7f1c5a00040358af5000e2bcc0318041080237c4644838101d6028c0378ad504be0ea46a48c18800f06e415b8109000d002e006894b00320054131800d00e2007457982bb05ba1b7c005800114ba01ac57a401d802a0034038801905960e1457a8073004a02441a9401584c6003400c8071002a005c51b82b505ba1b7c3708c770d2a3c1c56a801d15e6058c57a8f030202004a00ec00b0702000200bc00d12950056006894b001a00641a98a371df21b8463281e313fe172c0488af4801b00ac006800f002a005c1aa80110095005e00c8071005600340078095024601ec00e81b318720fd415c8aa905ba00043708695002e275c0438f14802f0ae416e86e1129e25344a284130556177c2f1866b0a0e0e640478b2e802b003c04a801509ae016414d401580f601647b3862c801b00ac04a812300f600640388135026600340348d49002e00e40c182a5007a138c19d808b1a5a00542e98050807b01ec11e83d10c5500e603d8d490202007400080390c5a1d5c06184871ece173c09680491b86009a01cc09500f63524006801d09c606cc26b805b05362cfc5d68be9009200fc0d682451b8625a200bc09500f63524006801d055a120c01e809300723904098801703ee3cd402a8ecb067607c2034c02b003204d40068101012a0074038835503660e2c0008c3900b70fd415c82dd0dbe31dc6398e2b00d2253c335841302b1005e00b805a800b00140ea409d800a04ba04dc32100b502660fd805a812f00140734093800a340a048c0050cbd023e0bb805a811b026c02d408b849a1f2a044cc6b00b50216740805a8107325402d40818172016a03fc0bb00b501f6055805a80f302f402d4077849a0df202bc0e100b500e600285228067035c02d402d800a27a2015c16f001e04d403c802b00660584128807705dd00ae0b7800f03be00ac0b0809d04a100ae126805b000a05bc00781df16d201fc01680e9184a1d7c0158131089e00e403e85b5075e0d7c1ac83610cea2d140ab8b65010612a4267809300ad00e61318039033e29ba03fcbcb00be189a03cc16f001e04d409981df00ea0234019407582de003c1e6825080e7016c57a8eb113fd01ae63b8f0302020c4c0074069929a3c0c57b4047800a011a030c00502de018418882d7000601ca033c091007d00b60168264807704440b8803a804708e4011406182de065a02fc3390225015e002825a809f05bc08c404d82de12e2025c34d0095010e1ce8042807f0014115403d8472331201dc005045100e600280f4806b04a402d4029801e040402d80270b96272c0a9894f00ea0c5a013c005044d008e0d1809f0759006600d8019003b09341c6401980522934011800102a624fc20a800500b600644bc8383003605bc0418a43164227b405b82d1004e007401a8089094612a40a04035807635f4019401d800a007400c8979006a13b4624402980522a5c011800102a63aec49f4029804600040a9893f082a00644bc838300b600a416c89ed02de020c5214029803600141c4822a804705bc00c897900360084526802303fa0a2c50c40238042017c5264019803605bc0118019127e001c54b84170071001e12681b9000a001c0c185cb009a00a40018369044e02b41e680be807305bc0118019127e0084526824d0706016c00d81b9106e00e40fe837914322a2c19f82bf045e3c1c349869718ee1a443438149028e02ec05c810102061be40da89b10252073407080810cc61b6437f83971eca1b2c1eb403982de008c00c893f0042293454985db1c0e1dd43528147006f040400740238002054c49f8415000200140b78383003606e40118a97006e2a4c0fe8a19007229342d48a8b01de0af46828f1f073a07cc30a4039803606e401c8ac5161e06d428a84cf04d500e602d801b03fa286415f83830372001409480dd016e02f44f682d1031a09f434f86951e0e04ec54580eb084a0cc4682403780b6006c0dc8005003a363c7588ebb0eea27b452686a504f9008e02d801b000a172c4f680bd01ba04a40b18273149a00a400d8153127e008c54585a9103e0ca2011c01b16de28641468d7d1525006e011816f00b62a5420082c7009e00fc00d83bb0b2232243b48671027e028c11c83b707e20e7c02b8023000a007464a89b101960244045808f00d6028200dc01b0002013c01f83a7000a007402d8a95192a26c401c8a93058e10040a9893f082a00dc526828d00c2286408e806912f100de00d8001007e08e40338153127e105401182fb05f200dc54b821b152a016c07b803d00d6228418f82ed073a154c0f3850113d901ae00280cd0451019e0b780228037008c00d803e80af013c011803f00ae0b5c1a283da80af015c526804f007e0e9c002801d00b62a5464a89b100722a4c16384010002019c0a9893f051a105450c811d00d305c477a406780ae29344bc80618072017e1498a9280af013c01f8039006e2a5c10d800502a60b542fa893f1d8e000420a803d16d63c34273404f807e00e45498a9501d603f47428599143100f60a9893f0046001400e805b152a32544d88039152617440488a1903a6327a011c03f000a007401c8a93006e2a5c10d817d01ce00f4052802300fe343452680010bba017a01fc039152600dc54b8005003a00fc11b80478052312201fc05b152a100416380391526) (ReplayFast.packedGroup 5 0xa98003127e000c005800100e200340038083052e017449d800919260012004c00b000601c400480310002003400382971276020c02e840105720b743358e5b03960e1c37085050b222514075869501f2010c1dd8f5b1be20be4051854702ae00ec66d84b1029d0026005800102de0022006c00b03720424004c2370011001e001894c800b0a44001893c8003000c0058007000a05bc00685db0bb20004010893c800b002c0068007000a00042ed80310ba6000c181893c801b000c4a740058016000c0028007800624fc001894f022a002c00186df18e6363c00080070a5200340b7804f127a0074144893a801b002c0018021052224f2003c11500061b7c6398645129d00162ec894e8007000c00280068013005c02340078166001c01a8b62800f00a400b800b013a0ae4353811518ee31cc0ae86e10dc601c41a98dd11e06365c70386950d0e19bc03e8099010201fc071852b0a5a175402b809b005e0cda002c00302de001415b800705ae0c4c0c78ad900da0062003c003000a02cc0b782b70002019c003800b002e00042ec8edd016e023401f80270c1e0f741368986800f005c20a80030166050c0c78b59162a00cc517801e800b001c0b782d70036005c038835301060012003c2cd01e626e400d800b00ca0174002cad707fe0222001c019000606e40848003001a193400280070001001601b8e2a80070034001800501e6003c00b800b0012025c624823700e1001600685cb000619340028037028a01e4500800b039627da002c01700160e6c00282d7015204040a28079004205f4148802c800700340a1816f002203cc188800305ae031c022838b0f4e03e423e85fd00123cd402640118016003432686a70e1205bc15c84151c6a02dc450800f0012154c2e9837b00ee0314183831506b601941e2802315ad003e005864d010a0ae40328a00801b002c01286a718ee31cc0068f031ba2363c08080b701e60c8c007400d801a00943538c770286004c0b7801501e638ac39d8101016e30e40ca803300222d1200ac06106220052009c00b15b21a9c63b809d001e040461c81471c56077c09a83e301e601d43aa80211e82014a006c017004a1a9c63b814304720b3400981011c5603cc04a80210736000c092800d02660014132805f05d50096012800b05220a5c353816514da170c51d402580160a4414b82990572045436f86e10d2a009456c8a6d1476263c1ff820511290096005827f00d6000200ec01700060c440938044802f185c0054015821205bc0ca82151d95003608081331c560f6c000400b82a600340058a690032005c08a86df0dc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21877 : (runProg 6 (evenMask 217) (s21877,get4 s21877 0) p21877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h44 h64 h72 h76 h80 h92 h96 h102 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have good : Claims4 f s21877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z5557 u38 38) u102 102),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7615 u44 44) u108 108),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3041⟩,⟨⟨Z154,(R (R Z4616 u38 38) u102 102),Z154,Z154⟩,⟨(R Z1409 u92 92),Z5704,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2553 113),Z3385⟩,⟨⟨Z512,(R (R Z4858 u72 72) u96 96),Z512,Z512⟩,⟨(R Z1761 u102 102),Z5849,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2720 113),Z3668⟩,⟨⟨Z936,Z5376,Z936,Z936⟩,⟨(R u103 Z2029 103),(R (R Z7136 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u49 Z2908 49),(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4490,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1234 88),(R Z5605 u96 96),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2420 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3080⟩,⟨⟨(R Z244 u77 77),Z4712,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1477 29),(R Z5739 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2591 49),Z3463⟩,⟨⟨(R u76 Z545 76),(R Z4888 u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1819,Z6766,Z1819,Z1819⟩,(R Z2783 u102 102),Z3760⟩,⟨⟨(R u28 Z991 28),(R Z5432 u96 96),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z2121 109),Z7248,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2969,Z4194⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4528 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,Z5644,Z1315,Z1315⟩,⟨(R u49 Z2500 49),(R (R Z7818 u44 44) u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z323 u39 39),(R Z4798 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1507 29),(R (R Z5759 u38 38) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2649,Z3525⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5262 u96 96),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1851,(R (R Z6863 u44 44) u108 108),Z1851,Z1851⟩,(R u103 Z2821 103),Z3820⟩,⟨⟨(R u88 Z1028 88),(R (R Z5475 u38 38) u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2205,(R (R Z7355 u44 44) u108 108),Z2205,Z2205⟩,Z2990,Z4262⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4588,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1359 u92 92),(R (R Z5673 u38 38) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u113 Z2519 113),Z3320⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4833 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5805 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2673,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5339,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2007 103),(R (R Z7019 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R Z2862 u24 24) u64 64),Z3873⟩,⟨⟨Z1114,Z5516,Z1114,Z1114⟩,⟨(R u45 Z2298 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3012,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4446,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1175 88),(R Z5587 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7734 u44 44) u108 108),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3045⟩,⟨⟨(R u76 Z175 76),Z4652,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u28 Z1414 28),(R Z5714 u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u113 Z2557 113),Z3399⟩,⟨⟨Z529,(R Z4866 u72 72),Z529,Z529⟩,⟨(R Z1787 u39 39),Z5857,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2745,Z3716⟩,⟨⟨Z960,(R (R Z5386 u38 38) u102 102),Z960,Z960⟩,⟨Z2049,Z7143,Z2049,Z2049⟩,(R u113 Z2928 113),(R (R (R Z4015 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),Z5611,(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u109 Z2424 109),(R (R Z7780 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z259,Z4726,Z259,Z259⟩,⟨(R u93 Z1486 93),(R Z5744 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2605 113),Z3488⟩,⟨⟨Z550,(R Z4902 u72 72),Z550,Z550⟩,⟨Z1825,(R (R Z6805 u64 64) u128 128),Z1825,Z1825⟩,Z2787,Z3764⟩,⟨⟨(R u28 Z998 28),Z5444,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2156,(R (R Z7264 u64 64) u128 128),Z2156,Z2156⟩,Z2975,(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4538 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1323 28),Z5650,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u103 Z342 103),(R Z4811 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1531 93),Z5777,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2659,Z3540⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R (R Z5281 u38 38) u102 102),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1860,(R (R Z6880 u64 64) u128 128),Z1860,Z1860⟩,Z2828,Z3826⟩,⟨⟨Z1042,(R (R Z5479 u38 38) u102 102),Z1042,Z1042⟩,⟨(R Z2212 u44 44),Z7365,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2994,Z4286⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4597 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1369 28),(R (R Z5677 u38 38) u102 102),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u49 Z2524 49),Z3327⟩,⟨⟨(R Z455 u77 77),(R (R Z4838 u72 72) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5809 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2677,Z3620⟩,⟨⟨Z883,(R (R Z5343 u38 38) u102 102),Z883,Z883⟩,⟨(R u103 Z2011 103),Z7055,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R (R Z2866 u24 24) u64 64),Z3878⟩,⟨⟨(R Z1119 u24 24),Z5528,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2314 109),(R (R Z7539 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3023,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1181 88),Z5594,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z2386 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3049⟩,⟨⟨(R u76 Z187 76),Z4670,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1420 28),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u49 Z2576 49),Z3427⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u103 Z1796 103),Z5869,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2762,Z3733⟩,⟨⟨Z971,Z5399,Z971,Z971⟩,⟨(R u103 Z2064 103),(R (R Z7152 u44 44) u108 108),(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2946,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1278,(R (R Z5619 u38 38) u102 102),Z1278,Z1278⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7792,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4768 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5750 u96 96),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2615 113),Z3495⟩,⟨⟨Z564,Z5207,Z564,Z564⟩,⟨Z1834,(R (R Z6817 u64 64) u128 128),Z1834,Z1834⟩,Z2802,Z3773⟩,⟨⟨Z1005,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1005,Z1005⟩,⟨Z2179,(R (R Z7275 u44 44) u108 108),Z2179,Z2179⟩,Z2982,Z4230⟩⟩,⟨⟨⟨Z87,(R Z4547 u96 96),Z87,Z87⟩,⟨Z1343,(R Z5658 u96 96),Z1343,Z1343⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z347 u72 72),(R Z4821 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1590 93),(R (R Z5797 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2664,Z3581⟩,⟨⟨(R Z776 u77 77),Z5305,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1868 u108 108),Z6956,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u103 Z2832 103),Z3847⟩,⟨⟨(R u93 Z1070 93),Z5493,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2235,(R (R Z7377 u44 44) u108 108),Z2235,Z2235⟩,Z2998,Z4310⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4603 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z5691,Z1380,Z1380⟩,(R u49 Z2528 49),Z3337⟩,⟨⟨(R u14 Z478 14),(R Z4845 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1727,(R (R Z5813 u38 38) u102 102),Z1727,Z1727⟩,(R u49 Z2682 49),Z3642⟩,⟨⟨Z920,Z5353,Z920,Z920⟩,⟨(R u103 Z2016 103),(R (R Z7067 u64 64) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u88 Z2873 88),Z3882⟩,⟨⟨(R u88 Z1132 88),(R Z5537 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2322 109),(R (R Z7556 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3030,(R (R Z4388 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4471 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1193,Z1193⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u28 Z3056 28)⟩,⟨⟨(R u1 Z206 1),Z4686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 Z1431 28),(R Z5734 u96 96),(R u28 Z1431 28),(R u28 Z1431 28)⟩,(R u49 Z2586 49),Z3456⟩,⟨⟨(R u76 Z541 76),(R Z4884 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u103 Z1808 103),(R (R Z6730 u64 64) u128 128),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2773,Z3741⟩,⟨⟨Z985,Z5411,Z985,Z985⟩,⟨(R u45 Z2084 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2959,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R (R Z5623 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z302,(R Z4786 u72 72),Z302,Z302⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5755 u38 38) u102 102),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2628,Z3505⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5236 u96 96),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1845,(R (R Z6855 u64 64) u128 128),Z1845,Z1845⟩,(R u103 Z2816 103),Z3799⟩,⟨⟨(R u88 Z1021 88),(R Z5462 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2185 u108 108),(R (R Z7313 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2986,Z4246⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4553 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1355 u92 92),(R (R Z5663 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3263 u125 125)⟩,⟨⟨Z366,(R (R Z4827 u72 72) u96 96),Z366,Z366⟩,⟨(R u93 Z1594 93),(R (R Z5801 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2669,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5318 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7009 u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2841,Z3860⟩,⟨⟨(R u93 Z1083 93),Z5502,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2239 u108 108),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3005,(R (R Z4333 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4610 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1404,Z5699,Z1404,Z1404⟩,(R u113 Z2549 113),Z3355⟩,⟨⟨(R u76 Z499 76),(R (R Z4852 u72 72) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1752,Z5839,Z1752,Z1752⟩,(R u49 Z2694 49),Z3654⟩,⟨⟨Z927,(R (R (R Z5364 u38 38) u96 96) u102 102),Z927,Z927⟩,⟨(R u103 Z2025 103),(R (R Z7100 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u88 Z2885 88),(R (R Z3939 u38 38) u102 102)⟩,⟨⟨Z1146,(R (R Z5553 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u45 Z2332 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3034,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4434 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z5570,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u109 Z2356 109),(R (R Z7616 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3042⟩,⟨⟨Z160,(R (R Z4618 u38 38) u102 102),Z160,Z160⟩,⟨(R Z1410 u92 92),(R (R (R Z5708 u38 38) u96 96) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2554 113),Z3388⟩,⟨⟨Z524,(R (R (R Z4859 u38 38) u72 72) u102 102),Z524,Z524⟩,⟨Z1762,Z5850,Z1762,Z1762⟩,(R Z2731 u125 125),Z3670⟩,⟨⟨Z941,Z5378,Z941,Z941⟩,⟨Z2030,(R (R Z7138 u44 44) u108 108),Z2030,Z2030⟩,(R u49 Z2913 49),(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1240 88),(R Z5606 u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2421 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z247,Z4714,Z247,Z247⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z5740 u96 96),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u113 Z2602 113),Z3464⟩,⟨⟨(R u76 Z546 76),(R Z4896 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1821,Z6770,Z1821,Z1821⟩,(R Z2784 u102 102),Z3761⟩,⟨⟨Z992,(R (R Z5434 u38 38) u102 102),Z992,Z992⟩,⟨(R u109 Z2122 109),(R (R Z7258 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2970,Z4202⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4530 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1317,Z5645,Z1317,Z1317⟩,⟨(R u49 Z2502 49),(R (R Z7819 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3211⟩,⟨⟨(R Z324 u39 39),(R (R (R Z4804 u38 38) u72 72) u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5760 u38 38) u102 102),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,Z2650,Z3528⟩,⟨⟨Z724,(R (R Z5268 u38 38) u102 102),Z724,Z724⟩,⟨Z1854,(R (R Z6867 u44 44) u108 108),Z1854,Z1854⟩,Z2822,Z3821⟩,⟨⟨Z1031,(R (R Z5476 u38 38) u102 102),Z1031,Z1031⟩,⟨Z2209,Z7362,Z2209,Z2209⟩,Z2991,Z4266⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4594 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,(R (R Z5674 u38 38) u102 102),Z1360,Z1360⟩,(R u113 Z2521 113),Z3321⟩,⟨⟨(R u1 Z408 1),(R Z4835 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5806 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2674,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5340,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2008 103),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2863 u24 24),Z3874⟩,⟨⟨(R Z1116 u24 24),Z5519,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2302 45),(R (R Z7532 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3016,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4447,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1177 88),Z5588,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2382,(R (R Z7740 u64 64) u128 128),Z2382,Z2382⟩,Z3046⟩,⟨⟨(R u76 Z176 76),Z4659,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u28 Z1415 28),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u113 Z2558 113),Z3412⟩,⟨⟨Z530,(R (R (R Z4869 u38 38) u72 72) u102 102),Z530,Z530⟩,⟨(R Z1788 u39 39),Z5859,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2747,Z3718⟩,⟨⟨Z962,(R (R Z5387 u38 38) u102 102),Z962,Z962⟩,⟨Z2050,(R (R Z7145 u44 44) u108 108),Z2050,Z2050⟩,(R u113 Z2934 113),(R (R (R Z4016 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z35,Z4502,Z35,Z35⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),Z5612,(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨Z2435,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z2435,Z2435⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R u14 Z261 14),Z4730,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1489 93),(R Z5745 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3489⟩,⟨⟨Z554,(R Z4903 u72 72),Z554,Z554⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,Z2789,Z3765⟩,⟨⟨Z999,(R (R Z5445 u38 38) u102 102),Z999,Z999⟩,⟨(R Z2157 u44 44),(R (R Z7265 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z2976,(R (R Z4219 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4539 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1327,(R Z5653 u96 96),Z1327,Z1327⟩,⟨(R u113 Z2508 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3237 u31 31) u61 61)⟩,⟨⟨(R u103 Z344 103),(R (R Z4815 u72 72) u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1533 93),Z5785,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2660,Z3542⟩,⟨⟨(R u80 Z755 80),(R (R Z5282 u38 38) u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1863,(R (R Z6882 u64 64) u128 128),Z1863,Z1863⟩,(R u103 Z2829 103),Z3829⟩,⟨⟨(R u29 Z1044 29),(R (R Z5480 u38 38) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2229,Z7366,Z2229,Z2229⟩,Z2995,Z4302⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4598 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1370 28),(R (R Z5678 u38 38) u102 102),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u49 Z2525 49),Z3331⟩,⟨⟨Z459,(R (R (R Z4840 u38 38) u72 72) u102 102),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5810 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2678,Z3632⟩,⟨⟨Z906,Z5345,Z906,Z906⟩,⟨(R u103 Z2012 103),Z7059,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2867,Z3879⟩,⟨⟨(R Z1121 u24 24),Z5530,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2315 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3026,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1182 88),Z5596,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u45 Z2394 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3050⟩,⟨⟨(R Z190 u72 72),Z4679,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u28 Z1422 28),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u49 Z2577 49),Z3451⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4873 u38 38) u72 72) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u103 Z1797 103),Z5870,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2764,Z3735⟩,⟨⟨Z979,Z5400,Z979,Z979⟩,⟨Z2073,(R (R Z7156 u44 44) u108 108),Z2073,Z2073⟩,Z2952,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4515 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R (R Z5620 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7797 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4773 u72 72) u96 96),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1500,(R Z5751 u96 96),Z1500,Z1500⟩,(R u113 Z2616 113),Z3498⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5213 u38 38) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1837,(R (R Z6841 u44 44) u108 108),Z1837,Z1837⟩,Z2805,Z3774⟩,⟨⟨(R u28 Z1009 28),(R Z5457 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2182,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z2182,Z2182⟩,Z2983,Z4232⟩⟩,⟨⟨⟨Z88,(R Z4548 u96 96),Z88,Z88⟩,⟨Z1351,(R Z5659 u96 96),Z1351,Z1351⟩,⟨(R u113 Z2512 113),(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z354,(R Z4823 u72 72),Z354,Z354⟩,⟨(R u93 Z1591 93),(R (R Z5798 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2665,Z3582⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5310,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1869 u108 108),Z6961,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u103 Z2833 103),Z3853⟩,⟨⟨(R u93 Z1076 93),Z5498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2236 u108 108),(R (R Z7378 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2999,Z4318⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4604 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1400,Z5692,Z1400,Z1400⟩,(R u49 Z2529 49),Z3339⟩,⟨⟨(R Z483 u12 12),(R Z4846 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1732,(R (R Z5814 u38 38) u102 102),Z1732,Z1732⟩,(R u49 Z2687 49),Z3647⟩,⟨⟨Z922,(R (R Z5354 u38 38) u102 102),Z922,Z922⟩,⟨(R u103 Z2021 103),Z7086,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2878,Z3884⟩,⟨⟨(R u88 Z1134 88),(R Z5539 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7590 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3031,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4478 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,(R Z5601 u96 96),Z1200,Z1200⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7765 u64 64) u128 128),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u28 Z3061 28)⟩,⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R Z5735 u96 96),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,(R u49 Z2587 49),Z3458⟩,⟨⟨(R u76 Z542 76),(R Z4885 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u103 Z1809 103),Z6746,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2775,Z3756⟩,⟨⟨Z986,Z5415,Z986,Z986⟩,⟨(R u109 Z2110 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2962,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R (R Z5624 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2492 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z305,(R Z4787 u72 72),Z305,Z305⟩,⟨(R u29 Z1504 29),(R (R Z5756 u38 38) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2645,Z3506⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5238 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1847,(R (R Z6856 u44 44) u108 108),Z1847,Z1847⟩,Z2817,Z3810⟩,⟨⟨(R u88 Z1022 88),(R (R Z5464 u38 38) u102 102),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2186 u108 108),Z7323,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2987,Z4248⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4555 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1356 u92 92),Z5668,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4828 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1595 93),(R (R Z5802 u38 38) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2670,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5324,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7014,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2843,Z3861⟩,⟨⟨Z1091,Z5507,Z1091,Z1091⟩,⟨(R Z2240 u108 108),(R (R Z7494 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3006,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z4611 u38 38) u102 102),Z141,Z141⟩,⟨Z1406,Z5700,Z1406,Z1406⟩,(R u113 Z2550 113),Z3359⟩,⟨⟨(R u76 Z500 76),(R (R Z4854 u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1753,Z5846,Z1753,Z1753⟩,(R u113 Z2708 113),Z3656⟩,⟨⟨Z931,(R Z5366 u96 96),Z931,Z931⟩,⟨(R u103 Z2026 103),(R (R Z7106 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2887 u128 128),(R Z3997 u72 72)⟩,⟨⟨Z1148,(R (R Z5554 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7605 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3035,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4435 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z5579,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u109 Z2358 109),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3043⟩,⟨⟨(R Z162 u12 12),(R (R Z4619 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1411 u92 92),(R Z5710 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2555 113),Z3393⟩,⟨⟨Z525,(R Z4861 u72 72),Z525,Z525⟩,⟨(R Z1763 u102 102),Z5851,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2734,Z3710⟩,⟨⟨Z958,Z5380,Z958,Z958⟩,⟨Z2047,Z7139,Z2047,Z2047⟩,(R u113 Z2921 113),(R (R (R Z4013 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z5607 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7778 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u14 Z249 14),Z4722,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1484 93),(R Z5742 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2603 113),Z3465⟩,⟨⟨(R u76 Z547 76),(R Z4897 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1822,(R (R Z6778 u64 64) u128 128),Z1822,Z1822⟩,(R Z2785 u102 102),Z3762⟩,⟨⟨Z993,Z5436,Z993,Z993⟩,⟨Z2133,Z7261,Z2133,Z2133⟩,Z2972,Z4206⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4531 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1321 28),Z5646,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u49 Z2505 49),(R (R Z7820 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R Z325 u39 39),(R Z4806 u72 72),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1509 29),Z5772,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2651,Z3531⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R (R Z5278 u38 38) u102 102),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨Z1856,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z1856,Z1856⟩,(R u103 Z2823 103),Z3823⟩,⟨⟨(R u88 Z1034 88),(R (R Z5477 u38 38) u102 102),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2210 u44 44),(R (R Z7363 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z2992,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4595 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1362 28),(R (R Z5675 u38 38) u102 102),(R u28 Z1362 28),(R u28 Z1362 28)⟩,Z2522,Z3323⟩,⟨⟨(R u65 Z446 65),(R Z4836 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5807 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2675,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5341 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2009 103),(R (R Z7030 u64 64) u128 128),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R Z2864 u24 24) u64 64),Z3875⟩,⟨⟨(R Z1117 u24 24),(R Z5521 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7535,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3018,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1179 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 Z2383 45),(R (R Z7741 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3047⟩,⟨⟨(R u76 Z181 76),Z4662,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z1417 28),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u28 Z1417 28),(R u28 Z1417 28)⟩,Z2574,Z3417⟩,⟨⟨Z531,(R (R (R Z4870 u38 38) u72 72) u102 102),Z531,Z531⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,Z2749,Z3719⟩,⟨⟨Z967,(R (R Z5388 u38 38) u102 102),Z967,Z967⟩,⟨(R u103 Z2061 103),Z7150,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u113 Z2939 113),(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5614,Z1254,Z1254⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7783,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z270 u38 38),Z4731,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1490 93),(R Z5746 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2613 113),Z3491⟩,⟨⟨Z555,(R Z5197 u96 96),Z555,Z555⟩,⟨Z1830,Z6810,Z1830,Z1830⟩,Z2792,Z3767⟩,⟨⟨(R u28 Z1003 28),Z5447,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z2159 u44 44),(R (R Z7271 u64 64) u128 128),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2978,(R (R Z4220 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4542 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1341,Z1341⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3254⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4817 u38 38) u72 72) u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1535 93),Z5788,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2662,Z3559⟩,⟨⟨(R u80 Z757 80),(R (R Z5283 u38 38) u102 102),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1865 u108 108),Z6899,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u103 Z2830 103),Z3830⟩,⟨⟨(R u29 Z1051 29),Z5489,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2230,Z7368,Z2230,Z2230⟩,Z2996,Z4307⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4599 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1375,(R (R Z5679 u38 38) u102 102),Z1375,Z1375⟩,(R u49 Z2526 49),Z3333⟩,⟨⟨(R u14 Z476 14),(R Z4842 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5811 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2679,Z3633⟩,⟨⟨Z907,Z5349,Z907,Z907⟩,⟨(R u103 Z2013 103),Z7060,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2869,Z3880⟩,⟨⟨(R u88 Z1122 88),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2318 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3028,(R (R Z4386 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1184 88),Z5597,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 Z2395 45),(R (R Z7751 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3051⟩,⟨⟨Z194,Z4680,Z194,Z194⟩,⟨(R u28 Z1424 28),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u49 Z2578 49),Z3452⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u103 Z1798 103),(R (R Z6724 u44 44) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2769,Z3738⟩,⟨⟨Z980,Z5401,Z980,Z980⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,Z2953,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4516 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),(R (R Z5621 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u80 Z2470 80),(R (R Z7800 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3183 u61 61)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z4775 u38 38) u72 72) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1501 29),(R Z5752 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2617 113),Z3500⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5217,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1839 u44 44),(R (R Z6847 u64 64) u128 128),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2810 u39 39),Z3793⟩,⟨⟨(R u88 Z1016 88),(R Z5460 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2183 u108 108),(R (R Z7291 u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2984,Z4241⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4550 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1353,(R Z5660 u96 96),Z1353,Z1353⟩,⟨(R u113 Z2513 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z357,(R Z4824 u72 72),Z357,Z357⟩,⟨(R u93 Z1592 93),(R (R Z5799 u38 38) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2666,Z3585⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z5315,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R Z1870 u108 108),(R (R Z6994 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2835,Z3854⟩,⟨⟨(R u93 Z1077 93),Z5499,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2237 u108 108),(R (R Z7380 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3000,Z4322⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4606 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,Z5694,Z1401,Z1401⟩,(R u49 Z2531 49),Z3351⟩,⟨⟨(R u76 Z488 76),(R Z4847 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1735 u38 38),(R (R Z5815 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u49 Z2688 49),Z3649⟩,⟨⟨Z923,Z5358,Z923,Z923⟩,⟨(R u103 Z2022 103),(R (R Z7094 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u88 Z2879 88),Z3885⟩,⟨⟨(R u88 Z1135 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2329,(R (R Z7596 u64 64) u128 128),Z2329,Z2329⟩,Z3032,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4479 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1228 88),(R Z5603 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z2411 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u65 Z227 65),Z4702,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 (R Z1439 u12 12) 28),(R Z5736 u96 96),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,(R u49 Z2588 49),Z3460⟩,⟨⟨(R u76 Z543 76),(R Z4886 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1815,(R (R Z6747 u64 64) u128 128),Z1815,Z1815⟩,Z2778,Z3758⟩,⟨⟨Z988,(R (R Z5422 u38 38) u102 102),Z988,Z988⟩,⟨(R u109 Z2115 109),(R (R Z7208 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2964,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,Z5638,Z1304,Z1304⟩,⟨(R u49 Z2496 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z308,(R Z4789 u72 72),Z308,Z308⟩,⟨(R u29 Z1505 29),(R (R Z5757 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2646,Z3519⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5249 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1848,Z6861,Z1848,Z1848⟩,(R u103 Z2819 103),Z3813⟩,⟨⟨Z1025,Z5466,Z1025,Z1025⟩,⟨(R Z2188 u108 108),Z7324,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2988,Z4252⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4556 u38 38) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1357 u92 92),Z5669,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2517 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3318⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4829 u38 38) u72 72) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z5803 u38 38) u102 102),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,Z2671,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5326,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2004 103),(R (R Z7015 u64 64) u128 128),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2846,Z3866⟩,⟨⟨Z1095,Z5508,Z1095,Z1095⟩,⟨Z2241,(R (R Z7500 u64 64) u128 128),Z2241,Z2241⟩,Z3009,(R (R Z4335 u38 38) u102 102)⟩⟩,⟨⟨⟨Z147,(R (R Z4614 u38 38) u102 102),Z147,Z147⟩,⟨(R Z1407 u92 92),Z5701,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2551 113),Z3372⟩,⟨⟨(R u76 Z501 76),(R (R Z4856 u72 72) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1759 u102 102),Z5847,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2713 113),Z3661⟩,⟨⟨Z932,(R Z5369 u96 96),Z932,Z932⟩,⟨(R u103 Z2027 103),(R (R Z7130 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2893,(R Z3998 u72 72)⟩,⟨⟨Z1160,(R (R Z5555 u38 38) u102 102),Z1160,Z1160⟩,⟨(R u45 Z2335 45),(R (R Z7612 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3037,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4442,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z5585,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u109 Z2361 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3044⟩,⟨⟨(R Z165 u12 12),(R (R Z4620 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1412,(R Z5713 u96 96),Z1412,Z1412⟩,(R u113 Z2556 113),Z3395⟩,⟨⟨Z528,(R Z4863 u72 72),Z528,Z528⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,Z2736,Z3715⟩,⟨⟨Z959,(R (R Z5385 u38 38) u102 102),Z959,Z959⟩,⟨Z2048,Z7140,Z2048,Z2048⟩,(R u113 Z2927 113),(R (R (R Z4014 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z5608 u38 38) u102 102),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7779 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R u14 Z258 14),Z4724,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1485 93),(R Z5743 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2604 113),Z3467⟩,⟨⟨(R u76 Z548 76),(R Z4901 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1824,(R (R Z6799 u44 44) u108 108),Z1824,Z1824⟩,(R Z2786 u102 102),Z3763⟩,⟨⟨(R u28 Z997 28),(R Z5443 u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2136,Z7262,Z2136,Z2136⟩,Z2973,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4534 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1322 28),Z5648,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2506 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u103 Z341 103),(R Z4808 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5775,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2652,Z3536⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R (R Z5279 u38 38) u102 102),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1857,(R (R Z6873 u64 64) u128 128),Z1857,Z1857⟩,(R u103 Z2827 103),Z3824⟩,⟨⟨(R Z1039 u92 92),(R (R Z5478 u38 38) u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2211 u44 44),Z7364,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z2993,(R (R Z4278 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4596 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1368 28),(R (R Z5676 u38 38) u102 102),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u49 Z2523 49),Z3325⟩,⟨⟨(R u65 Z447 65),(R Z4837 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5808 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2676,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5342,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2010 103),(R (R Z7046 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2865 u24 24) u64 64),Z3876⟩,⟨⟨(R Z1118 u24 24),(R (R Z5523 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2313 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3021,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1180 88),Z5593,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 Z2385 45),(R (R Z7748 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3048⟩,⟨⟨(R u76 Z182 76),Z4666,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1418 28),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2575,Z3424⟩,⟨⟨(R Z534 u12 12),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1791 u39 39),Z5868,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z2757 u38 38),Z3722⟩,⟨⟨Z969,(R (R Z5389 u38 38) u102 102),Z969,Z969⟩,⟨(R u103 Z2062 103),(R (R Z7151 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z2942 u125 125),(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4507,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1255 29),Z5616,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7786 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3158⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4732,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1493 93),(R Z5747 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2614 113),Z3493⟩,⟨⟨Z557,(R (R Z5199 u38 38) u102 102),Z557,Z557⟩,⟨Z1831,(R (R Z6811 u44 44) u108 108),Z1831,Z1831⟩,Z2796,Z3769⟩,⟨⟨(R u28 Z1004 28),Z5452,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2170,(R (R Z7272 u44 44) u108 108),Z2170,Z2170⟩,Z2979,Z4226⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4546 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1342,(R Z5656 u96 96),Z1342,Z1342⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3255⟩,⟨⟨(R u103 Z346 103),(R Z4819 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5796 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2663,Z3560⟩,⟨⟨(R u80 Z758 80),(R (R Z5284 u38 38) u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1866 u108 108),(R (R Z6900 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2831,Z3843⟩,⟨⟨Z1065,Z5490,Z1065,Z1065⟩,⟨Z2232,(R (R Z7370 u44 44) u108 108),Z2232,Z2232⟩,Z2997,Z4308⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4602 u38 38) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1376,Z5689,Z1376,Z1376⟩,(R u49 Z2527 49),Z3335⟩,⟨⟨(R u14 Z477 14),(R Z4844 u72 72),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1712,(R (R Z5812 u38 38) u102 102),Z1712,Z1712⟩,Z2680,Z3639⟩,⟨⟨Z908,Z5350,Z908,Z908⟩,⟨(R u103 Z2015 103),(R (R Z7061 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u88 Z2870 88),Z3881⟩,⟨⟨(R u88 Z1124 88),(R Z5536 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3029,(R (R Z4387 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4470 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z5598 u96 96),Z1186,Z1186⟩,⟨(R u45 Z2398 45),(R (R Z7752 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3052⟩,⟨⟨(R u1 Z195 1),Z4682,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1426 28),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u49 Z2579 49),Z3455⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1799,Z6729,Z1799,Z1799⟩,Z2771,Z3739⟩,⟨⟨Z983,Z5403,Z983,Z983⟩,⟨Z2083,(R (R Z7162 u64 64) u128 128),Z2083,Z2083⟩,Z2958,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),(R (R Z5622 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u80 Z2476 80),(R (R Z7801 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3201⟩,⟨⟨Z300,(R Z4781 u72 72),Z300,Z300⟩,⟨(R u29 Z1502 29),(R (R Z5754 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2626,Z3503⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5219,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1840 u44 44),(R (R Z6849 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2815,Z3794⟩,⟨⟨Z1018,(R Z5461 u96 96),Z1018,Z1018⟩,⟨(R Z2184 u108 108),Z7311,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2985,Z4242⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4551 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1354 u92 92),(R Z5661 u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2514 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z360,(R Z4826 u72 72),Z360,Z360⟩,⟨(R u93 Z1593 93),(R (R Z5800 u38 38) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2668,Z3589⟩,⟨⟨Z830,(R Z5316 u96 96),Z830,Z830⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7002 u44 44) u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2840,Z3855⟩,⟨⟨(R u93 Z1082 93),Z5501,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2238 u108 108),(R (R Z7381 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3004,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4607 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1403,Z5698,Z1403,Z1403⟩,(R u49 Z2532 49),Z3352⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1737 u38 38),(R (R Z5816 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u49 Z2693 49),Z3651⟩,⟨⟨Z926,Z5359,Z926,Z926⟩,⟨(R u103 Z2024 103),Z7098,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u88 Z2882 88),Z3886⟩,⟨⟨(R u88 Z1136 88),(R (R Z5552 u38 38) u102 102),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z2330 45),(R (R Z7598 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3033,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4486,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1231 88),(R Z5604 u96 96),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7768 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u65 Z232 65),Z4710,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1470 29),(R Z5737 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2590 49),Z3462⟩,⟨⟨(R u76 Z544 76),(R Z4887 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1818,(R (R Z6763 u64 64) u128 128),Z1818,Z1818⟩,(R Z2781 u102 102),Z3759⟩,⟨⟨Z989,Z5426,Z989,Z989⟩,⟨(R u109 Z2116 109),(R (R Z7220 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2965,Z4190⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4526 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1307,Z5643,Z1307,Z1307⟩,⟨(R u49 Z2497 49),(R (R Z7814 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z314,(R (R (R Z4790 u38 38) u72 72) u102 102),Z314,Z314⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5758 u38 38) u102 102),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2647,Z3524⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z5259 u38 38) u96 96) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1850,(R (R Z6862 u64 64) u128 128),Z1850,Z1850⟩,Z2820,Z3816⟩,⟨⟨(R u88 Z1027 88),(R (R Z5474 u38 38) u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2189,(R (R Z7325 u44 44) u108 108),Z2189,Z2189⟩,Z2989,Z4254⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨(R u113 Z2518 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4831 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5804 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2672,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2006 103),(R (R Z7016 u44 44) u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2852,Z3868⟩,⟨⟨Z1105,(R (R Z5512 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u45 Z2297 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3011,Z4346⟩⟩,⟨⟨⟨Z148,(R (R Z4615 u38 38) u102 102),Z148,Z148⟩,⟨(R Z1408 u92 92),Z5702,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2552 113),Z3382⟩,⟨⟨(R Z510 u78 78),(R (R Z4857 u72 72) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1760 u102 102),Z5848,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2719 113),Z3665⟩,⟨⟨Z933,(R (R Z5373 u38 38) u102 102),Z933,Z933⟩,⟨(R u103 Z2028 103),Z7131,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u49 Z2895 49),(R Z4002 u72 72)⟩,⟨⟨Z1167,(R (R Z5556 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7613 u44 44) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3038,(R Z4427 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21877 ok21877)
