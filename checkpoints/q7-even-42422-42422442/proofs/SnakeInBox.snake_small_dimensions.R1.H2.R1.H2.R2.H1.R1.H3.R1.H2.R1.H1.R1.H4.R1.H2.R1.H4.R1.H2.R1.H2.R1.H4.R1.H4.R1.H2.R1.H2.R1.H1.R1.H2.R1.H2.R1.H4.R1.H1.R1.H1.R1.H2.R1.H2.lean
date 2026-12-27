import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s33730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 57349) (lf 57349)) (node (lf 6510092319) (lf 107214061289518) (lf 6510092319) (lf 6510092319)) (node (lf 1135012671898681516) (lf 954857684640038942) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14832804045) (lf 1099005862830047336) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188989885655097350) (lf 3440961) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1400875) (lf 109960827043870) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 8264961095818015064110) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 7305739392490930634764) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316511015053) (lf 3211631) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 864774695634059288) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513262256791076936) (lf 1044920334828765192) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040943791) (lf 8560226081394077073430) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 107212584894488) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 112155286552604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 936838892849070116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597337) (lf 1153055656837546032) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1597579) (lf 3408159) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 954868685058244672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568176) (lf 1135006070465789982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510288977) (lf 8707502788712033533960) (lf 6510288977) (lf 6510288977))) (node (node (lf 13490069641) (lf 3375437) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350157) (lf 900815592649981998) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 7379562420672666271798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1153012773601722382) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 7084333434206809341976) (lf 12953460881) (lf 12953460881)) (node (lf 16309199059) (lf 1044920335097200652) (lf 16309199059) (lf 16309199059)) (node (lf 15906513073) (lf 7674674287159932289060) (lf 15906513073) (lf 15906513073))) (node (node (lf 31337759301641) (lf 107214597963804) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 810743593928343580) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1098969578946330662) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 7969930297422576746566) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 1135030262339436640) (lf 12282355879) (lf 12282355879)) (node (lf 1459221259950292996) (lf 954873077803057182) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 876647) (lf 8560181037701221892104) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 954868683783176256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 1153052356020912142) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 107214061830190) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 1062934733740933134) (lf 134705007206549) (lf 134705007206549)) (node (lf 1108019665060905138) (lf 7969786164642314584102) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 119307280507017) (lf 138549404860444) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 1008906378532012060) (lf 499763) (lf 499763)) (node (lf 1008925627905540248) (lf 1044936279022436408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140753462083774) (lf 1153055658313941062) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 15637733513) (lf 94567664025628) (lf 15637733513) (lf 15637733513)) (node (lf 5973286983) (lf 7527055302971760164908) (lf 5973286983) (lf 5973286983)) (node (lf 8929278100447367282850) (lf 1153055654153191432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3440993) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 774702701744455704) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 85221547401228) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906480301) (lf 9002947938064399990804) (lf 15906480301) (lf 15906480301))) (node (node (lf 17044108140563) (lf 89620398440472) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 8265060162915189489688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1071941933398343700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 1153022671488221232) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 963882476215304220) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1044949473161969744) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 9076861052532334362712) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522835) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6510092313) (lf 107214463942708) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 819750793317302302) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1099008061853302892) (lf 1826911) (lf 1826911))) (node (node (lf 110510650499207) (lf 3178821) (lf 110510650499207) (lf 110510650499207)) (node (lf 15772000427) (lf 117657408552990) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 7527172397661583638574) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 1153030365653811212) (lf 7986815079) (lf 7986815079))) (node (node (lf 114910844559503) (lf 3482023) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450159) (lf 954846689523646488) (lf 1450159) (lf 1450159)) (node (lf 114912724066449) (lf 1107970729612066824) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040960209) (lf 9076770944255903072278) (lf 16040960209) (lf 16040960209))) (node (node (lf 963870386017198226) (lf 1008895936929988632) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 123151745007644) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 1062939682415673380) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825560) (lf 8560181064089500958776) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 1008913531800387648) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933595545776) (lf 963870381587218462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890961617) (lf 7969660047360073564168) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 90673421184014633310388236) (lf 963865987433283630) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302214667) (lf 8265105215404137693238) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 7674674275065304383502) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 8264925054926368129048) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 1107970729880502284) (lf 1744981) (lf 1744981)) (node (lf 17248690353) (lf 1153030367264423972) (lf 17248690353) (lf 17248690353))) (node (node (lf 3825410069) (lf 109962102112284) (lf 3825410069) (lf 3825410069)) (node (lf 3825639449) (lf 963865983540641820) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764553) (lf 891809493645049904) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664527037) (lf 9002947965552190685254) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 738671712145571973) (lf 3359023) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 100617059360903) (lf 783709907710230552) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 954875276826345502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885))) (node (node (lf 9887797121271134789636) (lf 3473751) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026184060971) (lf 109960827093064) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472298815690) (lf 9298167925027583557696) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941613) (lf 7674584206371291693076) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 105564056191040) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 7822284261949826400280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070630109332) (lf 140747891392526) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852564533) (lf 7969885243834116915238) (lf 7852564533) (lf 7852564533))) (node (node (lf 119309428007061) (lf 98966985670686) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 954868679756480540) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 140749837393976) (lf 680011) (lf 680011)) (node (lf 17249050817) (lf 1153040265822011472) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 12416491657) (lf 105562780467228) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 7379562415175108132908) (lf 57729796874311) (lf 57729796874311)) (node (lf 860261) (lf 1152999579327774732) (lf 860261) (lf 860261))) (node (node (lf 9961448981879698046982) (lf 3162467) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781442908838841073806) (lf 864774695634042904) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 130852286586990) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 9003074038853966594068) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 774708756306296856) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 7896161310237346398232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 792718756635082774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 1153030368069730352) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663780156267462668) (lf 918828892922937388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 117653516173340) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1107999867945271376) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 963865983540641822) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 140753327317100) (lf 6376054863) (lf 6376054863))) (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 810742500590780460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927751) (lf 9003074034455920082956) (lf 7449927751) (lf 7449927751))) (node (node (lf 792713258540826760) (lf 3408249) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686289) (lf 7084324427007554584600) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 698140415009931276) (lf 15101206729) (lf 15101206729)) (node (lf 16040927409) (lf 1153051257046138902) (lf 16040927409) (lf 16040927409))) (node (node (lf 1253401) (lf 13086474268) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 864785690750451740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 140748495478820) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 7969930289725995352120) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620096901296) (lf 918839882200645662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9445746397716005191888) (lf 1153003977105915912) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 954862086713409588) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053954476615417994) (lf 7896107289032050409536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760200) (lf 1153030365788028942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004465171) (lf 9663963164) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 810731501045317656) (lf 12282388627) (lf 12282388627)) (node (lf 7852466261) (lf 738675560569667598) (lf 7852466261) (lf 7852466261)) (node (lf 1153052362329948336) (lf 8781587017975575740452) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 3825410057) (lf 10939383836) (lf 3825410057) (lf 3825410057)) (node (lf 12953526455) (lf 918833285130780700) (lf 12953526455) (lf 12953526455)) (node (lf 119311441666201) (lf 1062946279485440048) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153060608667254972) (lf 8781623065464292442182) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 2617319431) (lf 2617319431)) (node (lf 12416508069) (lf 900803498022076440) (lf 12416508069) (lf 12416508069)) (node (lf 118210990497927) (lf 116553870327838) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 8707836055084459556872) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787525) (lf 3391835) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 112159850348620) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 8265105225299742343240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726093) (lf 1153018271562596372) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283269) (lf 112159850332195) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702322573477) (lf 7527172385566955733016) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587159) (lf 747682760227078164) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576181) (lf 1153035864956862502) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684850667668) (lf 109964249595934) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 918844280247222300) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 17249050849) (lf 9076861048134287851600) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (node (lf 15637881009) (lf 116557896908828) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 7822320301741961707564) (lf 57729259986953) (lf 57729259986953)) (node (lf 958565) (lf 7674584201973245181964) (lf 958565) (lf 958565))) (node (node (lf 96216999387271) (lf 3228009) (lf 96216999387271) (lf 96216999387271)) (node (lf 1450033) (lf 954846689523630104) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 698140414741495816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503516619794991923246) (lf 1153012774138593302) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 47832446984199) (lf 810737553325326360) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1044920335768289302) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8560262124484747264048) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636696838159) (lf 1008900885470511148) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 1008922871206674460) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1044953871208480856) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 1153055660864077932) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 918833285130780702) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 140753864188020) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741897609229) (lf 918828891647868972) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 8265060178308352278580) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1153003977508569102) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248256136) (lf 3187075) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11879686289) (lf 7822194189957278826520) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 828747552983023628) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248919785) (lf 1153056754604359702) (lf 17248919785) (lf 17248919785))) (node (node (lf 48929945346069) (lf 107214061027356) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 954857684640038940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 972868789379727398) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 1153049060304551992) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 10846928735012479320070) (lf 1008918477656555596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5704884297) (lf 1008911876090232862) (lf 5704884297) (lf 5704884297)) (node (lf 1153045214564909264) (lf 1153018270757289992) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 100065222443062) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996941) (lf 8265060184905422045248) (lf 5167996941) (lf 5167996941)) (node (lf 1908965) (lf 8560262105793049591822) (lf 1908965) (lf 1908965))) (node (node (lf 46731190542357) (lf 13087408158) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 9297969744653746339864) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 891797947900542990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 8560262117887677497380) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84122774184073) (lf 117658683621404) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 1008905279020367900) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 140749300785200) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248936159) (lf 1153049061244076102) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 4764852231) (lf 4764852231)) (node (lf 11879637129) (lf 963853892805378072) (lf 11879637129) (lf 11879637129)) (node (lf 8486466154191170060422) (lf 1135023662652096542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 8781713103371979554824) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 1135023663994601556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806791) (lf 8265105231896812109908) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676941) (lf 8560181044298291658772) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 116561319952468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 9298059816646293913624) (lf 134702859460773) (lf 134702859460773)) (node (lf 47834326425623) (lf 936833944576983060) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 9076861025044543668262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 237595) (lf 123158389325854) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1008916274136809500) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 1153056758496673872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188963496369373188) (lf 3522875) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1044936280432230564) (lf 94567664025630) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047159881) (lf 9298077842039919706156) (lf 7047159881) (lf 7047159881)) (node (lf 16443580645) (lf 8707610877302113878028) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667176464522) (lf 3195245) (lf 95667176464522) (lf 95667176464522)) (node (lf 167130062790702) (lf 774702701744472088) (lf 167130062790702) (lf 167130062790702)) (node (lf 53331750412361) (lf 828747552714588168) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943791) (lf 7674737329858134196246) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181766) (lf 878307490654584856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633258007) (lf 98959536406556) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 792723704772952100) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 1153049059767681072) (lf 7986913385) (lf 7986913385))) (node (node (lf 4362330141) (lf 900827139535339566) (lf 4362330141) (lf 4362330141)) (node (lf 16980123837) (lf 1135030259721961500) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 140751985139800) (lf 8389369885) (lf 8389369885)) (lf 3358987))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 90117) (lf 90117)) (node (lf 4362313753) (lf 1135014320159031342) (lf 4362313753) (lf 4362313753)) (node (lf 4362592311) (lf 1008900880973791262) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1108013062084804712) (lf 16980353237) (lf 16980353237))) (node (node (lf 1188989885655097348) (lf 3506497) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3154485291) (lf 112159850332190) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 7379562416274619760686) (lf 57729796874249) (lf 57729796874249)) (node (lf 1099008067021611172) (lf 7674737324360576057356) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 114908697059469) (lf 3244399) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702701) (lf 900803493189894168) (lf 11879702701) (lf 11879702701)) (node (lf 1513262256791060552) (lf 1062934733338279944) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040911023) (lf 8707800033984021921814) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 954852741401444376) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 5234737180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 936838890701586468) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597305) (lf 1153056756349190192) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1335443) (lf 3440927) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 954870336271843392) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 864791188308672542) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1152999579059339272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490135177) (lf 3391821) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416781) (lf 918829991159496750) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874766045320) (lf 8265006136212335362102) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577847527) (lf 6789194530728616263694) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 7527055291976643887128) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1062934733606715404) (lf 14295916691) (lf 14295916691)) (node (lf 17248886993) (lf 7674737337554715590692) (lf 17248886993) (lf 17248886993))) (node (node (lf 48929945346057) (lf 105557411520540) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543159) (lf 819750793317302300) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 1107976778201088038) (lf 6510288921) (lf 6510288921)) (node (lf 141304224719085) (lf 8560226107782356140102) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 10000375941) (lf 10000375941)) (node (lf 11745419399) (lf 83572547616792) (lf 11745419399) (lf 11745419399)) (node (lf 1459221260487163908) (lf 963880277192015902) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 13060808272824844976162) (lf 8707754990291166740488) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 963875883037933632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315496973) (lf 9298113881832055013440) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 1153055654555844622) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980732527781374738436) (lf 98966986424372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 7379562404179991855128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716114) (lf 1071941932995690510) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007157) (lf 9002803832771928522790) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 138551552344092) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 900825483422728220) (lf 499755) (lf 499755)) (node (lf 1008925627771322520) (lf 1062950677531951160) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 135255903944894) (lf 1153056757825585222) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 12416589989) (lf 95667175669788) (lf 12416589989) (lf 12416589989)) (node (lf 7047028807) (lf 7822203208151649861676) (lf 7047028807) (lf 7047028807)) (node (lf 1876069) (lf 1153056753664835592) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3490145) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384938639) (lf 783709901133414424) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 90170356359204) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 1153035863748902932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 107212584484888) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 9298077831044803428376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 140747891441684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 7674737344151785357360) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1946329101) (lf 819749701120606252) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 1008918473160097820) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 1062963871671484496) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3350935) (lf 1153051261475323992) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 1297089471254331416) (lf 954862087988478004) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228309023) (lf 864786790262095902) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268778631) (lf 3195205) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 123154966773790) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 900815588220796974) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 1153035863212032012) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316510998665) (lf 3359091) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460911) (lf 963853888912605208) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 140747891343368) (lf 15101206733) (lf 15101206733)) (node (lf 16040960177) (lf 1153040261929697302) (lf 16040960177) (lf 16040960177))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 138546786844700) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 1071946881670430756) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825528) (lf 9002902921859335503928) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 872488965) (lf 3244321) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 1135012670153392192) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620231151800) (lf 1008906378532012062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 7969669054559328321544) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 90673421238059478307651596) (lf 1008901983707070510) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1153022669206519822) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7084360455804573614104) (lf 12282405043) (lf 12282405043)) (node (lf 5973385299) (lf 140747891376140) (lf 5973385299) (lf 5973385299)) (node (lf 1153052362330144976) (lf 7969930278730879074340) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5972893717) (lf 109964249595932) (lf 5972893717) (lf 5972893717)) (node (lf 11511056563710617616408) (lf 1008901980485435420) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311441764505) (lf 936845489918836784) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153060609204256988) (lf 1153035867104346182) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1105927) (lf 3408175) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 810731505474502680) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106405347334) (lf 963882476215304222) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876163) (lf 8707800026287440527368) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 3490135) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 954873081829687368) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989769868) (lf 918844280381472840) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 9002749779680795328532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 107215269789760) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7896071238244798824472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 140747018821646) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 8560181054193896308774) (lf 7852433461) (lf 7852433461))) (node (node (lf 119309428007049) (lf 105564055535646) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 963875879145439260) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 936857584546742342) (lf 679963) (lf 679963)) (node (lf 2105569) (lf 8707908152260916215888) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 11208351879) (lf 11208351879)) (node (lf 15637880997) (lf 109960827043868) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 7527136367765052981292) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 7305577262904345001996) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961593105863866925062) (lf 3195235) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781505959783715651726) (lf 900803493189877784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 698134917183275016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61030076637231) (lf 9076861015148939018260) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832446984211) (lf 878296495538143256) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 891797948437413910) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 7969930285327948841008) (lf 16577880279) (lf 16577880279))) (node (node (lf 2080563215) (lf 918841537910636588) (lf 2080563215) (lf 2080563215)) (node (lf 4094074909) (lf 123151745400860) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 140751447654427) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 1153051262549065832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 878307492667850806) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 1008901980485435422) (lf 1581247) (lf 1581247)) (node (lf 6376054815) (lf 1099009161364930670) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907717) (lf 3342661) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 819749699845537836) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 8265006135112823734324) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 9076861010750892507148) (lf 7449927719) (lf 7449927719))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1450157) (lf 7379472332187444281368) (lf 1450157) (lf 1450157)) (node (lf 123709085524113) (lf 738675560435449868) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248936145) (lf 9003083047152732979222) (lf 17248936145) (lf 17248936145))) (node (node (lf 1677910037) (lf 94568939094044) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 900814488306286620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 792724804284579878) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 9002947957855609290808) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 109964249645128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 105558351282206) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 7674584199774221926408) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3178833) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 1135006071808557108) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8707800029585975410702) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 10939924508) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308953267) (lf 7822230218754297856024) (lf 16308953267) (lf 16308953267)) (node (lf 5973385237) (lf 747682759824424974) (lf 5973385237) (lf 5973385237)) (node (lf 1153052362061512880) (lf 9002947946860493013028) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 5972893705) (lf 13086867484) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719513) (lf 98961281417244) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493385) (lf 1071953478740197424) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139544861982818492) (lf 1153040265150922822) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 11208532105) (lf 918817896531591192) (lf 11208532105) (lf 11208532105)) (node (lf 1035945575462789314) (lf 123151745400862) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 1153040260990173192) (lf 1892547) (lf 1892547))) (node (node (lf 112711552868493) (lf 3440987) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 954875280852942924) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815628) (lf 9298122893429356281928) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726061) (lf 7305739396888977145876) (lf 15906726061) (lf 15906726061))) (node (node (lf 810731505810817156) (lf 112161125957708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973625493) (lf 7822320290746845429784) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 792718756500865044) (lf 52232775720983) (lf 52232775720983)) (node (lf 134706483601589) (lf 8560262118987189125158) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972878684850667656) (lf 112163272884254) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 109956397858844) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (node (lf 17249050817) (lf 1153051260938453072) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 15637815433) (lf 117657408552988) (lf 15637815433) (lf 15637815433)) (node (lf 5973352521) (lf 918828887218683948) (lf 5973352521) (lf 5973352521)) (node (lf 7852564517) (lf 9002749775282748817420) (lf 7852564517) (lf 7852564517))) (node (node (lf 783705509597364358) (lf 3309929) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622125) (lf 963853888912588824) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 738675560167014408) (lf 1712209) (lf 1712209)) (node (lf 1648378493627121710) (lf 1153018271696814102) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 84022336846697872777953286) (lf 878300893584719896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 9298167903037351002136) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1062934734277804054) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 8781623053369664536624) (lf 16577781943) (lf 16577781943))) (node (node (lf 52228882882575) (lf 1008913530458210348) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107741) (lf 1135023662652096540) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1062968269717995608) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 1153056760375722092) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 954862082686615582) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 140753998405750) (lf 1827031) (lf 1827031))) (node (node (lf 13490004101) (lf 3260743) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 94567664304172) (lf 59926403964965) (lf 59926403964965)) (node (lf 972891882211819656) (lf 954862082686828596) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040927463) (lf 6125057700878335901710) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248239752) (lf 3219847) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460881) (lf 7895981166252251250712) (lf 12953460881) (lf 12953460881)) (node (lf 5839167571) (lf 891797947766325260) (lf 5839167571) (lf 5839167571)) (node (lf 15906709713) (lf 7674593222366639472676) (lf 15906709713) (lf 15906709713))) (node (node (lf 1677910025) (lf 98966985670684) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 963864884028997660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1044926383417786406) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347516) (lf 9076861034940148318264) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 10847144912193109418018) (lf 1008918479804039244) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5167980549) (lf 1135012667535654942) (lf 5167980549) (lf 5167980549)) (node (lf 1153045214430691536) (lf 1153022668803866632) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957888523) (lf 3391829) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 900825488254632000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6241787981) (lf 9298077853035035983936) (lf 6241787981) (lf 6241787981)) (node (lf 1908937) (lf 8781623034677966864398) (lf 1908937) (lf 1908937))) (node (node (lf 46732801155093) (lf 94568939913260) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 7084369463003828371480) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530389) (lf 936833944174329870) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1153040262869221412) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 117660831105052) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 1135006070465789980) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638600) (lf 140749300523056) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140753999085790) (lf 9076861042636729712710) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 15637815463) (lf 1008889889079164952) (lf 15637815463) (lf 15637815463)) (node (lf 1035945575395639430) (lf 1008923970718318622) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 9076861008551869251592) (lf 1925283) (lf 1925283))) (node (node (lf 918828891648401546) (lf 3318163) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524477583) (lf 1008923973939626070) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 9298122900026426048596) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 1153030366190682132) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 123156242235488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460757) (lf 918817892102406168) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 972862741596012564) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 1153052357631524902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 138549404860446) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 1135017065582231580) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 3187075) (lf 8707908156658962727000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044931881714614408) (lf 95667175669790) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973286921) (lf 9298122878036193493036) (lf 5973286921) (lf 5973286921)) (node (lf 15638241445) (lf 1153012773467504652) (lf 15638241445) (lf 15638241445))) (node (node (lf 95667176464518) (lf 3244397) (lf 95667176464518) (lf 95667176464518)) (node (lf 167130062790700) (lf 783709901133430808) (lf 167130062790700) (lf 167130062790700)) (node (lf 53331750395977) (lf 891797947497889800) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 7969885235038023893014) (lf 1958119) (lf 1958119))) (node (node (lf 100615582834835) (lf 900809545872900120) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 100059182252060) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 828752501791981604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815065) (lf 9003074054247129382960) (lf 7986815065) (lf 7986815065))) (node (node (lf 6509813789) (lf 918829992434565166) (lf 6509813789) (lf 6509813789)) (node (lf 12685058221) (lf 864785690750451742) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 140751984877656) (lf 15101305045) (lf 15101305045)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 6509797401) (lf 864790095440904244) (lf 6509797401) (lf 6509797401)) (node (lf 4362592303) (lf 1135001672419213342) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 140753058881640) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122371432583) (lf 3522881) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 9664315422) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 8265006131814288850990) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 7969885229540465754124) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3285391) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460911) (lf 918817891967811608) (lf 12953460911) (lf 12953460911)) (node (lf 123709085556937) (lf 1071941932593037320) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960233) (lf 9002947939163911618582) (lf 16040960233) (lf 16040960233))) (node (node (lf 819738705199775878) (lf 954870333587488792) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 116553869934620) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 972867689868099620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 7674737348549831868472) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1597587) (lf 3473695) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 963875884313002048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 900819985864507422) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 5534689829625983565832) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7379382255801213173892) (lf 3457357) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 95667175931950) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 9298023804341949300790) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7969786151448175050766) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570453523) (lf 3473789) (lf 5570453523) (lf 5570453523)) (node (lf 3691421747) (lf 783709903281045528) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1071941932861472780) (lf 16309215443) (lf 16309215443)) (node (lf 17248886961) (lf 7969885242734605287460) (lf 17248886961) (lf 17248886961))) (node (node (lf 48932092846103) (lf 105564055535644) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 864786790262095900) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 140748629696550) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719069) (lf 8707800060372300988486) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 83572547633176) (lf 15503581351) (lf 15503581351)) (node (lf 1459221260487196676) (lf 1008916274136809502) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1892581) (lf 1153030365385375752) (lf 1892581) (lf 1892581))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1433647) (lf 1008911879311720512) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 8265105220901695832128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 7969669061156398088212) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 107214464483380) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 7527136356769936703512) (lf 64325255864341) (lf 64325255864341)) (node (lf 990910679573217428) (lf 1098963530759962638) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389566549) (lf 1153018272770555942) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 94568939094046) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 918839882200645660) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1071957876786708536) (lf 761883) (lf 761883)) (node (lf 2105597) (lf 8560262142076933308496) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 11879620745) (lf 98965710602268) (lf 11879620745) (lf 11879620745)) (node (lf 4899528713) (lf 7527082324569524437036) (lf 4899528713) (lf 4899528713)) (node (lf 7315726437) (lf 7305550241306580729868) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863536651) (lf 3514795) (lf 43433863536651) (lf 43433863536651)) (node (lf 7010555477762724118670) (lf 810731499300290584) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330887) (lf 127553751703656) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307497500845) (lf 9002983966861419020308) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 89620398456856) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 954846689524039704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 738675561106538518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 7969885249331675054128) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4093878293) (lf 878307491996762156) (lf 4093878293) (lf 4093878293)) (node (lf 4362575901) (lf 1135019264605519900) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1071971070926241872) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1153052360986968152) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 1297089473536032792) (lf 1008905283517022260) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4228243487) (lf 95662746484766) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 1108015261108060268) (lf 6510338127) (lf 6510338127))) (node (node (lf 110511187370119) (lf 3227973) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016811) (lf 138548129792030) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7379517383576880857140) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274535) (lf 8560262104693537964044) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702673) (lf 1008889885857398808) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 698136016963354636) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248936169) (lf 1153049058022850582) (lf 17248936169) (lf 17248936169))) (node (node (lf 963870386017198214) (lf 1134996726496591896) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322663) (lf 810742494416699420) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 1098968479434702884) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862694456) (lf 9076689898154307928120) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 1135014321366990912) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151792) (lf 1135007169977434142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345474257) (lf 8707538817509052563464) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5033287691) (lf 3457359) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238057828838834188) (lf 900818891184865332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 900825483825446976) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 7969885230639977381902) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 89620399390744) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 698139315632504846) (lf 5704933397) (lf 5704933397)) (node (lf 1153052362330144944) (lf 8560226089090658467876) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 31337759285257) (lf 112161125400604) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 864790088797028380) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 972874286937866288) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609204256956) (lf 8560262136579375169606) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 819738704729260056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858438) (lf 1008918473160097822) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876131) (lf 1153035862943596552) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 3539287) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060967) (lf 963880281084444744) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697804) (lf 7822338331533634011208) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13429720636300764741676) (lf 1153011674492731412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235077) (lf 109962102702152) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 8265006119719660945432) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716052) (lf 698140415546802196) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329169461) (lf 1153030367398641702) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 828746454143238280) (lf 107215269134366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 1008911876090232860) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 936857582399258694) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105537) (lf 9003056057440805912656) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 15637717129) (lf 112159850332188) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 893029) (lf 9002677717688710758412) (lf 893029) (lf 893029))) (node (node (lf 9961593105864873598982) (lf 3178857) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8781505959783715618958) (lf 918817891967795224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 698136016694919176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61029808201775) (lf 1153055654958497812) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 30238650327047) (lf 783715955561054232) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772796951) (lf 9298113859841822457880) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 936833944711200790) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880247) (lf 9002947953457562779696) (lf 16577880247) (lf 16577880247))) (node (node (lf 4228112399) (lf 94568939372588) (lf 4228112399) (lf 4228112399)) (node (lf 8389107765) (lf 138546787237916) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 140751448268880) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 9076870070726705397868) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 864790088797028382) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 1108016360619688046) (lf 6375989279) (lf 6375989279))) (node (node (lf 110510650499205) (lf 3162439) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 864785696119324716) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 7527172400960118521908) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798663) (lf 1153051256375050252) (lf 7986798663) (lf 7986798663))) (node (node (lf 7674638247921714299016) (lf 3449251) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751766673) (lf 7527046284777389129752) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 747682759690207244) (lf 14027399313) (lf 14027399313)) (node (lf 17248936113) (lf 1153052356557783062) (lf 17248936113) (lf 17248936113))) (node (node (lf 13745439023113) (lf 107213926793244) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 918828887084204060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 891803996086911014) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007731) (lf 1153035866164822072) (lf 1007731) (lf 1007731)))) (node (node (node (lf 106501) (lf 3326245) (lf 106501) (lf 106501)) (node (lf 8412526040113556504708) (lf 112161125417036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 954868679756480542) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 1153011673687425032) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11476787339) (lf 3211601) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 900819990696493110) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448843) (lf 9298059838636526469184) (lf 5436448843) (lf 5436448843)) (node (lf 1908967) (lf 9002947934765865107470) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122323) (lf 13087408156) (lf 46732801122323) (lf 46732801122323)) (node (lf 16308920467) (lf 7896017195049270280216) (lf 16308920467) (lf 16308920467)) (node (lf 6241820693) (lf 792718756098211854) (lf 6241820693) (lf 6241820693)) (node (lf 1153051262549885104) (lf 9076734923155465437220) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5973155865) (lf 116559171977244) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 954862082686615580) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 1098975076504469552) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249001711) (lf 8707908146763358076998) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 15637733541) (lf 83572548026392) (lf 15637733541) (lf 15637733541)) (node (lf 963880284776317062) (lf 963886874261880862) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 8707908112678497615880) (lf 1892515) (lf 1892515))) (node (node (lf 774698310208405636) (lf 3473755) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026049777679) (lf 1135019265948090444) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139655) (lf 9298122895628379537484) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639725) (lf 1153022669609173012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954846693886673028) (lf 112163273441356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025317) (lf 7896107267041817853976) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 828747553519894548) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 8781623047872106397734) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684850651272) (lf 13086867486) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 954873077803057180) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 1153052360450097232) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 123154966773788) (lf 15637880969) (lf 15637880969)) (node (lf 7047094345) (lf 7822338316140471222316) (lf 7047094345) (lf 7047094345)) (node (lf 827429) (lf 1153011673955860492) (lf 827429) (lf 827429))) (node (node (lf 79174434898054) (lf 3342697) (lf 79174434898054) (lf 79174434898054)) (node (lf 1369129474381430828) (lf 1008889885857382424) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523156041) (lf 747682759421771784) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493358686254) (lf 9076626829067826954262) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517438318590189256710) (lf 819744752580083736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 94560953024540) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1071941933532561430) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1153040263674527792) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572064459407374) (lf 1135001675037114412) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 1008923970718318620) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1071975468972752984) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 1153055660998295662) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 105564055650368) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575921) (lf 963869282075574302) (lf 4362575921) (lf 4362575921)) (node (lf 1843297) (lf 6789032397843495747592) (lf 1843297) (lf 1843297))) (node (node (lf 10268844169) (lf 3293511) (lf 10268844169) (lf 10268844169)) (node (lf 26941055082509) (lf 954857688666898476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 8265096207105371308084) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577798375) (lf 7674584203072756809742) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 1581233) (lf 8264916047727113371672) (lf 1581233) (lf 1581233)) (node (lf 7718215763) (lf 936833944040112140) (lf 7718215763) (lf 7718215763)) (node (lf 17248919761) (lf 7674638258362913259556) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825410071) (lf 107214463729692) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 1008900880973791260) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1062940781927301158) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675216444) (lf 9076897063737167347768) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 138551552344142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6778691661) (lf 918844280247222302) (lf 6778691661) (lf 6778691661)) (node (lf 843877) (lf 7674737322161552801800) (lf 843877) (lf 843877))) (node (node (lf 42334217674763) (lf 3424597) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488486564) (lf 918839886764146752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7315529805) (lf 1008911876090347584) (lf 7315529805) (lf 7315529805)) (node (lf 7449976939) (lf 1153049057485979662) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 107213927612460) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 7379517368183718068248) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510599237781) (lf 972862741193359374) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 9076861023945032040484) (lf 16443662547) (lf 16443662547))) (node (node (lf 119307280507029) (lf 123156241842204) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526425) (lf 864791188308672540) (lf 12953526425) (lf 12953526425)) (node (lf 1008925627905638552) (lf 891813891691561016) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140753999085758) (lf 1153051260267364422) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 12416508041) (lf 1134990678645768216) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 1135024762163740702) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1153051256106614792) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3375457) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1135030261064368224) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271347279) (lf 9298167936022699835476) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484301) (lf 8560226080294565445652) (lf 16980484301) (lf 16980484301))) (node (node (lf 954862087250813060) (lf 138549405024380) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322458773) (lf 7822338305145354944536) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 1044920335634071572) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041812513980628) (lf 1153055656166457382) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 221195) (lf 783720904101576748) (lf 221195) (lf 221195)) (node (lf 855787295240175770) (lf 112155421147164) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 140750776918086) (lf 1728715) (lf 1728715)) (node (lf 3195139) (lf 8781695132953935151192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188989884648439812) (lf 3375425) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1044936280432230536) (lf 98965710602270) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7047028745) (lf 819750794927980590) (lf 7047028745) (lf 7047028745)) (node (lf 16443613413) (lf 9002803818478277361676) (lf 16443613413) (lf 16443613413))) (node (node (lf 95667109314694) (lf 3309933) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 810731499300306968) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292552) (lf 936833943771676680) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911023) (lf 8560181045397803286550) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 900827138058944536) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 105557411479580) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 891802896575283236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815033) (lf 9076861030542101807152) (lf 7986815033) (lf 7986815033))) (node (node (lf 4362330137) (lf 918841538044854318) (lf 4362330137) (lf 4362330137)) (node (lf 16980091061) (lf 900814488306286622) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1062977065811017832) (lf 15101305037) (lf 15101305037)) (lf 3195149))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 90119) (lf 90119)) (node (lf 6510092317) (lf 900827139937992756) (lf 6510092317) (lf 6510092317)) (node (lf 4362592287) (lf 810743593928343582) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232471756) (lf 1071986464089030764) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9731907719) (lf 3547567) (lf 9731907719) (lf 9731907719)) (node (lf 11611234443) (lf 116557896908830) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 9298023799943902789678) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449944167) (lf 8560181039900245147660) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3342703) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702673) (lf 83568118448152) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1098963530357309448) (lf 14027432137) (lf 14027432137)) (node (lf 17248936173) (lf 1153035863883120662) (lf 17248936173) (lf 17248936173))) (node (node (lf 963853893275631750) (lf 963859940656201752) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802102669479) (lf 117653515780124) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 7969885253729721565240) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 1008911880586788928) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 954863182198259742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345490641) (lf 6789068426640514777096) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 954858788178526254) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 8265042165009354391606) (lf 5302231115) (lf 5302231115)) (node (lf 16040911015) (lf 1153018271159943182) (lf 16040911015) (lf 16040911015))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187603) (lf 7822203197156533583896) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 1098963530625744908) (lf 14430134419) (lf 14430134419)) (node (lf 15638077617) (lf 8560181053094384680996) (lf 15638077617) (lf 15638077617))) (node (node (lf 1677893641) (lf 107215269134364) (lf 1677893641) (lf 1677893641)) (node (lf 4362543157) (lf 900815587817930780) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 828759098861748272) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304224719037) (lf 8781587036667273412678) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 774702708455473176) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 1135017065582231582) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 7969930263337716285448) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121271134789642) (lf 3424599) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 26941189349415) (lf 918844284810657864) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 9298122889031309770816) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 9002686729286012026900) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108257235091) (lf 107214598701110) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 864774696573861912) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1107970730014720014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566517) (lf 7674737338654227218470) (lf 8389566517) (lf 8389566517))) (node (node (lf 119307280490633) (lf 107213926793246) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558540946620442) (lf 105558351282204) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 140749837656120) (lf 778323) (lf 778323)) (node (lf 17249050849) (lf 8707836094666878156880) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 15637815461) (lf 100065222246428) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852103) (lf 7527091331768779194412) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852597349) (lf 8707502790911056789516) (lf 7852597349) (lf 7852597349))) (node (node (lf 43433863667727) (lf 3539297) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 819738698689249304) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 129752774959212) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 1153049057888632852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447000599) (lf 107212584501272) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 1008889885857792024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 747682760361295894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 8560181059691454447664) (lf 2023543) (lf 2023543))) (node (node (lf 6241361941) (lf 900827139401121836) (lf 6241361941) (lf 6241361941)) (node (lf 8389140541) (lf 116553870327836) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1098992668690514000) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1153055659521900632) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 954858784151683102) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1108015258960576620) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004103) (lf 3260741) (lf 13490004103) (lf 13490004103)) (node (lf 15771984011) (lf 783720902826508332) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125705) (lf 8264961099116549947444) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986864231) (lf 1153049057351761932) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559497) (lf 3375481) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460909) (lf 1134990677302820888) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 698139315498287116) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 9076861016248450646038) (lf 16040927441) (lf 16040927441))) (node (node (lf 963870385950048390) (lf 10938990620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 819749693805658140) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1107975678689460260) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 1153030368606601272) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 15369412773) (lf 918844280247222307) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231119024) (lf 900825483422728222) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345441489) (lf 9002686722688942260232) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 80396297311661228071944203) (lf 3490127) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90673421238059478307602444) (lf 918833289694380084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 8560181040999756775438) (lf 1908841) (lf 1908841))) (node (node (lf 29138736029715) (lf 107212585435160) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 6241853525) (lf 698140415144149006) (lf 6241853525) (lf 6241853525)) (node (lf 1071986469257216176) (lf 8707800041680603316260) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 48929945329673) (lf 112163272884252) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107974297) (lf 900818886352863260) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 1044931880975925296) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153060609204125884) (lf 8707836089169320017990) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 11879637157) (lf 864774701003046936) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504854511622) (lf 1135019264605519902) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3359067) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 1135017066924834888) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 8265096218100487585864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484331) (lf 9002803822876323872788) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136316053) (lf 109964250185800) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025331) (lf 9298023787849274884120) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 8707800042780114944038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 109962102112286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 1135012667535654940) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 972886381565771846) (lf 1827037) (lf 1827037)) (node (lf 17248821441) (lf 1153049061915164752) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 11208417415) (lf 11208417415)) (node (lf 12416589961) (lf 9664315420) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 7527172396562072010796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1153003977374351372) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3211625) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 83568118431768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 698139315229851656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493627318318) (lf 7674584207470803320854) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447049751) (lf 878297595049787416) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 8265105198911463276568) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415303) (lf 972862741730230294) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1153035865627951152) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6375596047) (lf 107213927071788) (lf 6375596047) (lf 6375596047)) (node (lf 4094009373) (lf 963886874261880860) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 140751448006736) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9076897092324469669996) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 900825489529700416) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 900818886352863262) (lf 1564855) (lf 1564855)) (node (lf 15101321431) (lf 140753461534830) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778629) (lf 3211591) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 900814493138354220) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 7822320306140008218676) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986798631) (lf 1153055654421626892) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256140) (lf 3539321) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953460909) (lf 774702704026288152) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 792718755963994124) (lf 15101206673) (lf 15101206673)) (node (lf 16040730801) (lf 9076897045045469675542) (lf 16040730801) (lf 16040730801))) (node (node (lf 31337759301653) (lf 95668450738204) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 94563234840604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 936839992360697894) (lf 5973401625) (lf 5973401625)) (node (lf 1007723) (lf 9002983986652628320312) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 112163272900684) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 963875879145439262) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1153012773199069192) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 918834389206007862) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241481) (lf 1153035863346249742) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004497941) (lf 10939924510) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 8264952076524132401176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 828747553117241358) (lf 7852433429) (lf 7852433429)) (node (lf 1990771) (lf 1153035864822644772) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846089) (lf 116561319460892) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526453) (lf 963869282075574300) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 1107982275759226928) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249001695) (lf 9003056051943247773766) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 2617368583) (lf 2617368583)) (node (lf 12416589991) (lf 954846693550620696) (lf 12416589991) (lf 12416589991)) (node (lf 1035937878814244998) (lf 1008922871206674462) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 1153049057083326472) (lf 1990891) (lf 1990891))) (node (node (lf 918813498284261508) (lf 3490139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91276186993368266130636814) (lf 117657408553038) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806795) (lf 1135023662652096590) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484325) (lf 7674737328758622568468) (lf 16980484325) (lf 16980484325))) (node (node (lf 954862087250813074) (lf 13087408206) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702591025301) (lf 8265042148516679974936) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 891797948303196180) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1153040263003439142) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 123156241842206) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 963880277192015900) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1098987171132375110) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 1153055658985029712) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 138548129792028) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416009) (lf 8265060173910305767468) (lf 5436416009) (lf 5436416009)) (node (lf 15906709733) (lf 7305658327697637818380) (lf 15906709733) (lf 15906709733))) (node (node (lf 783705509597364358) (lf 3359083) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 167129056133164) (lf 1134990677302804504) (lf 167129056133164) (lf 167129056133164)) (node (lf 53331750412365) (lf 792718755695558664) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958123) (lf 1153022669743390742) (lf 1958123) (lf 1958123))) (node (node (lf 84023517546404981246148614) (lf 864780748853870616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 95660598870044) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 9003056039848619868208) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 2080612377) (lf 878307492130979886) (lf 2080612377) (lf 2080612377)) (node (lf 12953559213) (lf 1135024762163740700) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 140751984590875) (lf 6241755165) (lf 6241755165)) (lf 3326217)))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 107215269249088) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 1008905279020367902) (lf 4362543153) (lf 4362543153)) (node (lf 6510338129) (lf 1152998479547695112) (lf 6510338129) (lf 6510338129))) (node (node (lf 110511187435657) (lf 3342663) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 1135001673762045996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258696) (lf 9298167918430513791028) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 7969741115451901263886) (lf 15638257863) (lf 15638257863))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 1450129) (lf 9297933715856727310360) (lf 1450129) (lf 1450129)) (node (lf 14430150867) (lf 972862741059141644) (lf 14430150867) (lf 14430150867)) (node (lf 17248919729) (lf 9002803831672416895012) (lf 17248919729) (lf 17248919729))) (node (node (lf 5972893719) (lf 100066497314844) (lf 5972893719) (lf 5972893719)) (node (lf 35737953558581) (lf 1135001672419213340) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 1071947981182058534) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050138345532) (lf 1153055657374416952) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1135023665269669972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1459212463857270788) (lf 109956397858846) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 876645) (lf 7969885227341442498568) (lf 876645) (lf 876645))) (node (node (lf 42333143932933) (lf 3490133) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 105562780581952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448781) (lf 1135012667535769664) (lf 5436448781) (lf 5436448781)) (node (lf 109412288176133265261412394) (lf 9076861011850404134926) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 46731190509573) (lf 95668451541038) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 7527091320773662916632) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1044920335231418382) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1153055656032239652) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 123158389325852) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 900819985864507420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 936849887965347896) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 140753998954686) (lf 1153052359779008582) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 15637880999) (lf 9663922204) (lf 15637880999) (lf 15637880999)) (node (lf 5436416071) (lf 1135030259721961502) (lf 5436416071) (lf 5436416071)) (node (lf 1990819) (lf 1153052355618258952) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96218744414351) (lf 83564897206296) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 9298167937122211463254) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484269) (lf 8707800032884510294036) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 138551552508028) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7896125281440327368728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1062934734143586324) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 7305739412282139934768) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 954875276826345500) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 972891879123910736) (lf 1728667) (lf 1728667)) (node (lf 3219847) (lf 1153049062452035672) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143286557491204) (lf 3408193) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432214152) (lf 105562780467230) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57730333810761) (lf 7896026214343152943150) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1153018271025725452) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 819738698689265688) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513254010252525640) (lf 972862740790706184) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1958063) (lf 1153030366324899862) (lf 1958063) (lf 1958063))) (node (node (lf 100615582834823) (lf 918841536568459288) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 109955994861596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 936838887815544859) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 1153052358302613552) (lf 7986683961) (lf 7986683961))) (node (node (lf 6509813785) (lf 95668451000366) (lf 6509813785) (lf 6509813785)) (node (lf 16980091053) (lf 918828887084204062) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1071984265065775208) (lf 16980386013) (lf 16980386013)) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p33730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a612682c51e6e1ed479886bd0d221bba8b3c6990fee21ec44f9165889a153c0c4515d806201f2867c21103420dc48678080a25f3c8c7978f2b22ba3c84897915384be3c6a897cf2b1e46454c02991651e3a44bc8abc69d0d3208443f787f70fea246c43d88db0e2223ac44f883f1e62455c35e87370c85459634c821100a606cc04087f511b620fc11e9163859a4586798870d1e6d457e165823ca2bb014c0db877f0f0a020479b8f351e661fdc3fa869d0e7621ec46d889f107e455c78d9159071e3bbc2ab844d0d22456e3da8f30a2b31ddc3da854f1e621a44226515784221a6411f844d06d6153c3bb5155858a03f28a9cf231e56014c79a9149112a24643f6912ea2a3227489b823ca29f3cc48a6c7b51e6d452e02180dea2931a542aa844ca28f246447686b0a28b0b1407c51438d1a068c8a0c07f227f1fdc43d913d91ea1ac289dc53f22730d5c0ac513791b620fa89ac4630d6144ce89287b51e6944c685888eca25f06cc0404583859a08f2298c6710a62110a2c0c5810bae160a896c07320c144ae2d591298a3e15fa893c5330885226e02e84630abe448c44d8176800b013c0bb800500fd44961be911e9137444444d4b558346155c5aa51238d2a157c226512191b61fd21ccc6a900ce11621cbc39707a20e62878c03d01fe43c20bac05503d605d2851c20f2145447e1089112a23b0844165823d01d2446e41d8805921a201288cc57108b1445e007800b03094456108823d15b201fa889c68d00b608fa229c43308a5065e108811f032e0dc411f8177107a44464828810a21f01b422b4369845a05441b2c36907960d92886c5fb0c2e18ca885c56f08a544262e7818d882e1efa0c4c18d002e06223b2c12902a51d863b286490ec1441e3e88636a20b2494423c909108d440e14182d8a2031cec3af50ff882a0e4287ec65f004d43ee3e58638a1f321ec47a482f8422112c44b889d1236236c417883f04460e8411f4221841e00cc1528220a1ef04a40ac50f58d821b9a879c0b101e543c605880d8a1df1cec3b150ed8f9a10b2875c21521d31aac126463b87ee104c21646398c76173c31c4879878e221c43c4869922a21a2873c1e101ad43962908740a1c702c407a50e1842e0a1c01350df889642ec04050bf80a642fa86ecffd077a054a86dc373047d43662088426a1af1a6422550d583920552869c2150d4e1982868c21103360df403c90cf847e2b6607d87ec95672b64559874515612b663a3874b15b1433603e90cb905e432648d87ee90af243442b50c78d6208f4862c0fb11d9430e48c8852a18342c445950bf889642f603e90bb912a24643f650b9850a0b9245ec915117942de0f58a80a16b084441b8895047e1da422650b3880a1082489c9230f1a1f963f28912a163246444a50af8baa178426550ad841e0882855cbc316fe07f4575479b8f261e6a854c0630149429e52281f9149d429633484750881428e1a0866b006e088a850c7590f5d037e094815481b7036c00680dea13f1804265509d8c361dd43df509b8eaa1d3c330509987e21b2c3cf5097882618643e787bf0d460fe42ff87b10d8210c284ac6190f9e424e20987c0a12340f4411508f8c0a1ec2218c7af0f621cec33e866082bb0c2c396415782ae003c0ae442f88620f2421747df80121f7c3ee508d8d8612c2814c07121190bfe17f9028a11b10cc2bc86a908b5422e20c87c2a11319ac1104835886620d2843c4170f790b7e2b78458816b02d416f80f2a10b1aa439d83890eed420e19983dca1030cac1c9507f8252062a839c43320e523fe48c88fea0fb350c2f1507b91b6224283cc91b105d41de39d8776a0eb0ce41df50738ae2121c22a5071891241be34f906a906b15c424384588fc71f8c41a40b783c202da836c43308a941ae2198456a0d31ab4173506188664182833c01d031d419627687e71049418e12686a70d561f0a830c6ad08ad417e10a824ca0bb04a40c2505b828e05340135059850a0baa82bc6010a894156219845aa0a710cc828c6ad08b5413e10a86ad0499413628f854aa09722343ffc90d0ffd41261fc842c915324ac45448fb921a23ea823c5ff17c9411639d875c90c717f426547eb8fd6218a821c91b11154106000866d0d9a110447d890d1119230e46e88ad9256230a3f3c7e7115921164908844a07f247c46f48cb91ca232a81ec7e5118d40ee46588e510d540e644888db106540de42f8915102d40d6445891b11dd40ce0f080f4a0631e441b98788a04f1d1c1f6879c860b0c14813502f90be2454491502d850a0b9a815c7e9124d40a61fb8426a0430fac8105027877a109a7fdc3b91ff5409610b821907b9408e14282c0a00b1e4c80250218f2617e43a3879ca03f100c80448159242205280ed00b0841406e11383fb05752176490885ca03310d421b85e2a02f1cec3b050158b16146c29c50138a361592808c3e707ca2f6a807c28507f60f72806c793074e1d1c210879b2017247c43f5009864a0e0a803c3b503a540162fc879ca007053c0ea48e9905a03ee48c883681f303e400a80fa910b1fac44248518fd621423edc7db11d2190a426c909109921264958848a00304a40134fff8a3e151a48fc921123d207e495881e904f23944134ffd876e3fee1fa842690370fec15e47e98fd2206a7fcc0a303a93fde36383db0bc5) (ReplayFast.packedGroup 6 0x3cb6300854688af10cc22b424da22a3cb434f824d08ba10cc8db845780ce115a8dbd1b71e3638cc0289115237201c4777803123763cd434b90d0a3770934796847b1e56445434f843308ba442a8dcd115049a11748378f2ca36f3cb488a869f0866093422e807308ad457635e86f091f3246c47c51159e4644548ae48039232200a481c90d120544567968275222946d6151866d098646028d9d0c305ed460e16282f6a2cf070c8c15163803a03f28aecf231e5a459c796915d1e361a6402f8f211e3a107c8b1918d842246328d8c6f1108221ec48351af8b7e17042fd91ad8f9646ae30c8636a2d30a8c26180c490e324ac43883c6a2c305dc03c87f3902224143f9515d9e5a098488ac24d08ca38ca126cf2d049a44540368e9d00ce38cc0388eef00e63c6c025801b22d2457479581a301021fd446d883f22be1a4c8b0515da2d2123434f915d0fea236c41f915f0d2e442c79a518984220b2c0408ad9047144561268f2d222a09d48c451a1882643b28c4cf2d049a445471991891e363c8c34c91a1235609c478e51ab80d23a74025915f106e46a648c87ed22b9457e108915ea34338cc777819b234146960408e32a34338cc018804b00fe1fdc3fa887b11b6227c41f804b1dde3c8c8c48f1b0d3211348d0915302de1aec58151a183223c8c71991150096468403481c303763a747958ec9005a01ec3fb887b113e45248d251a19e46462478d8e33222a012c77791a11c663c8c34c8f2b0aae113444a89190fda064404051a1832200c48d0807ea34f210443d89070ddd46860e48ec900623bbc34c87ef0fee1fd448d887b11b6222c44f883f2246113479a854f0d3a454c1b590770ce23cca8c4c25f222b3c8c88a80631dde3c840ce91891ddd44567918e331e42012c8d0806f00d23c6c74e803103621a6488a51a180623c840258eef2342469c78d51a1834246828d3cf211dde0684018804b00d63a7403d87f710f6227c89191a5a2b6468e8a78f34a2b71a44274844aa22b445416582d522b63c72338c6710a6e110a8d0c07f15b2467e1b89152a33b071c8c7c03f014909361268e331e5a463c2a6c4330d3e124422b45498a9217442a643459d923c847998365068a2cb28c7c24d1c663cb413a918ea337017c8a9519983263b228c9cec9232639c28cbcec91ce2078c57551958896226607588051131464e0f18a6aa32324140f5881102f1462602e815f1e4209841398f1b1e3a084434c8371047e210443d889f089a155c795849923222ad48c4841f1575464678e8f21013a2cf48c4841f1685463e7918f2104c23c6c108805f0d323cdc392870d1e3a3cc420f82cd231b08f417c90c3a18620da8c5c7cd085d462620783910796109a8c3c919101d46161b8823ea2e714fc8b951838ae60e240c440838422020a8c0c6bd0d9945fe08f8176a2fb010c80051198d3e10cc2469118a2f7194c32a8026a2f30b1407b517786fa448c8a99137a26e22722bac5750bc545d603f802d1d910b7e219869d091a0b7a2a0c61b0f8109367968541049945ce3388f32a2e342ec040516f80a645222a0c5410cda3cba475c1b30101190e48d88eb0c8545ae3d3807aa2d33c748b3c7251e6d456e3888f30a1b70d5c864c1a71d911dfe058810101ed020e34b90da8103020400080828d8b06ec83f424d9e5a150412646958e761e8c3ae45418e323cda126cf2d1e5e1a548978f2b049a3c6c02885411e4245743f7891b11161dfc0188443088214c429986c50a52130c7998ec91e6a39c41ab837d00863bbc0dd90f68eff014410887ef0fea246c46d888b107e08fc34b8f350d8b00c422185310a661b1479983571d9115068978f2b00a206dc04087ef1236222c3fa88db107e01443bf8f371e6a15041b58371219215e47774541842208fc349915a849b093412f8f20849b150412d8f1d225e3cac0db803101061fd446d88590499432634f87770e761e1479947a7a192222a3c2c0310a611b1601884430a6214a4799867921dd15061b5912f1e5606dc10a869f08661dfc3c28f371e6a3ccc1c7838b071a19e439d8eef0cc2013c04087ef0fda246c48c888b101e15040bb803122cd150639d8d81023e3b242a090550aea15dc2f186c507ba0d6c3d3875e8a8315043d2875ca2cf162c221515784221a5c1be823ea25f1a7c3eec433091a115a34acf2f1e5a3c8c029912f006201f43fb87f510f6236c44f883f0fba0dac8a98f1b0d2a3c841c383851e6a448c77746959e5a014c018807d0fee21ec44f86951dde448c79a91570d22453a8abc0531e5a00c403e87f511b620fc3ee836b22a63c6c42c90bf1e5a096c1208f1d1e6e107c8ab469580a600c403e87f511b620fc3ee836b22a63c6c42c87f710f6241c8b58f350d2a42fc79b87251e3a107c8b891578e1a3cc427482fb1d3a0a8c07e80b11ce1454e1088699047d1f76029803100fa1fd446d883f0fee21ec483889f0fde246c3ee91531dde448c79a91691e36084434c9157047e113411e8f1d02d60b1416580091d3a029c07e51538fea236c42c87f710f6241c3f7891b11d61fb448c916f1e42070c8b39152a2df45bc79a8695216a3c6c12d8f1d049b107c350821504b63c741269171858a0be28b7c69d22d615cc78d877704221a6439b86430d7a453a8b6c529088545a6350821522d145ae3508215071e)) (q (ReplayFast.packedGroup 6 0x236c47991d2a0ef0b348634f2fa18a1ac2483c24d0d1619a448388f50899241e002826f1e3a0844126868b1e5e454c11e8769120d3cbe126868b23aa2102719c2e116ab097400242e185c2202a463c7871e550b861268f2308c6161c7908ec9049a3c8c3458d831afe0b84334877d118e1ac244dc0391072210448d887b1116227c44d48c7807223bc476891b1232222c44a889b8882110c226844b0a6a14b430884a70b9a231c2b24345801a03da170cf211e46001444d8f1b00ca3c8c0028e3305c23a740f58b0301422912170c0051d923c8444d8f1b04b2047c126868b05c202841a248f5a2621ac2170c00505c203fc8cb489b849a1a2c8b3884110f623d4334913486eb1f7c44b43458cd200e41a283751e6a1aac35888ef11da246c48c888b112a110c22685370a9e2d521bac37511350d1612080f885c309343578279042a3c8400280a5068a00347978b3d06ea3cd4355873b21d21ddc17182e10746186c3e087cd16853cbe12080f29c670014051809d232638cc85b8e9c9c67001404e90e291770e14037905c800b38cc126847d00091c7e354910a88b7237c49088ba800b38cc8ec8f1b00a2476478d871f08b600147958e33049a1dec79a85791dde19a401891428feb19a4893471f88b6153c0028f2b1c6609348b08f2288b745340028f2b08b63c74719824d0ef61e0479a8f331e6e414c78d868d00a21fd4777838920ee1ed43548f311e46454474e80690d8a3b2483f87f710f623d435886650e3e3cba3fac24d0ef63cd43c08f3320a63c6c02881a3237609348298f1b0d1a1fdc3fa887b11b6227c41f911f06d641dc35491cf1e45414e355838720ed202e8e58f2a84af01cc8294005849a38cc405854f21b615bc79a85711dde1df4790845b1e3a095c78d912506fa20dc41e8919120a1fb4408819b0009202e22d8f1d1c664534405805123ad202e8ed91a91dde4534719824d21923cd43bc8f331016070c8d2c53f06ae055a864d1db21b646a47778071229a38cc1c490c92349476e12687f723b221ec78d88f50d1a474a8d4ce332352066c8d251a9a1b609343fb87f510f6236c47a883f23b23c6c3469125223e3cd41b586a9235147668a6845b04ae3c728c2c66922814536790914d23b145d6108823ea2cf08443469184a29b1fdc43d88f5049a1df479a914d23823cc286dce331e46014c8ed824d0d16459c2a7844d112a24643f69175113a236c41f845b1e3a47742b991a51e6a1de47998f37084a095c78d8211047e0dac86d83bea3bb47747775175832207248ba51679e46476c8ee8eef0386459c79a8e3300a60934345845b1e3a1abc3bc8f3304ae3c6c85a89190fda46940d38ec90a7e12742df51dda2ce3cd479191db1c66014c22d8f1d22ee475e12b8f1aa2cf3c8c8eb916723b5432636290c8a2a308448ad82d522a1475e7918eef1c66066c8eb91a4a3b7475c79091d99c6606c48d251d7849a1a2c3fb91d590f623d48e9c24d23a319a435851a3871e468a8e6c06f042a0e3c87451bb806201fa8d1c24d0f062d563bb873b1e651a5633e8694920f0b348d1445ba39a38cc22d8b550a9e4744791824d05e21abc13d89071dde15e4828824c920f093424281a301020934828854f23a23c8c039824d090a1fdc43d91bb209e0b14377c90711ea093479b87b51e621a1c377863f0d6146ee8dd824ca397472c12651d1849a12148b0c68b00a611340d99160a3770e1c828c77b1e692d565aa8433049a0bc4357827b00e6414283fc02d035e01fa5aac24d1c66116c2c382f10d5e3c8c25091cd04f6014c126868b090a2d54764802d035e01fc8b087f7229221ec79a88f523752d56126848523a22d54777806f070a41fa8e8c053049a1a2c24281910376458477791cf8aae11328e6c24d08b6472e3c38f208b0708442c151c98b9a231e463891511a545ce33491730d61471e3bc8f32a38b1a348af51c380da41528e0c669237f1a1c358445b88b63caa8ddc6ab070e46a683b91a8a2cb1df479a480b9d9200b40d3807e88b70bc412686af04f6202c777806f22ca10cc356857108b54596178824d0d5e09fc4058eef04f638cc8b28f22a3533ccc33386b0a2cb014c12684710d160e1403791652376153c22691a9112946ee0e1818b025243228b2c053049a11c43458385038645848b2480b9c66066c4055173806245c64798c8d91b61fd403e480b9c66013c178824d0d5e09ec405845d191a10cc03986ad006201fc3fb887b11ea45c479a856f08b545c6126866908ba450634486b0991b202c12686af0939202e71982f1049a1abc13f827b10160dac64691bea1f343e43fb4c8d809e0934345847122c2448c2268f350a9e1aac83b8f330cce3234764802d228132360e48c8d0b7d4586126847122e1323612684710a5245cc018916b0885202e02791c11d9200b408f880b1e4610cc03986ad08b2153c8b0480ba3823b2408f802d009e09343458471237601fc1dd83bd076a1fbc3fb87ed1942323448d887b1232202c44f880f224611340b98f350a9e07e4355907702861d2c79951c1839246ec8dfd12d1e4546f629f85c30fa21d828ddc04f049a11c459e83871e6a45c4891457795b201e22bac5770ae921663fa82f711b621628dcc69f236f1174835511980e2446229dc53b0bc5445621980710af211620cbc05b032d) (ReplayFast.packedGroup 6 0x3bbe1b8809d15693b26033906c9d3b019c4724e9b9afa178a3f0c7e1107d39c625f84409c67110431e844a9b0740d48e84d81a18a4742495c68b09b624aa6bfd1d10cd200e4477904308852d5602b91c4969b1a3411e492b889643042804921897e4292485c90b0ddd241e4838004923720d434c89198596242a48ac7cf085d2436075911b0479242e44f86c50479242620f82cb2319241e239845f1e4924165a68b0d03f22bd247bc69923191156356845491cb1a7c22a48e3809e434246dc05722392366346907691af1a448a848d5842a418a469c04d23892346028915e919f017c8bb48c780be467a45fc20f211122de3c99098915f425c84a47a18f261e82112c20f0449088e107822283d307640f448a7873e407a0fac1db03e908e61088238847b084411e423b842208ea443c793204d1e763c9879c8f3f1e4c3cf439988f20e62093c887024d21b6443886c9053221c414481d910e2072404c8e51011229647288e29147239445f489d91ca22ba43dc8e5114d1fde43d87f68fc3236c3f0489191b62272403c8db100d200646d8800911f2424452485f922a217a3fcc9210ff11f6649087d891172484451473992561ce235fc92b0d7d20de4958836815f24ac05748659256219243ac90d116d20ae486882a8ffb246c3fe40099232002239cc90b0e711afe47b86be8b9b23642e6487391a61732420c8d50b9920de46785cc9013235c2e647f991a217321e3c875078d1f6643983c6824f202409340af8ff202ba004c7d900111f863f08008906b1a6402f84db089520463528452901f01648ad480d8b4e4432405c46f22dd1de6219910e844319bc11046ef80be435a2bcc43521190bfe20882fe8aa701c4839455180e220d2258c5fd208d04ae0ef812a8523085c1484459886a12c211ac213046911562198458866f086419b438b87e64012170c6a922290afe20b909c849b01cc82740b580b2017c74d40ad87ae0f4c1c94005849a3c8c05a805f1e360014056825d057d0b0e28f857a857f0e2c790424d800a02b40318433049a3cac247857108a90936056824d0f0e1dec3c08f211e6a3ccc2bc908482e704a489c40ad800a02b40328eef057e017479186ad20d609340b98f21000a3bbc15f805d1e46123c46342bf82e600140568065016a0b8435691b683cb0afc1e682c282e7001412e80ad9dde3c6c40587791e56067c7778f1b1016093434682111022117433480ad1e5e444a056ceef1e36202c0568e9d049a016c408845d0d1a08441be8f3502e63c74165823d108221ec37741739dde3c6c405877916aa3caa056c05b016a093400288110cd211743468067015a05cc76487791e56084435888ef11da246c48c888b106e08f416280fd000a00fc1268669003a02c47388035088614c429491391e6505ce40887791e56093422e83991122236c47981438cd21a3435840ad849a016c05a8005102211743bc8f2b00ce08446c18d7f038a027c764811f0a660e6401c8889111e246448287d9101e20340048143014e079c0f280ad01ea3a72056c05b03d605d405680ab02e6154c2a8837706f60e362e683c7071a235a3fac4790fe9204602d80b50ef23cac002806720d6093435490508ef3001402d80b5049a08fc0e58f3510221de47998193234a3b22408c00500b602d411f8f3506fa072c126911f107a2414408890702ee047408f8ec9007e44ec8e34907800a123c03384330a9e1152405c24d1e42231c7778f1b1e42093402d80b5000a08fc8b242e185c2202a1ccc0390fe90b8600280b5049a38cc11f8f350d120b8444d8f3107323c6c83b89069137123c44ac06710ef1a948354399891e019c83042e1849a001405a823f1e6a1df4790423f891e10cc2b78398816b09347918463016a3c8411f8f1d04de001211fce33049a3c8c345823f1e6a0b8478d914721690b8605a8876847f38cc05a8f21049a3c8c345800504ba431c78d40b5816a057c170824d1e461a2c6c18d7f0f0e1df41d28f2b1c660e2c78d823f22a6226c764438b849a1e1c44a8f2a816b0b8477791991e46093405a8f1d16aa3cac231838a96ab0014126878716a90e2e05a8f1d000a3c8c1c58f1b047e2d561378f20871702d478e8259000902d6791824d08c63bbc12680b51e3619a47918d811e6d02d6002838b049a3c8c34587871e5642dc79180b510ef2d54790463f90ae0be21c6c8e510ed0d6e19c815885c33c8c002824d05c23cac23687870ef63c8479a8f3704ba18fc78d42e19e46093423182e11c660014791835b1e3608fc790838d1dde3cdc4838d81849a1a2c83b8f3122664324362c87b10810e3600281c7007e0934031812922763ccc3bc8f35071215cc362423f9c660934345823f1dde3cbc8b3423f9c6600140e3824d0d16018c0949147047d0d6e002835b07170974790435b85c238cc1268f230d1623d405ac24d0efa3cd435587831e661cec29f8f37000a01940e3868b1b0211348ac854f071a0e2c2de85bf0f6a1f1c798901722b60d6c74e83dd014202d244ac77d1e6a1aac2b991a2847f084441b8895047e43a6226836b0a9e062a719c669049918fe002824d0f6a3cc431f890784de3c7231fc2110d160b3483b823d0c7e469a170cf23049a118c1708e331e36241c79150db820a03d2864c24d0d1644f2863d14f20ef084483b50b7913a))) (q (q (ReplayFast.packedGroup 6 0x20cc83d9126834b018c0828f7d014a098424b8f591fa2017c34c891b00763afc11181a510593bbe03190051072225c01d8eef11261f8c111891904c23d6402f869921d2466a48cc1b9037e2462802d0431ddf00ec22185290a663bac0dc815892333e6c1a08eea82e73cf448c8173219124660828f7d005200fc01e8eeb1d2614cc14e858082e706fc236868b0f023fbc48c85290a6605cc7754919807619ac221883da0864472362d13d1fc1069685890050a9e113208ec05500c63f840828f7d023a00a4020803f007a3cf47758e930a660a740d2829d0d8a160623c913a834b117489d411d80aa3f840d28ebf0866018c2c08f59023a1174248848b1fd23f44334868d0d6214f44778e93208602c487883991e7a3bac10990008d8b41bc7f4458180c61ab4835825d1f36124488a41a580aa3f84070811d09223fa448c81a4823b018c05281bf1f36047488a416180ae0b2c346918c823b018c8374055820a3df478781611d2600f408e8ebf00aa16047dd80670d8a3fa4248826111ca02947ac854f032209d41658f9b06e208e48c8883c8d8b3f84362868d034b06947ac46c58b023eec0338f0f023a3afc02a81611d2600f47f081051efa1b147ac82cb047a20e48218919014a0e64887491988ba435a362c1a51fc11606787811d1d7e3f842c08055020a3df434c89190aae118422641a584ba432208ec1611d263c3c7f0811d034a16067ac825d04c2444a0d2c45d227a3cf40d28fbb09223fa434690f0834b016c05880610aae1a64226889f0d8a427208ecfe11e1e0584749913d1e7a01840828f7d023a3e6c12e82751eb23fa402d866b034a3eec2c0846d159b155c56641a592a22364899411d80c200f4052819101623c3c3c38fe91fe609847ac805b06e2069441e883f222222443868fed0d2604743918fd11dde41ac7dd4eef8aae119c226411d8ca6195434f80271f7604742ab8176834b45e411c41619fc2058475f81a51dde44f6134826d22253bbe03080b9020a3bbc7be513b8cea42b481c84429ddf3cf40f2829d152e2546239847908c23f447778fe8834b3f84051845d1e1e04147be89511eb206947cd826904ea3cf47f48033053a19ac34690d1a26222fa0d2c39d034a0dc41cb8a4c92a302e40828f7d04ba094c7cd8f3d03ca069414e8a4682c3434405190d101523c3c02a8fe102c23eec2c08557033e29620b0c0b90922122c7f48fd1099a00d425f892112a22a0c529888902c2002289cc2751f3543467878fe103d64344540513587a60b02868c1051efa3c3c0f590d11e7a09b489a50d18172086c14e81e514f1041608290d086eb0dd484c4425884a3fca417c2231e7904161378f9b020a20bc775827304ca3fa479e868d214619ac898d079223b23bc3584105820a3afc02b882f1dd644747e8913104de3e6c01c82651e7a19d41a08223105a03ec1398fe90d1a459c231823d1e1e3eec16a85510d4a3fb2898cfe1226244d623c8fe8a26721dc7f65131a23a1c9c7e8511d88ea3fa488dc7251fe520be4178fbb00ce446c7f0848f063e4672417d0d10d32041475f911d021e3f4426d810b1d260164139826f04ca3fa47cd8f3d08d219ac019882ea23b446c7f081c704b23d6488e919d04de018c1398f9b072e3c3c7f4846306e2067459e511d820a3afc22e805911ae3fb438ac7151fe5446e139826f222743247f4454d80ce1532887d10f1dd53bbe8388fba820b0414030827304b209bc7f48f591f36444c88d8eef08ea11e42318fd11fc23eec8ce8eeb20da154c0cbc54f032e3c3a88dc45d1ddd3c8e23c8f22a22b1e1c7f451138d1a434612c8f589ddf09cc7f4810521a23a4c12c826f04ca3bbc79e510b8c5e3fca777c0330cd63d643468f9b0a7a47447e888ef11da410c83c84410886428c85682230a523bac0608339007e442c00e8159014606e478783971ddd442e03090b71f76122c53550d1a1a23f4412c82651eb23cf4346847521e14346058810500c2442c7f68687007a434405282591eb209bc1328f9b1e7a0184878847908c63f847dd81c1038e41b47878eeb0a9e065a878c03b0cd61ac4477904320f2110485684b3052643c2868c49521a23f82887c787038a3e6a886c7871fc1442e16e80f68eff0b743bf50d79fc23afc6c08f7d21a309bc864c7871f350d6e01d8443044614a41ad4d818d1a3602863c8670705134e028907e899b13342e984d2a00b03ec85b919b003a4012053c69900be084407d90b1216e466c22680a702d60022862c69900be0b3426c890aa0a300e482850b78d32017c85ac0fb213b45e411e4d8385c61a9c82f453d9b06248229dc53d0a75426602e91cea12f0ecc213508d881e10a2459c035097e22ca719c847078d22d63fc88de916713fc45a88b3208642c4719489980b2203c1678898a1130cac1af50858666439283bc28d0cc103b602a80eca0e73c6c490504b8cda02a401a82a3018a412c22040ed83d603b2831c4bd214914063108500a0a314cc21f504f882e0f72823c3570a8540d60f58a84a04f1a9482a501f8bf6151248dc057123536066c08b5491eb23d42255017a16223b48e8500586d6062a0a4c1490255248601a89209e6f2944566816515013cd633488d89e67176431b4f3185962432795c1eb15fd3c8e2998d7e9e431f4c2164f1d8c7a110278dc8751119) (ReplayFast.packedGroup 6 0xe416282f7052602c408e8fd100da0374259850320de18842468fe08073446c7be8fed006e396c75f86f31f3600e407d867304be3d6201cc6f31f361bd401b8e5b009a1fb403e807900723eec01b8e5b08f63f8488c80a68deb00dc72d802f04d63cf2379c0371cb600c401b8e5b22363df47f682cf009a43cc3f690b111fe1bd47dd90f10de51bd601c880e8ce71a4c4684343868619ca379c6f30c821bd2878cfed09be43c42448fd0a1e700dc72d807d00f206dc0d08fe11e1e44642328fbaa1e300dc72d911b1efa01347f684e921e23eec787906f034201cc03c8f590fda1a4c07d88d0a1e313a47dd90b780e241ba85ac6750881047634f811c8c7f1a4c015863e8ce719cc11150a9836601fa84ec6751ce14176348802b09b242fa7ffc4ab0d8d3bbe34f8778949b00dc72d805104b63d624a8c1b31fc1242e01b81b11cb523c6162890a91371a4c028863f85aa0e9603e834595b208f20e0c47b1fc104762448778820b00dc72d8195035e3c3c88c8fe081db00dc72d825f22323e6c0db8fe0814f066c7874039806e119472d4037814e00f401b80391f36072c0e08fbb00ce123c052810d01fe3f4475f811d006e029c0e08fbb00ce00f401c8f9b0396123c05282751fd204147be825d1eb203fc75f8b551076201416580ed20b9070601c8f9b03821a2c4a841c180723e6c4a88463006e04147be8669038201947ac80611d7e2d5407d88ed038e3f4424a883f1122012c01c8f9b039611342a7910b0b810706053803d006e00e47cd81cb020a3df40e080a504ba043407f8f591fa23afc234891a838319a40538037020a3df422e84951fa2071c77788ed1eb203ec02f891b047a3afc16280ff21e5029e01c8f9b006e04147be8e9303823c3c134827504ba3cf47f48f59053a00cc346805b117e20b407d915f1d7e01841a2845d091e02840538fba868b00e47cd825d1eb204147be81c11e1e016c13a8fe90d1a09a479e8e9300660a7445f882d01f6457c75f8061047a0b347f682c520f223bc3348037039621dc7dd81c71fa2041c1a280a4838f11a435841c19d2600e47cd8037020a3df4134827504ba3cf47f48f590cd60a7434690e9105a20c483c80fb10ae23bc5aa8ebf03823f4435882f708ba11a41668fbb1fda15c440841c1806e125408390b50aa63eea01cc037020a3df401c84990c7e3f441d281c11d2609b40e38f3d03ca3c3c14e9119152e117c7dd41c1874a00dc01c8499007a07040e38f0e8383070485441c7807209b479e803b0cea0e9401b82611eb2226c1ce815f06e242741cb883920f243241118eeb0752071c52643a58c7e3f4401c81051efa09b4130809d1e7a3d644788ebf01fe3a4c0f2829d083e13340d284bf18d60e941d48c6518ce24262078ffc91e3226c0828f7d00ae242231fd0f70071065e2748f3080733fa40cb8fbb08c600e20cbc1971eb201947f480371ffe3f4424a90608073065c7ac80651fd23fcc01b8fff1fa218bc44d863f020e00e231fcebf1fd23fcc7ff8fd10cd204147be889b083e1c4c3588fed11e20b3c31f4039806e1254334919d0a323bac2598039107b20f422041979fd23fcc7ff8fd121e2065c025806700c23eec75f846311ae42da878cfff1fa204147be81071d7e058620f8160832f3fa47f980371ffe3f4424a8669020a3df48ce8eeb032e3eec231805f11b242de3898fec832f00dc7ff8fd1092a226c2a981971d913ffe01b81051efa226c23a91d10a7a23b474990f1091e3eec7778f591b023afc03080ff016242da777c4750a7a3a4c8e888ed21623ffc22580591ddd43c68788f3d2222094c7ac5113883e0bea888c1051efa00dc44d84750a7a3a4c01e91d111da03ec6c0909d1d7e3c3c887c06101fe070405250f1913600dc3c18fef08ea474447790791fe619a4851803b04463bac19c81c72379226e01b90f11fd21a1c3458fed11363eea87bc7231fe543c601b849904c23d6434c86931f7622547f650e980660a7485650d78e1a3fca864c0390682088a85ac05f00c600dc0e081051efa02940068029008200f479e8e93053a42b485a882ca13b016c1b89174a0bb3c3c2b88ec89fff1a2c26d8eef9d7e43c41298f3c923322f4439486f8b9e15fa362c0d309990eae0a78ffe82e705f40954037806e1b1479e411d89be44ca01bc037013a04747878fe102e63f440cf83aa82e70474787821b006e3f840828f7d021a3a4c0f2829d033e0284043817316250eae7f08473023a3c3c01b8105034a03fc75f81eb01422c0a0d2c4f304363df474981e5099a0a7425f8b14823b00dc7f081051efa018c08e81a51d2603fc0868ebf1fa211cc7778f9b083e06d448c886f200a3bac0dc83aaa00b00ec33a912706821d9644987e304450eae3b2905d06720dac1d54919807619d48219079224e110c1118eeb0a520ce448c90f69ddf3f847e884731dde09747ac4eef820a3df46c0895184ea3fa20d2c1051efa0474031803b0cea3f8414e90ad106641ec0b9912708863bac29481b901bd05ce4a88fe0823b024c01bcfe1020a3df408e8fbb0d8a3cf401b8029007e00f47758e9308c214cc02ac29d227500de7f0811d1f7611847f08055023a3eec3628f3d0cea05cc7f48f3d006e3bbc094803b1dd6449c44987e304460d0489c403782e63fa479e8339034a06e477580370446)) (q (ReplayFast.packedGroup 6 0x1fb407d86071eb20004094836b22ea08e434682cb06e104a60bc914f01ca05e47cd8191037a3f8479582d3006e396c75f804d006201f43f8882b0fde410c2988fef2286110c07281290382243c8a6859b07460832795c0e505a600dc72d8ebf009a06f47f081911f36181c7ac800123121e1c1b8d11d1ef905e67cd82d3006e396c75f804d006201f43f6918701f6181c7ac8f0f118e0dc486791671f761a147f481791f36181c7ac8f0f06e200dc72d81a11e563afa0bcc19103d6074c0bc848d0a9e114a8a6c0e5229a056a8a7c0e502520b4c01b8e5b1d7e0134018807d0fda42c43038f59030a0624038854f1f761a64226490fa2860b4c01b8e5b1d7e0134018807d0fde41e40728339121d453601b8e5b00620b4c75f804d00fa1fbc821844120f2039402380431e7a3a4c06090aca2870b4c01b8e5b1d7e0134018807d0fda03ec3038f590c7a19d4334915f1e7a3fa41338f7c921f088c1ae8f3c85a7000401b8e5b08fa3fa423b914e85a319ac017868d009a1fbc3f6907901f622fc11188d3169a45d419283e905a20b4c39cc87110860aaa38ac3390d7f07240ab4175805a11ec89340e59dd600dc72d80e51f3606b43038f59005a3afc02681750c7a01e43f680fb22be134e38a8f7c82eb05d47e88eeb00021c5c3878f7d22a23fa20baceeb006e396c0728f9b035a181c7ac802d1d7e013400080790fda448407d88f302ea3df43888fe90d1a120c35841758c0e3d6475f800116aa450a072c0371cb63bac01686071eb245347f480e51fc2121426981238fde410c3fa40e58b0e45347f486071eb21a3401b8e5b073a00b41088ebf009a00043748e0f22a601f43f787ed208603ec8c38b4d22ea0b4416980e51f7605d47e8812306ee19a422184410a6e14b425a878d121e1afc39c87da82473afc8a68fe9006e396c016804d0c0e3d648a9807d0fda03ec5a68211073a1a342c3917505a603947dd80010d4a3c3c03881218ae24152072c02d009a01f43f690b10fde42fc22684e701ca1f7c08f8123024245661c1903b0ac905d600080371cb61a94243855108a63c3c2a7811f032a05d28a9c0371cb600b4026800108ba120c2388fd11f761a942a884531e1e153c08f819500f21fb48c38174a2a3181c7ac80371cb600b475f804d00022d5441f912100f201f40ca81af090611c47878fe11fa23eec3528550a29f1c3c7e8514da1ae00021adc67506b514fe08c80da838300dc72d80310a5214fc0e08442a28f010c0ad4607806e396c75f804d0c0e451a3d2c66b21d1181e00080371cb611f4018866900fa1fbc890904320f223cc221844123a212cc3458fbb1fe61c4c7e880b312423a4a059c0010d4e01cc7f985290cd21abc8a68f3d04a23e6c3c387831fc23fbc83580011c1a41542d680b321e61e94303514d80021c4c0398529006e396c01886a71c1a088c19c874b1fde1d843d2914d0946415487980b3816615e28a6c07300021a9c83551478002450e86b8fe8a21b41542b8910ca27b215c17b51338d1611c401791318cd6444288ec7111fd11c5638a8000a217448447980371cb611c47f6c68b0d61254632b86470ec513863358687226243a2082c02b009a01f2000d133223a3c3c88584e11d263fb40008fe90d0e00dc72d810500a2014c7ac80811f76254429e8fd092a31ab401b8e5b0aa22542082d10b006e396c2708104a27300ac03e511da21600dc72d84e11d2600ac027911d22674484479910b1fda00048e08fe8a23b066c03f511b80561a1c888d13f00f9442e01b8e5b000211f47f450f38ada15ac2f144e180023fa401b8e5b08fa1382878c4b308811bd601b807d1cb5138647a80371cb6138475f804d00fa3fb40008fe909cb1a1c87b44e189c23eec03690e30002040c080872e89c300dc72d80311fda00dc72d805300023fa434390f108961394270844d0dea02e47058e0f21e63bac0d3807f0fde410c88a50f39fda00047f48687006e396c02990f1089a153c22584e509c21bd47e880b91c16383c87991111fc214fc88a88930fee01fc0c8910b0b7944563348038a22300dc72d80531fda00047f48687036601fc87bd12111e64742879cfed006e396c02980011fd21a1c878844b09ca138422686f500023fa47f786670172382c70790f311de410c01c50f380023fa47f78667237e3fb2878c0371cb6014c44f87f711ff01f447ac0370062396a37ac0371cb6014c7f680011fd219a4053c68709b223d2000c0371cb600047dd8465014d041603e802b1d25029e7f680011f761a4401b8e5b00a6446c7be8e0b1c1e00c485f807d09c2139426c87ef0fda410c83c80fb2162160c2268f5904aa3cf433a90e90073110c22085ef0a3613144478840800300e401b8e5b023a3f440538001009e01447878f59223203b47f0848101021fbc82190790dea04747e880371cb644647f08481042a01b4219909d11fe3a4c77580b122f9029e7f6911b1efa00dc72d80a71dd600b408280790fda03ec2c18f590fde41e437a88ff8cea432412f8f9a814f00e408e8fd1006e396c47f8031014d23fe01b84771cb5029e88d8f7d1fda00e408e8fd1006e396c03e87ef0fda1fc482180fb10ae21d42c18f5911fe029c74948ffa13a1bd612a8f3c814f00e403680b1014e03f2379c1770a9e41522c1c6930b05029e021911b1efa) (q (ReplayFast.packedGroup 6 0x2d0c64183bb1921404e2c385af0b6a32c4657861302de1da480951998c3246363e38634a2cb145c3194c83a23a435c5a18ab5073a0c948b28caf1fde2f0c2fd85b5157602741888cad231a0f241e683ff196a17e44348887025a24740e7815f0c2a102c40f886503ea0dfc07080e7046e0b94641518da23a435c8cc8b42a31304b40af81cea2cb44747f7911d156a0c948b28cb522ef0ffc8005165a2ca0e742f88868a2cb05045e1503b864a21a61f691649047102c309816f0ed207d41c18869104540062ff9188994f1bfc20c82e700d60baa55ad11d156a435c8bb8b42956b329c81d83b51569329e18c8ca68d471a8c2184ca7a23a329c800918d22ed464e8be8bd4994f435c88e8ca71fe6469c2f285fb0bfe46346508bc3195e32d41d78c910e9a145c8c951a7a23a435c6538ff3231a32841d791a5a33232428d1c5230255467e0f184c4a3332f0c28b9189232f32d43a385f9232743ec1f585870b5e16d40e58cb1195e046c0a0851b017214e40f49191903a23028c6c1f9076a2efa8c4c7d1221945f62da91798a2e43ea653cca7168608045ab4fef9fde2f0c1008bd8994f45e41da8ca6a2f308048bbc3b5194145be438891d110d459e30a80e703e945961a5885f12461e728b1c3f7062e10b28b0c22706c1456e28f857ca2a71d2c3c651518a2e18e28a7c6170b5e18d28a6c4a709dd450e0a78362992f1d143a38c969d7f0fdc75f511d87ee0c5c8d0510d8dbe1ec2885c927114a188a86bc191200241fc7f98315234142ee2f88886a1570d5c3b0507f83ee29aa832c88b098940ee54081fd14a140061fb8ff3a1563fcc10181f916053fce5a181f7185d3fbe0fd81f919653fa635484529fc30fdc18a8ebe9fa340ec2b44fbb8c2a05bc224906503e93e6e19283ed0e8e221c09b8f7da05e0d2a7acc91f110d3cf61b38f2b87ae0af2787c3d305793bae05c81e49d7f104c3e7842c9d3b17c43a2879c9d271d141c54e5b889215a2707c32510e1231e30b88c69c170fa42f780c1149b05040f4490f8b6a242e2fd863491ff0ef447ac31b085d231e2d3863490f70f3411b82e690a32144458484d8fca248a417c6a908ad1ee643d89268eff1b2c45b80c10e7b249444784c48deb090417246a78fce13b2303c07120d9157620783b3085514be028846f0d3201fc85d844c85a719d4874427194aa29240738a4481cb124474e40b3809a01e201bc1ad2192432c04040018002039407681791f7602cc12d8271006e3d647cd87ed01f6231a01bc2d311ea02cc13880371f35134e00090d701650f1e034900086e31a6411e40ed8d7602ca01bc0ed006e396c485807e834b433487440ed800202cc34d80e5006e396c025804f00a2014c5268f0f1eb23eec07682e304aa09340bc84891e7a41541bb8fd1030602c40d240b3800200dc72d8fe906e23cf4059804b009e01440298f0f1eb23eec12886a7221a3e6a059c3c71f763fa42978eeb09a63f4400086a501ca01b48db80371cb600b437a912111e61fbc83c90430cd21104221892123a212cc749868d01663d62269c0010d4a039403691b702f200dc72d848709a514be29783711e7a03941e38fbb00da0004352905502f23fa42ae8f9b0f0e1e0c7f08fef0b520d740ab455d878e3eec00086a501ca01b48db80371cb61574479912111fd15767f483711e7a09447ac868d078e3eec00086a501ca01b48db91d08a5f3fa41e38fbb00021a94072806d236e41540bc83711e7a00dc72d81910b623f84018866900fe1fbc821853108863fbc294868106ba1e1c3b18f9b1fe61cf40dd87b90afd0f1e01b8e5b00620f1a269c1231fc112a60349163031d0f1e01b8e5b1fd211c41e386f4884b02c407e43c79fd219a488542638cd600bc3f787ed20f203ec45f8223169a0fa4141826286f700bc86687a486e300dc72d83711f76014c8998fe886e3086c0728001006e01b41b88e9301621dfc13d837785c603f21b8cfe900021a94072806d236e00dc72d802f0436134c17887a504fe09ec4198d8322420e1403e804f1e1d0d6e646883e84c71a340288b4d22ea0c9420482d9109a0f1a106c68d0cd61ac20e0c699005e014485f807d0fde1fb4821907901f642c42208443215a088c8cd823d089a129c28d852f07d20c9420482830c220e320bcc06d10ed048e016812320fd05ae022811a825315742ac816b2086014410880310cd21f7c2218441095217bc27787e71081039609482d3006e396c75f804d006201f43f680fb0c0e3d640728f3d04d6098c7f488d31ef9039601b8e5b00620b4c75f804d00fa1fbc821812901ca05e40e48fe10a62450c220844303763c3c0f58191073a41e409686071eb2382c70790ad04460fa40e08fe904e23df414a918906ee0dec438885b069507063f8882b05a2166c060820a82f304a416980371cb63afc026803100fa1fb407d86071eb205e48af91751efa0dac0e08fe90cd2083421283be841b04a416980371cb63afc026803100fa1fbc83c80e506720d4c41741c18c0e3d6401b8e5b1d7e0134169803100fa1fb407d817922be3df4138812882f304a416980371cb63afc026803100fa1fbc83c904301ca181c7ac863d0d321a342208fbb1fd212cc1358f3d215a0a4c1388f7d21d23a4c021835b003a005c06c9071023104a616980371cb63afc026803100fa) (ReplayFast.packedGroup 6 0xbcc5ea8bd7174e435c37f8767211521365e18bdb17260f8c8f58bbf074621328cbc3bb232d464e74e9192a32f1fac3e3919723e647d62ff8619220d47ce28b91eaa3e317fc6505197876a1fac8cb87c6a3df0c1c08182eaa3db185c2d78632a37b1d1c3659199201a2474491887110be30fa8cbc39d23d60c7c28b91bd03f2465c64851bda3d62f0c5d78bbf064a46f28f5ca6b23d307e455d47eba0561faa8f3c4130f9e325a589c5ff162547962f588869e430fe42098f20a3c71d341a551e18f9a23fa815c3bd20070c748c5430588220c122aec3f90faa157264bc3f5077210aa5acc5b520052cf67c18922872b060c1ca4b2d8c3218d2428c61b21250b6616c885109dd20761f78e0b0e9a2074494919896271f543d84a5186ae1d7a4bdc3f508551fae3e383c1167a294428b8321165a07dc589897b12fa0fbc4578bfd234246b45ac8b5107ea17942fd86cb0fd6325c5a987a12056382a596c7d714a2145c31c832103b62e4c4d589a9115e42545fe91a1235a2f6c37f8bd107be0fd42f285fb0f262e9c36587eb192e16fc20682830f420afc48e8e0f1659477e489838aa3571f3c8d551d58ed23c5a83fc0e710452cf659e8aeb03f62d5a59ec1f703fe2f62528d07f14a12cb659e81f7177d1fae59681f7175d1f1e3f587c7185e0c741ce918a8fd71f1c61787cd0fd52c0e19f81e88fd71f1c61787eb1606472e1de91d4a05f40bc1a447eb8f8e30bc3f591cb188a476e18e8914a39708145bf4c4786424682620d199184b40ac0f44bfd8a1617f48d647eb8f8e30bc3f583b118491fae3e38c2f18820f045fe91cb188e0fc48ef87eb076e305a3f5d1db0e8e0c943f551df8ece1da4621861b08261f343df4c418b46165c2cf8c45188631048eec7d7118f17ec46351db826e2dfa8ecc32507420d228ebc7d323ab0c7421751d38bce166c311508f8dba423a8e7c411061610b22e5c34b10b6218443888a30b9614e28e5c7c7185e0fe454084130f9246a618d842c8f8f1f1c54051998d9617d43d049d18bea22da3e3c7c713a140461da8276987f0f1414a8348987b129c26247c787822ff41f18ca116fe17f461e80c10bca17fc62388b7124e1fa40f4812d12461f9448e88ad0bf631043e391a90b0e16bc3158c43202246643088c3ea3530f045fe83e319422dfc2fe8c3d018217942ff8c47116e249c3f481e9025a17ec6208e0b182e1f1c8cfc09d077607528ccc51b21ae15941ce815f013a073286bc58b0e8a1e3284bc51b0b161592800c6170c6d1f1e20d8ff287831f1c20d83c11fe51fae1a5878d0fd6245a7c1c8bd0a71273e12490fe87830f047c189cf188d3e0e3e383c107fe40044e8cc45040e2dfa4e7c3c115020f043e389d1139e0c645bf8207188a145c65085fb18821d1474989230fca45e43e585870b5e310c808878d0f12107c1d186af1f06309439a90138eda1dcc369c6db0da61982808c7670ed244246124cb18122046a650c5172359285e207909691431d1c81d47c78782447461746a3844e0cb41af441d8826109a1e0d0d7223a0f0420e8b431fde2f0c55d90110b0e16bc2da8cb1195e146c2f99199196a0ffc2ff86a3114222e430c87c70c6e1ec43d784f30a1a1b243a18cab195a14e4253919e8d47286450b88ad202632842ff83ff0c321f1c20b87b10f7e1f0436a86a2a33316d465785f30b5e32c428d85870e8a3a4c48e8923115a22f48098539194204b40a08c9122b30fec8ea5011a3962aea7c9c0cf23a51296142830108320baa20ec3c1223a07e47f98fef083a12947c98baf0e8e40427c9c1f91fde12943a18f9317aa1d14808d19917b53e4e0fc8a6b1f260fec7f7814f06c60c8c1959158894b1d0c2da8bd50e961d145d78bdb07f617fc8d4441d83f229ac88e8fef1fe6101c1e084a5175e0fec8e785870b5e16d45eb8bd50a36404420e841f0a2e40045ed85f10f3a248c3f2878d0ece1da45df86190f96442431b501187f640045ed90110be21e744918929117a221429c8421025a0e8c5df91d58656089c1af51d38196009a8d3c311044e09da7c9c9a913560e8c5df832b013a0c440ea81d3029605140bf91a7004e032c80d44a583f244747f78ff3094a3e4a8d2c7e709dd3e4e8c98a6a894b0ce40fc8a6b223a3fbc7f983c103b614a48e785af17ae184c28d83a7234a0ffc5ed87611f261e4c2f890bb1f3e2f4448e862f0c56034c41b84a5099546962d78bd70c26076c2d78bd70a36027418891a517a240047c9c5ef074e14a419c8bdb0ec21e4c7cf90bb0c5e24747c984b5106d473e0fc8a6b223a472e8bc8feea38f20244935159a2b22efa8e2d01d0f3923063f588c0a34f0f4c870817f048e0e421e0d11d07823fba641c325156b1d3443443c1a23a3fcc64181f9156a469c1ce8325175e0fec53583c120022f6c426d1790b0e16bc2da8bd717aa1da43a285f10f1a21343ce515983f2456453551bf8842402c3cf51a799062ad41ce91a7237b07e48acd1790816161c2d785b517ae2f54309816f0ed2146c8ac51998bfe46628ddc1eb09dd469e64181f914d5469628680d30235320e88e8c83234e46947f751a787f60ffc64887471969469688e8abb223a320c8d390d716860eec18891a4a3531f1c3d75165a34e1d0c3a28caf029e151c2eb9164a34f17ec2ff8caf0e8a32d2641d11d21ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe0f082cd0d26014411e8839107620fc8218903224205d43788d1f01fa343427480b309be346c0ca8d1d0aa63442019c3cf07b60b042f081df07aa17540f089df0066084c10d89eb004e134421980bf13ce0a8c9038d251a36345490282e7059a348413686bb19d611944fc49e7886617542f084d107b60f546918e071ba6279c1738d9d059a27f4060899893cf1a4401a825304aa340c6fe8465138f014c4cad0f700f902fe1e783db058200cc0f081df0426009c325823507aa271c91089948067277c1e783db0582077c1ea81e113da48ac90089e900660b9c10a8027017e487c4ca89c7127a145c0fd89f2817f48044ca8d231b1202fc4f34033a402077c0f09203245248647038d89059a00cc6ce8215004e279e4f392111bf9486690181e101fa077c0f0920f042a48640135229a406078469282cf01fa3432900d2292402348a915c5e10baa1342914c29d05463622907d20f059e0b2c6cf520f8bc2176c2ea85df1a660b3483e50d183c203f24f6c3cf07b60b042f085d51b6227b468b49df879e0f6c16085e10baa277c6d88d1713d627b62688d79054a130c4f449eb9a2e36c42f081df0baa0784109802709a210cc261866d006a36a44aa89eb14621104050889319ee1fdc90749eb88c611946d7826d19ed277e4ef83cf07b60b0486885e103be17540f089eb053e0a8c6898213004e13442198d1b13da487c68e8a3709b6117c6868a312066489e05092258d7612724f6c2a30866346c2ea85e109a234541ed83d524460b9468689ed05961b2c4fe522380be1a649098ceb0062280e23283a493db34541ed83cf07aa17541728d0d05961c4c3d88a02874b078407e82c5074927ae1e783db058243444ef85d50bc213444f689e9243e077c1ea81e1243a27ac10980270c96271c4ca823524433ff40fc89e493d71c3c13d49e983be07844f489eb004d487e25e84c31a39487681981df03c2486e90d8027138e265404e81f712d5486e4e28993013a485e0fb896893db0f6c0ef83d503c20b949019219004e27b44e2921713d148664f789eb138e485e07384c31a19484e083903293bf0f3c1ed82c121a2077c0f089df004e0f3c1ed82c11b3a084c6c48d23053a19542f085d505a6134441689e901f612fc6f1893b2426374c8359071014209ea909c1e10d32017c90949df879e0f6c16090d11b3a348c37481e10866374c01a869900be277c6c4829d0cea42b490b882c93bf36742198dd300be1a6401a864b03c208d44ef8dfd04da340c232807d0fda485e07d9213a2be455611e91551a81277e6ce84331ba6017c34c803519ce0f6c0eb83d508c619a4909921720f6224422184411242112c22685ef0972146c30887f9115613bc07082cb05ca266406089dea42f017c34c81e1107e23cc5aa823d038e35041628de3242b041c07952138866374c23186af1b3a017c01a8d0304fa0d4c1aa807d1abe38243f790430ce143462f081df0baa078410a802709a2434469192131b12094412a8dc31bfa1df470887b51c19484e01a829d13d612fc6f189e70e1e37f2908c675006a10cc6e982611a064826232920893cf24f42198dd308c622fc4f3883301424484681920f80a601f2868c5d50bc213442199207053e19bc4f584c31a3600ec9078d210d16118c868520f8baa1784268829f13d6483626184bd24171c3c68e520980a60692903c433240e0a8c26189eaa40f077c68d8d130cda094412982551a3233ac690803108fa014c34586b111de23cc8219121088601fc2948191035a055468752059a4a348c33283cf07b60b0468b81df07aa078468a82e7059a480c14f8d130426009c2198d1b00be118c46c520383be07844ef89dd004d480614f8d12991b07840ef8687042a47fc01384331a36118c12986b119d623cc0188053191947fe020804719d6343c23e86b111e6448404081ad04a234628fec5152065428630183fd214147ee12083b504f947e636886d90cc147de33e85428d871b0c2f151f386ba31a28f5c28b05d547a621a84c8987b17a461e51938dae1b3c3304ff38ea21d5c33043c38ca219143b142af8946126c34f905485530abc1e182a89fdf29a40fd8a7e8fd739242328fa28f8f021c18381188b1b146c2c6853887831fac1e08ff28e7b17d439e919887831fac3e383c11fdd32be0788118995b0f8c17991e89957027418f811a9923143c2664c698d0208d245bc24304ed0bb61da824704ed0ba617683d305d10dd602e86ed006a02f41ba45638bd2442c45b43c18fd61f1c1e0856303f231a48c985e50bfa32ac2ff8cb50bf632bc3c980c107de324448e89270fd207a48cb8caca3d30a0c155519783b61854253852d106d464e65091e8a2cb1b742644c918bf20fbc8f481f90f3a464c44391651921464e0fc85b51d2632ba2b1d1970fd61f1c1e08562a2a7146c41b50d78f962f4e37f8808977f1f2c31a43958eea0e525d3c0e103e902b612080ad05cd2d660c081d28ac747ac8f88562909b0e9c8a9480988321f022b1d1eb109a2f0c5ed8b9307c6464c5ed87931786101c48e8923124e207c45688bd174e0e9c5d7809d16b22f542f887450ac607540e9812d030640545eb456383b6161c2d78bd70c26146c4048539025a07340af81f50ac6138c5e94ba79252221449187e50c322f0c5ed8b9307c645e421085b50b5e) (ReplayFast.packedGroup 6 0xb043fa89df098221dc67d8cff054627aa062c0a9018927ae2f085d508c2134463744c1806602fc00383cf07b60b043fa85e10baa130c2688033017e001c1e783db05821fd426082a313d6044454c49eb97fe2e540f080f50a2607ec63b44c185460f3c1ed82c10bc2175426049df879e0f6c1608033017e001c3fa82a30bc217544f58c6b0983133c67e84c113bd31ae00383cf07b60b0401980bf0fea0a8c2f085d5098613445ff8b95079e0f540fd81f918ee31ac7f6c62f0859280e3878d0093d71fd42ea85e113d51fd601485e1079e17541ec8ceb008200fc26892011a26343c3fa8d210e1e487c04b8275162a34641af83a918c91fd633688bf106641e483d88ef20c61fd468e8d1f092a21dc68d84631fd9001e05f80330052001c5018d1b0d4a46d46908665241248046899169209620cc835912108ba121c0408d1f0b3e44ea904c6a50052011c687920908fa1a9483584871a3e1fd40d7920d9126482e3fb8080a41311f43328d1d20c6224c82187f711de020435881af0d12415468f856f1a5146d605f80070e1a34aa8b4c00700ee00cc01483cf07b60b049008d130cde412c418883310ae448417d82f7058a434468681150166080c5304a03800e02fc0198029140634348888d2122d211ac905516980524444690805300fa1fbc3f6907901f645a412a8d150d32457a8b4cd130cde412a501c029140634742359040a09748048568d12a083014c0f080fd05c6345434c83a49407434417192231a29001e05f803300520f3c1ed82c1000e4104825805322d2444469f90d105c6366c34c8a02a223014c33284710d1644428b4c4650e6d44f689f8104a097412c1518dd10bc2175426884c308fa2a6428a8c6ea09717842ea86a520d6134415184c30a2a2a62820d21f0bc2175426782a300ee0f3c1ed82c113bd3236028868d0749277e08d8a98800f02fc019802913be19bc64692090bc2175426782a300ee00a41e783db0582001c22e9041022a05e43868ddaa083487c54c40078cde43a441887ff05460694003921f0189323638780be98f31d1463c49df817e0a8c01983cf07b60b042f085d513be08b413584d1241a32327fbcb950baa177c0a0813718ea2c542db8544991b31941e783d50e1a10a463583a71b8d319e29b8c7493bf1c346c8437783c20dda39bc4c3209502fe1ed80bf058a00cc1e782c113be00a4646873719d601049008c671a2535ee83c8854991b17842ea8d251a0a27ae15184d10986024c54c49df817e0b14019802913d648044ef8c678cde42b4630d13d106127ae1ed83d5017e0b9c1758033079e0b042f085d509a2011c162802913d6319c646873718c135961c2911698c311946304c8d80fa1fc442b82f7054619b464682551a41319e69282a3098608b4120825118ca319c1d08dc493d7001c4f58d6501021fbc3f890430ffa215c6bd91691a4935ee02780531af60bdc1518d0f1a3619b40ba86ad0882347c2a8921e9acb013c02981df032235946bd8187030a3fdc1c28d57035a36f27fbc04f1af609447fb8571035a06dc6ad4d7b8d7a35ec6884ff78d7a34646bdc2a3098641026b2cd61035a09446e249eb80a61174630873713d63752630c45d13d6346a39bc2a30e6d27ae356877893bf48046898d8b0e6f0bdc42a88f92369038e0ef8191035a06546bd8d65070a061205fc033079e0f6c16080bf2402038c4f58c6119e61cdc4ef8d768e6f02fc4f58c610e6e33cc1e783db058200cc071920100523fdc82f921104be35ec90a87f12227215c8895215805217842ed85d50bbe485403e808100a6013c0db8e9b1aca44646c25215a40200a42f085db0baa177c22e9215016601e46988053009e3a6c6b2811d08aa060c267800509822c5290ac1b7034236146b2911908ca35f2908c02919e63fdc13f8d87070a3594027921108fa01f2908c6870cca17842ed85d50bbe1fc4890885711e627b43588d3108ba11c43bc8e9a9fef1a1435686a11afa361c029866508e24442630c737079e0f6c1608033017e3184071473793d60f3c1ed82c1006602fc07192010baa176c2f085df1fee00a46898ceb0cde42b441680fb0e6e3454903c0510b051cde35e8d130cde00a4856883111f61b3483c88ef10664484416820f0022004c9038d210d42097c68c921f24221f6c39b86b90cc1484634786911a52346c16f811d1a3e34340db80b2a40f1a1c23e86b0a40b013c0ca917e93d70f3c1ed82c1006602fc071920113d6344c33786bd005242b441888fb10ae1b3490f91ff13da34328ffc1e1242927ae2ea85e1006613441e783db058202fc071920113d63186110883111f646d24f6c2cf05ed27ae0f084c318c20b3c04980f31a61038e9008d8b0cde3494110883110661ffc83d80e293cf03f483e40e39a4a00a42f085d509a2130c6308b9517fe110422280e31a0a00fc04b8d6102722c52071c5e10bb617542ef846508ee11f40628dd51bca37fc071811d20f902fe01983cf07b60b042f085d5008e134405f8d251ac2130c15188fd83c62e5205fc5d50bc2134401983cf07b60b040238041005208b447e80be93bf0b34349805112070bdc861823c91fb0a8c261866d236a31845ca8c6511fa0b3483d8441088a05046a88cef04aa11f46ae40bf8d7a011c020802919d6343c33680bf1a2a0954690868723fd)) (q (ReplayFast.packedGroup 6 0x14c60ef85d50bbe0554823815280bb35a402480331b5e001c02e8d93016711e434686690d6223bc4799043224202cc67b81a30101017612e805c86cf1dec6db405d80ba36a43568daf0cd200a46b485870bb6177c67b848503460d0c2bf9054868709440408d790fde410c83c85310886088c6da8529067219f4877405d805235a46d7868b08da426402e8897113e410c3fb80b319ee068c03d40b3807e0e646a94049806636bc0598dad1a2e01241a1847d19ed0d0e01f8d5308c611d46d481e3068634d404b81511ad2064c0f58ade8687484c6d5415183be15c40c34049806636bc0598669005236b468b85e10baa0124020803f117635e46a98dab0996248425f88930fc6088c8518da70396054409b809b17a1054604d8b50809300cc6d780b30cd205440148dad000e33dc1a1807d06ce369c3f79079208600a429b8db70b0201240238d530ce236d439d83550ec501260148d7900921c541114581a08600a48b64537a24223cc8a044d184620aea1b3c7ef208600a433484430a520d9c3be8db686cf1e0c6da86951b710d0e0ef805300a2013c6d48d931ad215c40c7838f070a36dc3be8da682a302cc0148011002636b40198daf1a2e001c0f086630c8a19fc33e8d791b6a0d9c67b804908fa1344294905b0886224c3fb87e30686369c03e8051009e0542268cdaf19ee11f46bc84d11066088c1a183390d7e369a268d12120f642746d5807d00a6013c6d485511ad10d9e6da8d79079e17541ec85df007e354c2a583670a6e0d1c0498ab0816736b40ef81e10166009c32581e103be36b40598027086636a426880331b5e118c45d8cf700a619a468b80350b0214a422188930fee01f22c0cdad09a200cc6d7800703c2077c05980270b02345c4008db5086636a46d68463117633dc029803503be01f43f790430ce21e0c6a990d51b4d02ce268846f006636bc68b82151b2623f422e84631b5215443fa87791ad236cc69a805b016523f6109821504f622ee24a83c090031d743fdc7a31b7116060ef81e10cba43f2268c0331b5e077c0f084d1004e08546c9868d1b56345c23a853c89a336ac0198daf1a2e17842ea84cb097e26bc4e98921111a21d425f847503f6140a260c5db07aa1c6438287c08923275c0fc8a2688df077c0f0917a82a335a445d8d92825f1c6c00340338066001a059c69301520b5411e883b100a03ac274906b1b5100ce38c8db8800f001c68b8db1006619b426180b3054a35e4020804719ee354c0978dad08f606bc9068174825f010467b8029025e1104444889301f61fdc0238d53008233dc0ef8081032206540d68d691b4e445c0c3825106d615c46c9919b1b5104be22e847d08ca11bc6d740b38baa178426880071a2e36c42618033079e0f6c16080b30082011c67b8d53025e369c0d68b1502a20d5e1168c6482a3354c5ca85d50bbe3fdc0a08c6f18ea11f423285450b5636bc4728da8825f04bc6a9835518ca09ac7fb8daf08fa31ba097cd530baa177c6da854b18cd02ce2ea85e109a2001c68b8db1098600cc01483cf07b60b046bc80b319ee0124248812f02a20d5c63a87b318f236d2248ccf71af2130c3368221106609fc83d844108ba1194237d06f1b5104be261866d025e06440e481bb1b5a35a423d804f22d61102097c4c30cda055c294844511261f8c11040b3972a00fc0f18d52800f00cc01483cf07b60b042f085d5000e348c26880b31a06010401f92011b12357c237812f012a08946f18497092a37f46f985330b01089625f8a98825f374c0978d412426378c25f845f18dd04be6e980411b1219d4107803f1abe00a4054805903c6298406180910ff620045708009106604bc112446f800e0f3c1ed82c1006602cc6818041240217542f084d11a4611bc43b809509162a6425f8de288df001c01980b31a0601046c492011a46381c169846f1062215c2488dfd08ea378c4f692131a81124600380330166340c0208d891a46381c8dc846f89c237f424883c08167001c1e783db058200cc691802908de36240238d5f016637f423e84c111fa374c5ea8e07238227ac47686ad01f6481c6ce4bd5a1a20b8c6468d9c93d71a1c29e8d7f1bc614cc3bc84871be523f623e81e100a61a2c03e912101fa0e944798d9d23820b8c70344c1800e0f3c1ed82c1006600a4691846f1b12011c0598dfd08fa19a46af8d41009a041409187ef0fda44846f9904301f623cc4908b551bc6367426086b08feb121c43b44c18d121a2c7068dd30ade121c22a40b381661174232906f1ba502ce2378d891abe02cc3f787ed208603ec3fa88fd1ba613044efc1e10d3223448aa48fd91fa0b7c269825504d636740418dc291fb357c2ea85df1be615148288533097e378c2448c7101822f523fac051098309546ce40b3816602fc03e8df31ae6014c88c8dd288df0b4c4199121098237f42378dd300a6119403e44c185a620cc890847d020a01f42708d4100a2381c86882e31b3911be169883320f644848dc8105213a350408e8de2817f013c0ca8078816706bc04080b308de12042428d411ba6378c08e8dfc800f00cc1e783db058217842ea80bf000e1fd44ef84c109a223f404a82a309862a6247ec5d5007e178426887f50546130c47e8d5b13d621dc6ab44c1879e0f6c1608033017e001c3fa84c3000e02fc01983cf07b6) (ReplayFast.packedGroup 6 0x1c140978cf500aa02cc01983db07aa0b9c68282cd19fa33ac2f085d5099612fc35d8c88825f00cc0598007025e345402887dd006201f43f680fb0b06318e3828d24944f01f456c85828fbb04bc02a84771a3904be05991b9025d15de02885770b0504be01980550166001c382802b0866077c0f0812f0426009c02387dd00a201f43f787ed208603ec2c18de51ac212fc828912f1be91f7609781e103be10cc1098027008e00ac34f8d971aa212fc51387ef208641443ee8d98944f020405f81af1ace44646cc412f805604bc6cb8d770aa70b4c81c909c825f00ac028807d0fde1fb483c80fb0b060b4c6c540b380aa01240198d211a0237846cd8051005612fc23b807d0fde1fb482180fb088218f4468823d016634fa02ac0490066289c0978d211bfe34040158c7500aa318c6cd80510b0620e441f9079224201f422e86851a7e154c237804705a6361a631c43303be078410a86ad004e011c6c382d3106644842a98d3f0d0a11742438081036637c22a9d1b7020901560198049025e340463a8a2700aa1a146908d3f1bfe35742a990611b35154e054804d0056084431f858308f620e46f887df0aa6047c6b840559aba17542ef84870a8a00cc690845d090e37c429980551b0e06bc04087ef0fe2410c42b905118c6030428a8a7098c707840ef84330426009c6ff803318ee434469f82cf0452318a63bd18300650156015805498eb01240978a2707b60f546e88c7505d63744680846523fa0f020e4c1df008e0d4c0e4815298eb01240978d01144e37fc690803308ca1afc8688d3e98e334546cf8d950d7e34ca635c2e721a1319e6368b9103f62fea632c41f1b8d2ffe34890be96a31fbc83c82d2953314248194a5191d208f2513c709000d27ae22e846510ee37424ebc04723e5271e07d88d11a7d261602990bd101523f63da8e0491d70664684489988c633ea024c0491132227e23e847519f92266024800708fa1e02342c3db07aa078407e90690ef105de6a18d611aea234c08f81951b3e05dc1b5905e8a6347046fa435d809a013c69e85511a5d083607d88d281670b148684049806614c4024800703c20d74059802b041a1a1444c868b00a6200485f800509b2136c6c58d31074a03f41718d7691331abc2f085db0baa177c74d837b09c20144026804f1baa365469c8d6b1b060e1413f46858d5e17842ea84cb093a00ac3428dcb0d16271a342c21303be078449084bf0a7a224c5188bd10d161fdc013822d0102011c64a81371aad08362988007006601241ae80b30d5e17840ef85d50bbe0784219820d1bbe1a146c28213004e132c2518047124212fc2a28d5b11262f44666813924151a161bd84e100a201346fa8d9906ee34f2106c00700660124298835d0166083444c86851b160014343853c8d0b0d7400380330a62012405988990d091a5632b86e68d0b10cc015868511de23cc8219121113e248404080bf032205446b64685a382474434286890d2a385244cc20d086600ac36087070d4a22643f79121208623cc6c882130cfe227c330892123a219c43448de70e7637a244fc1df03c2084c01380471242356244cc02b0102041403e819100a2013c0a88d6706ee34ba106c29d0f4a0dec4188833009a013c42b912105ee0204162819102a2434469740b39a3e2264219889f1a2619ac01788eb0fde4484821907911e6088c1068d15042a0ce4689802f0cd60f3c2ea844323824744294874b1a4a1a143448d270d821c1c05984310ec123ae040807d0322013c475489f913210cc0ef81e1042619fc0138029008e343c44f8081017e0644475c1511a21227e3f79121208623cc33891c123a2349c69286890d1a1b046948d150e76434a44ccd1b0feb1a2c029917286bb14c43fa80070e3a1c2401985e10bb617542ef835d1132227c74d84e11ba9227e4008d909133344c68d880180a644ca1aec0070e120d746928d1b00624704029917086bb20046ea868b06b92006343835d805619a48e888ef11e6410c8908443010201f4294819100a60d740d38d568feb001c38480330a6201240ef81e108661e0c68f8df50d0e13846c28213004e011c8e88d5b11e644840d380808f07121c1e04531800e14c43c0c71d1a1514c62988d0519d633f449084bf111a21d427f84df19da046c819471580be236235fc0a909d22262298c531000d1a562b790548cc715bc82945379a0a14c63838d0a816734a46c7837b09c201440268e151b460ddc6a340498b0e001c3c387810ef601242ea85df19f2341c6858d090cfa1a5439d87a314a21512024c00711d600c43bd87810cd21fbc890904311e6110c8e085290a6243dc345868d009210cc3838e1b01663862298ce151c2e1a5470944859a921ed46a3436780a611321aec1df008e05521a1c35d02b506663da8d0a816719f439d86951c2e369402ec6c121a501266ec8ddb0d2a375a019c0331b5e012402e87871b4d017602480331b5e017423c83c1014600cc6d78049016611e41e0858703be07841a18199004d0d0e219849e833300cc10a821304f502ce02e8049006636bc00380b31b260d9c33480290322097467b8485068502ce0598d69037e06ec67b8d53090a0144091405d809200cc6d781df00ba06141c4836680bb01246b4805d0b0e077c2ea85df03c214c46a985450a6606644c28983004d))) (q (q (ReplayFast.packedGroup 6 0x2ec12e825309c20f3c1ed82bb0bc2175426587d111660a8426e847502650a862f08033009201542ea8215099602ec1e783db04a60aec12e84e10fa2001c27f809305422a6a459cdd11b0e37fc26c829d097e31ca3e8c21503be078421986ad004e026c83544e19a3a37946f08dbf000a138423c84631bbe372c11f877d1bd10a8615084bf044a0254637845f08ea374227fc1df03c2009c4f4864b0cb21b9c4f7873309ee1f444f94133853a12fc6c38d8b20e604ca05dc05504c2012205ac1fb1451015602a86ef00aa40cc02a8033009213fc1e783db057602d405d84dd014205e226ec5e10bb617542ef8d1b053a3a6a05dc0932439015627f80550066001c26e80bb241e1c1417187fd0f4a20cc83d89208ffb34fc1658d9a85c735dc1658d30817713741ea83db05ca0f3c27f82bb017627744cb80c1215e27ea05dc05507aa0f6c17280b5009217840ef85d503c2132c05d82e3004d13761ea83db05ca02d402a80490066346c68a8d0d059610cc0ef81e105c611bc013906b014224fa171c5e10baa132c0498aa3154a13d404d8aa0816b0154024803307b6077c1ea81e105c6137417280b51a2a343426d82cb13fe2a940498026816b0f6c26e85e105c60f3c27f82bb00aa012401985d508be132c25f87fd016a0a746378095044902d66bb80b51a621a6426d80a9059646523fec1df03c2009c4f48a35053a136c69844dd80aa137402447a781360f02379cac714d6030454b46ef87b60f5463542e3879e13fc02a8033000e176c1ea85d505c63454689845f00be1a6401d90c51a4a1c143838d2123a223bc476904320f203ec85890a5117e08f437782f309ee10b431b8a2885c71bcc2f085d50996015402481e101ea12fc22f82e28de70f6c00385e10baa132c02a803307aa1bca27fc055009200cc00385e107b6077c1ea85d503c2084c02084cb004e02ec27f86f385ca1bcc3d3920f0e0a1ff46cd8d3308d2136c02c88b28ffb1a64165845f0a7a34fa3d3c4bf13f91bce68a8d0d0a6b136c1658a0089ff01540f081df0bc2175426582130092010401380bb09bb117c81984d781420f0221fc98b137e07dc4ec42e3935e274c518809f03ee25fa05dc43300920f3c1ea8d1b097e26bc4e981e303ee07e46ab897f1436071421340558092077c0f080bb1b9610cc02a81a5842601040134055834a015205dc055009202ec0d2cd1d009200cc1ed81df079e078415d8005053a0486049921a823f271490b8992818b1c1c6f640bb84da02846f080b388c60f0202ad0331b2e3474024803307b6077c1e783d503c20b9469d82cb128224fc01380410576001414e8a8e809300cc1ed83d503c2015405980c51b9604846f2804905ce365c07e82cd022a34ec2748aa4809301540628cfd0166372c029803100663474024800508ca19d40d240498066015402480b304aa02ea062c2e300620314059843f09ea12fc68d811f05430a8468d443f85c602cc21f8d1b08d600cc02a8007009202ec85f869118c510fe25f80c486df0a746c840c5818a0b8a1abc3bb04ed0b8e01980b30092015463a80ba824300cc003804900aa02cc38280ba818b11dc05980c50242346a150c4d91a490486029803100fa1fbc3f8904310ea1104099863d1a4a42fc08fc4db20823432062c0330056154c0198055009202cc05d80070bc2176c2ea85df018a3a6c82e811e818b0484015803300aa001c02480b301760b8c12a8d9500a201f43f787ed0ffa03ec062858305410b8e0298055024200ac0198049016602ec003807d20ba1fbc3fe80c50543095438282978bc20f6c2ed83d50baa177c0f082e713cd04ce26c84fe824304cc3f680fb0fde00cc14e8055000e012405980bb02420a5c82e811f20ba410c01585e10bb617542ef8705088218f485f84db20fa0e9412a8d9e852f0a746be87051baa160c12a8d94824300cc02a80490166048405d413380660a7402a8049016602ec89c812180a601446ca82551af9047e3828d8a817717840ef85d503c234846808de11ba200ac2358053097e047c14e8d870426132c24e8bd1145e28c405d8027008e357409087ef00f9048682187df026610fa08fcd211a0237846e884bf00a611ac01585e103be17540f0811f1b0e084c265849d17a231bc5188027008e08c46ae8c95026e050403d87a7087d047e25f805308d600ac0f0905d00fa06946ff87ef0c7a1ff40628d3f074a03f41718d9a816700cc024805516a2378463b8dff1a02339469081e103be10cc0598215004e00a435681d708ee12fc2a98d87008e35741ab82a1052e04846b8804f032a047c03d87ef0fe2410c43a8251087e13fc6e085350a5a137426b836f06da0e32090c1e103be10cc10a8027005234846f085531b0e011c6ae84bf08ee1ab41288dc1035a02043f7904320a204846f8411f809e047c0ca807b0fda461c3794357806601240598b511a42340402a8de108ee12fc0f081df0866085401380290aa6361c63c80471aba17842ea84cb18de3fdc1ab4c7983c2077c21982150452009a2a9c4770aa531de003804916a21c1c7024b518166097c8dc81e103be10cc0598215004e0154019800720de123463a87191a56371c6fc81b701021fbc5a890431bda364425f804720a2358a63ac12f000d1f766ad81b71aa904be38c8d0a816702cc8dc80b3000e) (ReplayFast.packedGroup 6 0x357a000c0e109e617842ea80b9099e0f6c1e78077000203ac01982c1022a01cc0cc8dd281d700040158477049e04146c487ef20864272000c477020a2b64054804d1b3a08e470380eb1ae600ac08287ed00120b2c6d88001223e1c446fe400186fa00043da8e1081d73674015804d01da04143f787ed2086044c07d917506d603aa089c63d1ce103b623584830902374c6fe91191be503ae3f888750fda42c407581df106a374c038818f0ae214046f940eb81d602a402682391c0e01dc07080b909e6176c2ea84db01ce374c03886a520aa15c46f981130c66188454540eb8152013411c8e0705c203ac26d8dd300e240a4352906b01da117434b834502090b860268807100a20fc3f8823d020a1a6434b845d1ba60b84706423985aa1a4c26f890c8013084440180fb047203a40b48008925716e42d784529207120c3469130916711bc835483b8fa230cc0fb8b468fa3080c0fc8b068333136c0cc47a780da434239bcf1b08811bce0fd8c308b2b07842abc06b01f914f644f89948a5f2a2c0fb8a7489ff17e41f9879e89c336ac26c8da888d3046c07c424780ce118c69c41bd92ee07dc4e5419994de2a6c0608ad0826716540b28d6e825f11a449540c59b3a35cc6e98dc31bc61a6423590ce80ab00cc0258cf719d60154676806b018a04bc68182a302661c34685413399ea33dc0998d04825f04bc06241978e0a3412099c2cd2366160a062c03300aa33b40368cfb00d633d40348cf119d633dc68080c5059a34140998cfd08d2233c475413380660154676806b19ea33dc67580c5059a34143898d0a818b33b40358cf519ee34040368cfb0d3201a4025823d01f623b413e80c501e204cc44c91c103323412099ccf119ea33ec2ed83d507b2177c684839b0b0a157c1be8c7e818b33b40358cf5009601b467d8699047a20ec42b80c51a0620e483c87a519e619fc0348cf1001604cc149823507760d4c67781e30326290a099cced00d633d4025806d19f61a6448140558066015467d807119e233dc0398cf505960f5407083db05ca04ca062c2a305ed0156070803300aa33fc062806f19e2091c0cb8cfd022a138426d8255150a2ae4680816f02c611a456b8a550b622b220cbccf7032e0b3c6828ceb088e06f2270cceb19ee33cc14e83cf07b60aec0708cfd022a136c54d4197806603141218196837b1c243878d031a02226439b4197806603140378cf10267038408881eb14f5031602a8cff088e038467b803307b60f5467a82e500ea0b2c675811114c629ec0f181f719de06f4524405581c200cc08880c500de015467a40c58b0e111c2ed85df19e215f40f58557151101560198cf70d3233ac054804b22be3cc441f84db09d2224467e8d0500aa4524475405588da280a024c1a30aae14ba019c0490066028c050809b03be078402a8027126e24cc0fb892c80ab012401980a3014224bc49a81f7127100ce00380c50dc20314003804900aa077c0f08033042619fc0208235004e0f547fe850f024324d449c81f9129500ce003804900aa00cc1e783d502660f04090829d032e138401f80971a9e078c52f8a4303fe07f40d58a7514d23fb46c244e1878200cc14e800700aa11bc83584dd08c61c6c6c34197853a041c0498d3108de41ac05484dd08c601646c382610e0a35dc6c58699032d04860ef81e10242077c0f0893b14f2298449e802703ee025c5234133878204cc27080550a1e0312099c04907b60f5427f82eb05ce1a1409944ff809201541ed83d5242621dc172813384c204ca270c0070092015401991ff1a1a138416787091a4913860ef81e11282298c53d893f03ee009c04b8a48818b001c024805500660f6c1e780c5008200fc049809705761c2427091ff09fe349468682cf1492298c0fb8a7a89ff13fc14e822594f2089452344ff9b1634c46a782cf03c6298a270c3c100aa001c1e783db0092031402082bb0e12024c01983d505d60b9c342826104ba04cc213836f053a13742318d8686df2a54150ca7903f22982112c1f714c104ce69084631a3502ee05d846308f2373a05dc0bb1ba1031600380550e3604cc0f081df018a009c003804900aa00cc1e783d5044a1c2438e82a104ba094c214836f18ca2792150c3db07aa0b9c8ff920f1332480c06089fc844b07840ef80c5004e001c024805500660f6c1e782930576094c1128709086637446cd83db07aa0b9c6ff91ff059a34fc2748a00844b10cc1ed83d50e120b9c8ff920f13f2118c6ca8d391baa2d5486189ec826707840ef80c5004e10cc00380551a361c6c0598d20818b001c024805500660f6c1e783d50426085415d87090e3a0b9c8ff920f2406265c4fd80c11a5502ee2308df080ab015405d80c5000d01562f085d50092015410a84cb00660f6c0ef83cf03c204cc130825305760a8421980270126026c37984751b0e0a7411242a18542361c6e884bf006a0a7433a90ad08be40e422042a18bc2176c2ea85df08ea248429e88930d161f8c3d28e9a8267012402a821504c209741298d211a32344c23a87a7007619a423a81df03c2009c2198d1b0d16071c477904320f2110c11190a30a520ce40ad8d0e8177012402a803303be02ec12e825309c204cc6898d211a4a346401d866b08ea4704477904320f2110c11190a30a520ce4687803f02b504ce019804900aa)) (q (ReplayFast.packedGroup 6 0x46f181231be6124c6fe868b009201046818053008e357c014800b08ba077c444889321621fdc1b3854f00f606440ca81871ae5048e0008de30092002c02280070156010422385870e4e127a024c0ab08ba00046f181231bfa125c24984891a0637cc6e9803100a609ac6e1826704aa06dc03f8db11b3a1fb402480fb13bd048e05580011bc6048c68184951be609a410541238cd2084c055845d0002378c0ef81e1006204a46e98433090e009c6f9804b00e2048c6b98d5f034601fc3f7904308861e1429483431c1104a63458669015611740f6913d017202ac029868b006211740008de319ce075c6a08239021201f485f80330fde1fb4890806900d603ec85888f31ae636741b391c10252447a11cc053006202ac22e82390fda01f211cc05301f640cc07c806b058a08f46ce41ed80a600c4055845d0002378c0f08d230472350408180d7153212cc035844101f2367444482c503d908e6055845d0002339c0eb8053006201f485f87ef0fda139c2719043216200e41b3420b8f0e370a0f6c0fb047906960158105015204d600487ec8093012c34c80491ae601a46a0835b11a102ae1e081351a061194018847b1ba637cc05580711ae6006c005809b1b3a1c7c269869711c504d6055800b00c2019403380631a8236746e9869908c637f41368d730002378c6ce83db079e078409a8d23021a035413982bc826b00046f181eb01521c9c46d8db081570f3c1ec80ab1bfa04d46918007034a07b41e0847d1a0600fc020826f1abe36246e1835f03c60d0453241ed834a40cc0d280ab1bfa077c0f083c108c6374c2198877004e350410a8d9d07b60f5470382ef05aa24fa0d2c135000e02ac6fe80011bc6043c0d24135815637f40008de3026a04340d24135815637f409a803d034b340c0ccc47d078104d60558dfd026a374c43b8e070d0e10cc33481df03c211bc06a809b004e1de41498d9d042635046c4805705aa00ec0cc4135815602cc6fe410b88ca112a075c6750062078406a80db008612cc6af90b502ea11946f982df1ba502ae0008de30156340c8388dd3018b11941e040ab87b60f3c0f0826d04e600cc15e810d007a035204dc1df03c2085403980268003026c6c48675007613cc2ea85e1099203146a0820f0002348c67381d703c203ac0858d0308ee013403e81130fde1fc4149904320f220ac06e90b50886088c02184bb096a0fa46af852d067e04ec0a081350fbe02ac08c82f10e720aac0f688430416187c41b410b87b60f3c0f0803d02160af406e40eb89e617542f084c9018a350404d8d890002348c07590e7052600f46818477009a044e33a803b219a42b2062c1130189066652890ac818b000469180c51b620404819806b1b3a03146d880011a4604040cc82dd01f106666e9869900be03146d880011a46040481980611a0611ac70384d911e203e2089c0011a4613cc0628db1020203ac0f0806d060603ca062c09b0002348c27985e107b60f3c2ea81e105e20af408980c500da026c6c480011a4613cc1ed83cf05e20af407580ff1a0600bc0218d5f08ee19d40d383c101021fbc890904311e605d46f9848d1bfa2f548e08e06818b026c6c480011a4613cc1ed83cf05e20af407580ff1a0603140ef81e11ba611ac1e081991b3a08540358027008612746af8675006e097c6e141998002348c27983db01360f3c17882bd01d603fc681846b1b1200bc2f085d503c2017c34c83a50016044e26480dc81d717842ea84c901b503162ea81e1002647a406e409b8002348c27985e103be17540f08213008a026c6ce80eb018a009c264843321ce374c02f8699022603fc68180310749044e0008d2303c2011427985d50bc2077c06284c901ba0acc6d88213004e10cc6e9809b1b3a0f6c1ea8d4105ca14d2062c113009603ac04d80011a46011427985e10baa078426490e701ba0acc6d88199010e340c06283c104d612720ccc1131ba603ac04d8d9d00d2246c6a04113809603ac04d8d9d0002348c02284f30bc217540f0806700da340c6a084c90062037414982b31b620b2c42c807c81d706940758067033103ae0008d23008a084c0ef81e10472009a04dc0eb0226340c032809b047310cc0ccc45f1ba5044e23b80eb81d6012c035806500e601bc6a08d031ba635cc26d825104aa370c6fe81a10d16437a075c0011a46011410984f303be078401384331ba6044c6a084db1466094c07541138002348c0f0804509e617542f081df0992084c013843321ce03fc1e080eb84aa1272000c0b900023504075811303323672075c0eb034b11dc6814113822603ac68180011a8213cc05c81a51bfa08e413380068473014411b806d00d209ac06241a581d6340c015805100fa1fbc8218920822703ac681802b0002339c0eb8d89022637f4241866b034a3674028911b00fa0dec13141a58002350405c819980d6001c16d8594822736240758d03005611dc2a9909d1b62224c12d87f71b3a03b6028807c81d700046a080b903c2018486d80068137077c0f081a4800313cc2f085d50172133c0ef81e10002340c07584df09b6381c6e984330d4a019c83584bf0136009c050895281d7000468184f30bc2175405c84cf01d6019c6e984bf08be2b440448cca81d7000468184f30bc2175405c84cf03be078425f8a35146e2f74013803f03c6) (q (ReplayFast.packedGroup 6 0x14c345807d217e1fb489090b111e6113401c87950f2e338c10787da8083078402080d6805700240ef802b006203e46ea91c10cd223bc47990432242110c03e80810a52012c02781911ad606141c28dbd035a452c6ab40f98172075c029868b217e01f43f787ed2242410c85888f3089a470467480398c221a2c33481c70882129c01c4075820640ca015c00907b60f54173802b00a21a3403a8da91b66235c69a80f9006242fa07cc4e1020603e2082c051001600a41d240758056014400480b903ae01d46748105001600a4022807d1b160b4414b410580ea33a402880b90002075c0f080a7098e01fc06e8103056e350c6c5802f05a201f2053c077010712741e0407580a23cd2015c00900ee00040f08d951b3e014c4008d770cfe0adc022827d046a03741aa84c71b42365c33380a6801300cc025800900ea01ac04181b7020a3454015807d224223cc09a4105806601d40358083001206dc08280310d1a00cc0258994820b00cc0258daf1a42366c6ff802b144d020e37f807500021c2403b846880eb002403a8dd1010600043838dda8107346c69c8dd508fa13940824075801200cc02581c108e201d40378083005601f489088f30d164742041c68b08e2075c6708d0d02161fbc3f690432162112c22684e309ce136c018911480eb11c4019804b000201d40158d171a1a345446b891b1a4a1c2468e407580ee00cc03a868b08e2012c2f085db0baa177c03e87ed01f642c4226854f025234d46998583233641f41b58189090a01f43f680fb130a020c69e81c31a6d04a6238868b0066012c03e87ed216203ec85f8001101e136c094868b08e242fc26d800116aa31c43848d96839319a422041c18066012c6d78d211a7e00ac232807d0fda03ec0e08d7100de366c34c88d0838336bc69f8d210066119435f8dff009600ac03e87ed2162448c47e8e02836f119423e8dd0834b1c240004009806601dc039800904f5068e23e8dae822b1a4c2c1823d05aa34d2004c03300da01cc038804b00ee000413e81150e1200246d98d931a6a36bc68b847d0c7d002600481a31a8634fc79a8d328347042c3f6912101f623cc09a88d30ce637fa09acd9b2382367a004c47d026a00c46908d711b361ff4054847b001104d623e8d3e822b01dc019807304fa0f5403683db05ca01c40258115034604d40d28d3f090634ea0d2c077113e34846b88d9b0ffa378401580a9090200260048df10fda072405f8d5c826b01b40388073009604d46908d711a7e366c3fe81a4826b012c039807100da04d40db920f14f62a845528451155207046998d2f1a8634340b2802b0aed070608584df0fda08346cf41359a7635b468e8d97021600ac05482cb026906de00c80010d8219fc00d86a50cc201b40388073009606dc6998d2f1a1a1a34015807d0fda448407d88f3224a1ac46a386670e7635120dbc07100e6042c3f787ed208603ec5aa89211a29042e04081050215068e019806d00e601c46c98d351b5e345c6b48dab0056120c44d81051b661fb407d91251b6e1ed46dc41299b66049e3848daa8247137c81a410b83363442084d06119e901ee03d8de081d7060c0e840ab816a02aa05ec9d503f226ca05ac0b503f208044df40b5816a269a055c9cd1322081c4ec407f898e439a023c1e1008e00ca03dc45f1ba101268538a42808f439c020c6e101a9001e23083c0800302ac0008de3000e340c2458dd3092e37f434584951be611740ef8041111242c484c877b1ae638343c380631b860e240df8184808302ac0008de3000e340c24b8dfd092a37cc0208d890cea00ec22e81df0886449c2948d5f007e05540e2820a800f02ac0008de30a2a001c6e980530082362401d80ab08ba01f40208d89015600046f180471be6124c6fe80071ba61a2c33a845d227d011e0038dd300a601046c4803b015611740238d73034601fc0558077000e161c24f8dd30082362433a803b08ba0f3c2ea87ef0fda410c85887850886202c84c8e090a52383434886790e76381c3ae87b50f61011e0558077000e161c24f8dd300a601046c486750076117467381d70382261403e81131b3a38343f7829300de410c12d80eb0065001e0208d89007602ac22e80011bc6121c6f98049215201240238d5f008236240008de3015612246fe84871be619d401d820f08ba339c0ef81d70fde410c83c84430882088c45f877b0a5217bc295833907d238340ad91470016348c00382990972030405e87df064e01ec6a0810914be042c09381ef0b99042e0f881f30719042605580011bc6121c6f98513205235cc0f5859b171101ee08490328093011c6af84330002378c0258051009a36746a0809b2066010c0848006808f01046c480011bc602ac2438df30cea00ec22e81af241a449a020c0ab08ba00046f180490082011c6818d5f00f6374c24384891be637f40d7920d073101ee02480471abe01046818029015611740008de300a6048c6f984931bfa19a403d867108863824294868102521fb4858810b2246383439d822d0ec5042e67381d70092011c6af80ab0002378c0918df3092637f4334802908ba01ec221852d088217bc0228d2309720104681868b02521fb4858836700a6042c30887f9118a153c00581df1ae615940c381c30efa370a094c0ab0092010468180530052117403e407b8156) (ReplayFast.packedGroup 6 0x137c167906f0e3e01cc684839b00a233d203dc00900020f043c0889e80eb0024071807500f622641e0407b80ea038c03d83c108ea118c6e5407b820a01d40718001010200cc03d810b1b52118c45d410b80c601940598d951a3635ac346810a80f7018412383c080eb01d400480011b5e34046e8810500f602040198d2100ca01840318d9b1a7e35c434c810b815207ac46d407b80ea038c03d83c0820b002c01e803281f319c41a3876481c7117403a80090002038c07c8cf719f6340467a805f020a1c2479a8d04820b038c00480f919ea33ec67b845d000233f4862853681f303e4047803281f303e400040e38002038c032803301f300f4050804081c7117403a80090002015467d8d010d16127428a84c70082036c02291d1052633cc477907900f9029e1ed83cf151e09b415d4081821a01fa03ec03b0cea42b203ccda900be36cc03080631a6a04546b484e905aa20fc60688910116113c0b28b2480eb1304000405186fa31f2027c6910d32367a004c00109820022026c4d917fd012e103820115bd00e60fd8ae8806f19d4864402b8056292c09c8a648057050409d8a42801300ac23e802b001200040d1807703c2119423b8dd11bc210cc2638037013600e201bc47b1be211dc6f084651ba200c422e83db07aa002c02189eb1aba37fc3428d3f05d6013401b80790aee1fb46cd91870d5a115412685510a9e0dac8bf8d70806f06440ca81511ae100ae0158daf006200dc6cd804f1ba2012c34c805100fa04144e387ec809700ac01b8d9b00a2002401880770002012c03e8d870fde19fc15b8235208609f41a983551aba19c4700404f805600dc6cd8051001236bc018800103c2013c005806d009634fc03e8d870fde1fb415b904301f603748af84b31e39013e219802b0012077c0f0804f1b0e084c0228026809f042c01bc02b001201d4219809b008601146ae8d870cea00dc0538dc1009e35c46b28191038602046f887ef208605d2053c02b001201d4219809b008a361c33a80431aba00c4000807d02261fbc149904320f211042218671224e088c25985291c0237c419c80db0ec21e8c3c1807300ee1ccc041c377023101d603b800103c2374403a8d87056e011406e84c7010501d6029804b0086357433a80530062000403e80370fde1fb46e0904320f242c42218671224e088c2948e011be20ce433e87630e76380c8918d7103863592025c6750062078403e81130fde0a4c82190f101b900ae01880a70056002400081e101c601d4005804b00da03e4263870901ba0a4c15b807d022635e4171812881f336ac0938d9680eb038c053800100ea1c246cb805101f21a340d283a5024f34ec1ad88d281f3049c000407581c619a4053802b0866002403b80751b2636ac02880f9008a09ea07cc001098e077c0f0802701ba084c14981131af101d607c920f00ea013403e81298fda448407d88f3169a04d203acd3300ea014446c40f980ee0384819807502061a1c6cb80510a79038e004802b0866026c02280430cd2029c00081b701c635648e087091ac1038e01584330136002402180450cd206dc03980a700ee06b43f787ed208641e407d91870252110c1cc80e306ee069400288bf052614fa071c0730866026c022866901c6010c03b83db07aa050c175824d04fe0ed41c280f91af236ac6d68223090e050457540f98d5a03e403991c10a6237940bb84870a9e11520a1c0e1028506b6219809b0086011433481b70d5a01cc03e8081009a06bc07c83770287470403a40f9809a0d7469d40758bc2176c2ea85df20fa01d46f240a78056002401880a70016010c02280f9028606b41bb8669036e47048e88d8b1ac21a2401b8e151b8a0e1c87582c50382223444988570fee1f8c17c80810446106c0c890748383470433883991c26198c29841b7801623bc479904320f24484221807d0102013c0c880e31a9a35940a887dc81c706dc07141ad808a010c279843300ee00040e090a50966046406d8293038e1fbc890907911e622fc8e091d11a9e1a2433881ac838f01f4040804d034e34b20e0c89320861fdc477807d01024744026804f03221a246978d47071e445a0dbc13b044506b66c58d8f1b1a1b0439d867d21a5050e0538669001201146bc80310086354c00081a701021fbc82190790b0219c41118db506721fec3b040f98012029c021800b006200ac07c807d0102014402781911aa2359c0a881af1b3103e600480a7008a010c00880310056448447980f9028601444814143a24223cc3f790430866000409a8d510d821a9433891d11b421a2433e8da30e76198207cc1431aed029e018802b0866026c05384b3035a06dc07c807c836f077c0f0804b00a2009c1098d76835b00ac219809b021701dc10d827a81f31fbc82190a4814f00ac219809b001201dc00081e10073037415b827a805700240158031014e00e407c805300fa1fbc821810b025312cc0e4410b80a601f43f790790002078406e8293056e22fc384800481f300040f08dcb098e01fc08180dd1a720a4c15b804d1afa01f486588be814f13cc0534039808a010c05c80390fde01f4040805300a2013c0c88d571afa36546b58669006e35946de4039a0f2410c0008669088614a401c8d571afa19c41118dd7067204ec33e80810ec6448439d88f3230a376201cc66903ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x324a296c3a70742328a1c9c333072514ae1928348866b0cd41ee452982762fc2280c229012e09fa244c1410911139e35d87348607105c18144e582821d2c1a544e38d7616dc25144e18b16213219ec3a3191d0a9e1a0833d1c660a9a19dc3e90675020618e808089bb0cfc153412980be1f8409440f9866203e226bc3b1085d0cee409881910e2211c19d44cf85ce0f34213433b878a0cec15344c186620f7225dc67b03c912e628384cc895705048f144978bf2050455a44938c8a1d7a245c6790ebd122681b834a890f0ff4242c7c5211d1206871806d00c2127223fc00b02a90b7611682dc88df0ff43ac86030f6511b61fa845488d311a42d2859f199d11a65b5859d16ad115618591a085370a6c3cd444382ce058c62d44418cae193c3bb43e58b520f6628f905687ab21b448b43cb90121ef430d86ab0eed0e96355827c8737186c3e142ada20a0ab21ccc24505d10e561fa91a0871f167c66c437986f21e321c6c23707210e1648e8e9c85570fc415591050f41083610683dc86f7104c3e68c9686ef180426443718ed2146c2c5816f0ac90d9e18e841c86c319f433c872a85df1bdc177435d82fe273a1a8c3d706a20af21adc4631c790d561958390868f24a43d043458d6a19821a1c03d01490c9e1f3879c86071dd43e142f987ca0f8c5ce42ef8da23ffa176c14f06c903ae1d780ea85c71c0c84542e18dc2079216fc15f03990b760a5835e85b7077c196900e85a308c40a58364856721b4494429987462f020d2c6bb03490a5e01080f4852310142038c1284cf010c0aa4263874630aa12dc3d7079a0f6c105424f96de05bc5864247968232a40b28c2a847b0cbc3a042398bea17e45f1420f865a009a0d7c601035e150a0ebc77303ad083625584ad0521082e812907707b907ce2038403185507be20281ee83e3089c13d41ef880632020f6c41920b107ae32486450eed07761fd82bd069a0f720ebc76d0cc1072637f86bb06121cba0e3c7011ffd07064238cac836f0c4c113807906bd06be2ee84c8834b0c4c0d241ad843609fa0d2c0a30347089c13f41978df21bf4330418d88163eea0bbc3e9187d05d620b839482a3022c176414381e21f1a05fc4f7187900b601680be826b0fec8b0413380ae457a057c1dd015d026e17e809a8253017c1b8412787e2466208ac4330e3d044e1f3900c821713a434882cf22b9015633f805482130fe4589409b8832026a082c3fd029e1d641b140f9848243fa071c6190319029e2fe850b0c61026e12286fd2059023e3e69092810f0f4c1e483110579020e18a842c81031f4c824407f882a1bd203dc4a70bde173203cc3d70796089c15e407587f63cac1b0407387ce3a72032c4190dfe1ef202ac045056e08d2028c5a50b46165c668404f83ee07fc53a40419e5e08f2014c06901f900260fc8cb8800300041ed83d5001200a40208cf719fe013c676805119fa0194239805519ea0b94165807500e6322a03ac4df032d01ce35d806480ab00a4004804119fe014467e806500aa01cc67d84730866026c12a804319e633bc802825f19f101ce020800900a200a467f8cfd08ce111c24d83c080cb0104004805119fa013c676802919fe340423f806519f6136c02c868b202e112a032c0290012010467f805119fa340423f8cf7009e33b421980650136360467a406599fe33f4680847f19ee002c2518d8102110146027800107b60f54028870905d50146000871b00a20024020804f19da00a467f8cf700aa34040d28d05059e1a1c0328cfb0866026c0218f2319dd0196223846d09d2127c6454051801201040278ced005233fc0008cf500ae33d467b87091a0a014438d8d0080a319a423c88d8809f002402080550002013c0058051020601fa028c0090082013c0368cfb005233fc0348cf100d633d467b8cfd08ce431446788eb1a09013e004804100aa438c0148009008233fc02a810319fa11cc1e084a319fe11cc35d83c0808f0ef413b4041808200a40008047010e1174082803308de0204835804f1b9e11cc6e5404f88c2117c6ef404789ae01060008105008e023c01485db0bbe0104019806700c615f402780511b5235a46d680bb15990146014804100660f5403283db00c20b94028804f00ce176c2ef80630afa02ec039808b1e6d01ce6b382cb1a5d014603385db0bbe018c2be8aa1155229ec04581331491013e020803300ce176c2ef802900c615f40008705009e09b4028404f87aa01941ed806105ca019c6d48d93009e01e2028c03300ce01841ea806507b60b9490780a715422aa4552844909b901060008105008100a6014807500ce123c08288b2805301d4219800900020154028845d090e123467e8d010cd201ec04d8029008601146778cf301f2341c33e8073010623bc8e086b11a0a1a2436090d30e763422041d04320f2429403e84b30526036a039c0010012014422e8075091a3404334843300f6026c0148055008633bc0228cf301f2341c24380731a0a1a1c8e08d7f11de14a483c822306721d843d1873280e7002403a805100f601cc243808280f712346808cf708ba33d43468d8123a233b4476806d01f601ec35287a720aa0b142b8823d00b633c203dc06d0ddd014603a800900f634047778009000201d403d8d010e3633f488c8cf119ee10cc1ed83d507b233b43828d0505d6) (ReplayFast.packedGroup 6 0x252a46cc4331f0e3d947d6841f0cd2373c1498fb30e261c743138fb11f5e0b3417a885511f2235e8c084b30a31234e08381611d59234622f8f6a919f10cc483489b9e720a7c7ed485988be118c7e24579853e15e42c1479588661e5444d87970e4621623cbc47b0f2d1e5644d88cf0e461e5421988bb88c2234220ec3f50839226e44d88ba8f2b10cc3ca48d188f23902467c43310b122ee21988bb1c7e117c72348bb88ee10cc2328fa08cf70c8433d462d8bfa47a2313c435086e189c31685e29167017c16691b10b05227e21984791f46161c3868466913711ec219889a86b711f41ad489b88e6118471e4899813e126a44ac433244d10b61fa842c912725fc27b89808d9b186480c464182661904366423b86e60b3411d48058eb22012448c4c71f691ac627d82088b1b17ec31944718bfe11c2076c68d01d914be28d89190b190846237852f14b504a6108812880ab015408d40ed8d6243e4076480b8dde2a2c56281f914e91cde01c89050e131c240fe81f717991c2661c820317111be62b886068ccb12f433687370a0515e6474807c88e30fe440540778a16145c389870f01b63a3c03b85170a16036c3898e1f0a2e142c06d87090e26144444a86f908e23a5406d85790cca3a2473d805f228a0102444cd7b05e91fd614f90ac88e31be428888950a2e142c06d84710e121c4c3fa88950af11fd628b850b01b61fd473c8d811ccd1fd633288891cee399402b87f4911339a433280591cf61fd616580408df3144444a85170a16036c23887090e26094c2bc8e891cea1a2c06d866b0d6223bc83c807d053e3a522bcc4631d110bee6bd82fa88e31c5c3898e7e80ef145c28580db0e2e1c4c73f85170a16036c387871300ee11c43fa850b0a2e1c4c38780db1d1d11c62388e8e80ef145c28580db0e1e1c4c28880771d121a9443b8453002a15e423e8d210df211ec74646f98c5243ca03bc88900ee145c28580db0e1e1c2438b87130a2225344a78a97158e29ac74a86cb159e17fc3d881090f560f241e683fd15762ab41798aa104f61be437e82e513ae426c0bc8e6b02822b2a444c5170a16036c3898511225a3a2428585170e261c2438780db1d1e3a54018911080831a34020477d813a1df242cc85911123912233c4671f5611cc7d9488d9eea11847b4488988f63eca42cc46108ca394a233c46708be3f22233c44708ce216243ac4611f1d21b62308f8490b311847d5484d88c23ef2421c449197d20fe2308f4c906b17742e9854288ff005c23f482b88c23ca2407c3170095202e3ea87ae900f17e4311903f0715201619583af22851e064898326861f0c3c1fb8a1686a31bbc3c0835110030fe43e9908e8ffb10643de47fb8d3e114a3fbc6dd0f8a1eaa3a6d0bb0e9a2cf21b8c61306e104be02c812e8d0b102c34240f9876a03e20e3c28d038d08e62f582388fe30f6c00086c9079e0b023f7c3f1237917be2f79196866b077c19a47ed8fda264410289668fdb07ec0ff89628fc711d472746bf95fe08145bd42d585aa3a7c75d82cd1d490b5635f82d51e811f861f8879c8fb318743ec47df93a22e423b1c73d0ec51f7600a800b01b91f6e2cd8b8482e705140b947d9816a273410389908f8f26dc3a289c28f4f005400580d4851f0a3c36347a38f2e1e563ca8e4e857b084c15e479b87ea43623c0c5eb0bda29da237c61d0f010526291814886a317b42f48a6c85a31b7c237423187f608c4168835106bd1e5e23e84651f590af610b82bc8f2b118c71f45278bd2179c65b41738a4e05ca3c3c29f00091e1635a905e8f0717b42f485e717bd1e063c08a45040a297a3c0c04f03f6290a1a8c3fb06a11a5630284c88c93192434a477d863e04622a8c3bb029e154238fc2130e3d0cb6068802682930cb40a4465b8c9a196c3734173865a05ca34bc69703f608042c78bca8d2f1a5c103858f170d1dee2f585ed0bd22f923b2c3d121c91d8e4e581fb13491cf61008207131d1ce62f585ed0bce2fca38fc21504ed1bce06e811a841308243798bc4841308041038b8080970fec79e4039809600e40258b01040a2df2025c209009500e60ff80388727105c3b683928e0f168c2c7859b16d11c0654180c114bd1bd6195904e86ab01a403583548ddf3fbc103820114bd1b962f585e91975083e812820f07b91b0603381188d7f0b3c1658f5485ab0b547b94357844e0d5a356c40307011a5e2c78c368d27182c2b046898d960fc439e46878cba194c3bb415b802e002c0ad46858c2605bc0fa408388260fdc041406f80de15f216bc1f502be0b5a33dc3b3085d19ce60181f71639177e301909b0f5d093e3b0853d1f01091e12782468677104c19d453d8bbe14f464f45df8e8e177a221c2350cfe1322127c443049d19c6006800b01e9199e87787be8cc70eec116809704ed195e1f585f3149918fe0ec81db171103e60bd80f88c7b402c85946218a36471a154d10505510cee1db897a854f076419d82a703d1187e3a187aa8a5304dc29445df8e8a32722edc2d51e890d2e1f0834a8b4b21740bb87d88b3f3df42a94595877a475a2c0c28307d21f622a9c3ed0f4115462db8ff88a7f0ffc1ee43c5845607921a2c6b906890e363b4858b0f190b5e1e28323071a0b5a29ec74b19b914de36481e48a6b1024707453184561b940f2452d8eea44aa19ec52d067a)) (q (ReplayFast.packedGroup 6 0x2ae0ee861d01561f34190867b121225cc102899c83bb043c4a5894508261f341fa8947075a10aa087c1dd087e043a0eec10b09e6192c01284350cba1b8434a84cd06ee132436285d51296104c3e683f7062e10a43ae89450772099c18b81dd0562203a087c9a708261f3408791a9126910fe1b5810b09e6004c21a8021040a0884209843701aa132c26685cf011e1c2c4978ffb128910de20984f3064210dc27c8a091ff6260221bc7cd08261fb407b8c97140d03de19087cd0036008407b809f023216c4343806501f9088650f84f9143209944a5410b89e6187408584130f9a10fc51b84f91462255421b8220887f13cc08587cd082613ec27b8957146626cc21b8205112510de19080130042027c8b186f28217042c50d4133886e04cc514443b8c02053c2a54437883602aa213c5f3061f1d2c80a42ff87fe443217dc6af0f2103a6287860501d104ce80183bd02650bd637f82ea85a703f43be429787720fd42098321084d09e63e990a084e70fd46234269875a4232132c515112909763a2825987ce4712129c3ed203a42ea09ac09f03a901e603c8134846b13dc2b14221947626bc102897e836b030c4e6820312cd05861ff86df0f5904864b189bb02ca2642087c3f51339042e27b8a1e81ef10cc079c515113103a621a916481b3144487d40c3818625e40fb89a6818707f40fc896281531f2c054863881771f3c59640a98a2200ea03ec325092d015e30b857c80770f0401ac0f708c21e5401d826104da015c387871b0e461c9c01a80f7086620ac446884d1f7e20fc14f8161059a222201dc057006a03dc3ca845d0c9610cc00d801308f200ec052810f020e04347b38eaf1d0e01f47a582cb01523c9c1348f89036a25e44b782ff0f3608d2054c29d11120b4a03ec4331d0e3d9c12e82531f123c9c0da829d12f225ac1fb842707a60aea01dc43301ee11e43ca803b1e4e027407b8479006a1e54325801304a6099403e8235129610cc7b38f4b07ea0c14219801b004203cc75782cb128101f621980f708f23d9c7a5807d01523abc1658941082242e2054c01b052d01f601a894a807700d43ca809d129610cc07b84790f2a030c7c480a91e96004c02b809d04b23d9c33a80bb004203a401d8293053e224406c403b8026096401d8675004201f4419907b085e189c08589f301b2166425984448217194c00d82ff061e417a074c4330f2a09647b380351d0e0a7417d90e8818703dc23c87950866071476c85330f2a071401a80f7077a288c08585a1145102a611b803b0cea086c07b839d015220cc83d859d088a09e4259843301ee11e402b87950026008408780c31f6a130c743831301b1030e390805681530e7411b843301ee11e402b879500fa0a4c0548f67021e030c74382210e423ed2061c01300420352054c21b05e209e202bc0f70866015c230847908e63e8a02bc03501ee1e54219801300421184239826d04e6233c7b18057015201f4169829301aa3a0a054c79501ee00d4230847304da233c21982731ec609847a3883110ae119c44f87191f4e3e94166829f05e9015e1398275013a10cc43681b512f210bc3eb85a1131500d601a80f708e611e4230843708661c943948fa2806b106c090843701ee118423c8473086600d402b841f0e463d9a02bc41f1ec500d607b847308f211843ca8433006a3e8c13a8f84806b00d407b847908c210cc7af843f1ecd00d63ca810d020e03dc23c8461086e10cc21d843f1d0e3abc01a80a904d209747938f4b053a0b4c02b82cb105a20c440187ff01d207e4061443f84ea1e5221dc47908c210cc3918f88886f03dc3ca843704ea10ea21bc0f70f2a10cc21b841f111a09cc21dc461086611e47dc4437886621d2137c93503f224e2085c437203d03de07b845f021609bc7e3885908661c64233426f81ee042c3ca885904ea09bc13688cf04e6234414f8161222620c2137c45f1f21042e1378795021609b479d80f70af2017c21d826f021610fc7f18161105a03ec2c1870f1fc915e61378795021609847ab443b84de1e5408582731ee909be391810a82c30a7c03e410b887e03dc3ca87a502c23ae47ed866d04de1c4c3948fdd1ee21a4435e84e9059e042c2bc86f112023d4c21d907904a61fd479c47a58042006c3ca810701e91bc67ed86bd0af21bc47a9890104a623e444d91808af31a4445944c7943610e4511443f8e361c74137cfdf02c3118c07b41338fda10fa07bc4330f2a03dc7a482611f5a11d47d082531e4a19d401d82591eca09747c38013004204cc0b087a5117e1fd47428293098d05862198fb308661e5407b8f4904ba3e1c12c8f6504a63c941308fad08ba11d47d08133106223ec33a8dcf0e261c743138fb11f5e0a7c46b4133821a3a1420f829d05f61e9207bc4330f2a117400d801301ee3c944698f8704de09d47b28fad08ea1a347d08579014a041c0868ead1d0a05840994579886609bc7b281bf1df6016c7d987130e3a3ec42bc8fae91a710cc07b879511a63d941398fad08ea3e843948fb291a70e742198f25046e0bc413c84330cea00ec7d9870d0e323ec47d782cd053e31843fa44c781b2131c7d7416191d21e9207bc4330f2a09b47d684751f4209947b282691f0e117446984331f5a3d947c3864b0026058475688d9046a10cc7c38f65083e006c01080f70f36) (ReplayFast.packedGroup 6 0xb9c07e8119126d087609b864d0cbe1d7c10e8ee8805f0854109827b085e0e741fa83df0c9a085432f86af0ebe0ec42488295068e00bc10289c1133e17ac3d085a312463d743f29030805f08541098e611f023fc479f8f5d005e15dc3828ff4892328344c485df137a290450a81370bf20c942cf4295852a266a1a3c579040a18920c5d18b04ea062a19fc99313e208144b44295840a25c20c5c001204a0fd48c5842309220e740088023013a0ec486e818b1336087e4b881f71391062e326865f0ebe000481283df052a062c10f82131e7d0a564c989f50a66278c2fc83250e8e167a0c5c18b043f15e4312821d83ee1d1c4ed418b843a087c326865f0ebe000481283df042a062c7bd8f431eee196c34684b30a1e3db40f3c4751079062e326865f0ebe08540088217003e0a5414e8e9701fe03741728eed067e062c4b0898d12ea25b40ec81e70f26102443c83468317195400c80230cbe04dc09d8193133e26d4300904d031626e43bb91d48923193400880230cbe084c00f80d51266250c49d83bd21ba24b43af8491026e39b4765829d1d9d011e10a8213008d18963a389c08be7004400c801f01aa00ca2efca0d0e8e2902248c95d0e8e250a0d9c763092226f20d5c1651d8d067e0cf81ab0336069c76241ab833e38a40c98e2a833f06ac0d9819f1c49176e04e871e8a27176428983c1089228740fc89b08bb325240fc89328a0b141431c458393c21d1c4fa457992e21d1c4c6453393c225a409b899289d708640ba44e9941e1d2c51f44db8e8a282a265c6cf09961f042e785d90f620f3436344cb87920f4c3d885d30d8d131e0eb908688cf1dc404c4463812e08a413b44618dfe1f0a1d5c7590755111634f91c2887f05bc1d087690816402221bc32b075e0d8a21ac2f321650bd633c904485771dc43b581dc804b0a1417a830105ca408c01282ba886718643e784130f7d026630d87ba811b1d1c1d38780808702640468026802702c40218012878f01b483643598bfa143431b42b582f605fc01a4045808a0ad41ac8c6884771a3c11d401380260f1a107c013041d10c600985de8417004c105425b8026096a0ebc01303ad10ae00990128853004c36941978026065a1d6c01320b50dde009919286bf004c8fc434580263fca196c0131f250c5e00990e0860b004c869426f8026426a134c013115d099e009843083bb004c33040278026009a099c30d05d100f601e910e821f146c2f8874c81eb15143b0406380261c7c1a2401b803619cc5ce403f807e018c0dc80a4817b147c2d3854281530fcc0608c4080bb0f5c1e6835e807700846338b9d03f2300a01ac013019a0cb2012c0130cfe0172004c209189a00245f14021804207ec1008b9080432dd41038bfa8037006c5ba820515f1006e0fd81ff15c1004e012826f006a0094009801b004200ec09985170f9618645fe8269017a202413380fd1d6d00960128035821e02a407a4025821e009450c803501ea16d45fe81dc815316e405442f5850a0c041754267802610cc7d584e91fa9088630c87ba81eb009407a41878c36456a090c3f303d1042e75385db1efd04261fb830481af221c2c7910a8187104c3de4025821e4254009c03b0266004c28585fd0c5a1b24385810a8027030c18e80c301ae00944d7803b02661f5c00980210212048431d80dc824300ec09987d7085e035c054811b039625fc0fb89d28213035c4aa8025807604cc06187d7004a0c5c31d4025807604cc01281210bf6042406186590c96004c01080dd0dce061c325865d0eba257c49e895901821b2c3a28e90830f00ec09987d70642046c21782750e69048601d91ad0265009601280d7807604cc05480130042145c31486250e2e035c133402593660884084803b0266030c3eb80a90866009400d82f50b6a169c2d989bb1356112427a8121030e3be217ac64b0cba1d743e38ff1097a3f5a110c109007604cc06186590c961c2c75f86e6821300ec09980c302120fe438591a0818708844a58221143600ec0998517007604cc37f91ad0bf6273451191f5145a287c4fb80a90c96006c32e802101ce030c07e85b907821d7427a87451d69099e00d803320310886137822104ce09a61e080bd09ea26bc0fc89d284cf00ec09980a90b7203d2110c03b02661f2c37f8517063e0884132cf95083e3dba110c0f50152006c01081cb01fa04620eec4c7143106d61fa826881ef03dc722410f807604ca085c0010d9903de2318e5681eb030c0da8990816b3eac2318fce811f1124275408188320bd201dc03b08361f6201dc0b508261f34040832101ea1454287801b00260084217916301ba1fb433d808f0dfe03f408881cb007502d605a89cc81eb1f6404087ed0f9a0c8400d80210cf6023c21786ff01fa04640e5803501ed02d630e80b481d3188c055cf5911bd023e3e68413011e1ef430d8686810302ac4a5841301d202044af40e992ae18342f5831d23160edc1de8945125e221c2d1910a8157042c05580e9129620044af87cd0672192c219801b0cba00843af80f50e8e3f0476184db12ad03a607487d90f9a19ec3f640e9821602ac11080e9136613e413289aa81d31f3407483390c9610cc32e81dd147a1d7c087874708be3f020eec4f9021f13cc10280f704ca25f207bc0f7078102ae08781dd0156284c4d08205086d))) (q (q (ReplayFast.packedGroup 6 0x1d1405444eb8bfe1f5431a44e9868a1512264c7cb08a63fa426444db8d521de2265c5ff2319132637d822088b3191c22c44c79196220a260c5ad22f112ae19583af02e906be3a1879f0d9206ba000c30100010e1641b8384892b12b41a2448b8d4e2102230c31304561ae413f443188fa11947dc40ad882a02b2215c6b3094510a603688e488471ac41e043ef85fa01fa012c419060240b2000c0010049077e00081de837b00040de40138002004a1d6c001098d010e0008042856b000415a42bb80020aea01ac00100690dde000843083af00040eb4365800210aa1afc0010851065e0008196868b00041d6432d80020dda13bc00106bd09be000834484d300041964267800209ba10ac00104d1084e000826683bb00040ee40278002009a02dc05b22ad06ce55e818b94da07e45414185829e16dc074c0110bba415a05ec5110c71008e2f585a10c1a13e4074401f85e6094a00cc509023500061b28019003e02f4000802303660d9405e80011292176c1da8a1107762814192809d073a17fc28b811923da038451288231395008e1b280bd0002061200fc01f0316008a00fc01906ca085432f82130316269451589cb03660fbc0c2842304ee09ec1dd8a11073a122c28b8a0502320c940708823144a007c24b8a2083170d9423040198836062c00c442386ca12520c5c18b0836108a24ac21504260fbc8088184892317ec2df4461a23a0002213c5ff0a2e441a1b2c31f06c9108e8f881b2803300640d943ef813a06121ecc5fb0a2216cc31843cb8bd6442c85d43ab87f61bd21bfc3a704b10d9618e85d9126d062e0c5893286b702e408843478bea129c2e642e58bd61d1c4898886849319e433b87aa83bf077c19687f0804b105414282e504920ffc012832d03be1302012c3ff082a0a143f8908300490b3630d82cc80231804008433f8b560eaa054c5f701510b860a0842685bb11d41ad42cd830614b20d3c319034d02962fd80a4857b1f1426542a788321182152c3fd10090a8e33c910084b70f4c12d429587de0a9a118c7930fdd087e20c83ca8433052c118421787e612aa0e2c3bb05b906f630d82bb0f7d02f61ff80bc834f034c17040238046176400c89ca805f0bc40178ec105963d6a0c2c1bd034e06120dec1bd134906ee1cf8325069502f636f82bc804724dc4ad82011291007e2fd80bc8033008c0dd8019003e011c0c580fd0a2e1df20ddc023034f080c0fc8964831707e449b4023804606164b081fd131d011e30c90d6804706144cf84031382106c1d1818b004626d42f8874504b20bc42ed81a68047008c28f85ab0c9a197c4c780470ebe08044de85fb0a85011e01185ab029e1cf40e289bc8047062c0c2899f0746195400c80230cbe26e43bb8769031e011c4c7418b938206144cf83a3031626e43b481c3136a106c0dd87631379070e2f887450b161e020ddc185133e26e43b486550cbe1ddc20d864d0032008c2da818f131e05bc0dd814f0ebe266c3128f168377267c4dc87690032008c0b785d9031e3c240e78593013e26a20c5c9c10316070c0dd873d137a085c2f881c51369085e4e083e7030a267c20183a30316057c4c7873d137a076c0dd81c30f26085410b81c5136a01cc3a283bb123a09644cd881f10ca0bc4192887106fe0b1c4cb841913620b9430a8ba6838b17ec28f85448317062c4de8201131d062e4e0864d0cbe16bc0e285f10bea062c4da89ad0ebe053c1ec41c58b5e0eec0c2899f0746270420d899b0c4a0c94434812d039e02740d3c5d9131d06161da8184831717942f880bd136906160c284eb137106164c783b50309029e3e580a6830b061410089bc830b153c20389c10836195432680190cbe06143af899b074e18947cf85d9031626d42fd85b51f2e41547c585550a263e743db863283170e9c12982f10bb506164e0864d0cbe084c0c289b50eba17c428d80730e8a162c1b28923025a3e0a0c2c41b0b6a45e42ec411f8b5a18e206ac6050fed029630b85a70c61011e0b78ef4805f1ba408582cf059a3a82000c4130001004628384c88003004410b80190432007c00083f907ba00cc40080dc8003193432f8001008e462c08f81a707ea108c10e875f0022084c00f802f030a03540868275038900be0c586c9002200642bc802f043e1b2c13a8735052a02942878517147208144d64295892a152210fc9c103ee276a10ec3bd231507163648734834f011c00086c90022085c00c8219003e0f742ea85e1006617cc06e810d0991047e8c581a70772047a0d3d18b008e000432682150022085c00c865f0432069c1ee80330be61d7c07f82e52406160c6da8da1059635120d3c6c9084609d41de8735067e145c49d418b8022008c0e28152830b061415282a31e3d0616739829f1cf9011e00087cd21da10bc1fa864d0022008c32f8213008e43743af81850b0615e40c58ecd053e3b420c5c18b053e069c71a418b834e38e20c2c2131f023cfc776829f0a6500be274874709b50006000902503161f34023842f07ea193400880230cbe054c3af802f133618941d8899f12c200640118185131e058c71781a71d8d00be1fa802f004600440a9842f073a0f7c10a821304f60ec410f821d131a15e44ba85f90f420c9448e892310ca217c2558983118e261c21f8964843b085410b8019003e07dc10e871b0e0a) (ReplayFast.packedGroup 6 0x1cc3c089230ece1f9411087910df60adc35786c1078213d405a42b78632145c3a086bb01421bf408c80cb056e155c13d474d961207e457846a787461d343aa44bb89760aaa0e0c6cb03822742310c31f0df912ee25d91f109ae18843e58047057e1d5c35387548c4347c426b85f5008e32848bc87570bf618823afc7d115dd12ee25d8af88c4318842df86cb13a224944238cad063e02e437e46e38dc62be23aec6cb13a203040e0c1c112491d6630891528eaf2bec0fc8ae28eab2bfc0fc8ae689af2c3c0fc8af6897707e457042ab94b62c3439b84bb223a2d8439b8321163a0fc43c981db072a2cdc3a382ab024e248c494885f081e2d0420583a1064a05dc43c440f8f9a135a155c3f10f26076c3a38127123a24a443282ab1682102c192843f10f22dbc14185df16510aae3a382ab05062ca41c3c40f0f9a1bfc1c3806485571b2c2fa82ab01822bd225dc73706423c845b9408f8c22129c27a808e8463101c0ed83250461090e18680f10286090c38982e886cb18643e583190a2e105c07187c106ca1db43b986f70e6a12ec0ee474d8c321f2c18c8517082e038c3e083650eda1dcc37b868d0e691d0628884e68d4b1a9422946218f262c445708b1716362c640ec84a70c221884039438f8f8a0e3a03fc30700fd1cf610d852a8e433f1423d8e488d8341ac3bc86c08d4b0f1c352453f850a105429f46a58d4a44b417446f19486030452346eda34a2322172c76905c91b1e3e282bd0d8e191632286ec8b23164437846b38eda075c19686b28ddb1bec1d641b5864206d21c7c2bd0dfe2f4c186838f0b9e1b5c124872c870f473c21783cd070e0b9a2c8c03907be1c842c881ff040a297c1fc81ff040a1bb45c545db8a2a176a16dc7df179d083e180841905b60a141fd8081194e03bc0ef826909a2083a1b1c3d7079a0d8a0b3c1670ed21592390c20503fe2e1a1e7c60323ee0f3a116c22d04fd1bf628a80a102350e6618486fd07311c7e07780f1004d0f7e1ef80388e2f1f1432e47078c360aec15346f584be1cca1efc3df0bbf186c2ef43df87be1bc63788b0503f62bb2378c20503fe2e021efc46f07be168e2d18afb03f62b8a2d1c20503fe2dda1efc03907f2168c01c85e90c3a15e4190911d2342006c1ef83f505061bc45878adf160e2bf406084a709ee1bce3a386888de3076c0fd840d15ee2b9c5728793064a45ba2d1c03907f200e40ff82051716168c376d11d170608d45ba46eb95ca07ec57e45cd8d9603042e646e395be2c3c57e881d161118c62d0862287f30fe462340838f9a020a18dc31b09ad15ee18d8ffc846709a431882c103ca0a2418b823303b9151e2a3857a8dab168c2d0859b16a51b4e3e48082868f1e4c1a34677863a19da0cac7cd03291a3e27b868e8cc31f1433046a387f61a8a1f7c28507dd1b361db876084630e9c11841e78cd2079a076c48301d90136235804c847b1f1415e83fd0d8e09bc2e887ad0dae0cb415d823c8d8f0ff413787ae86ef198432883768d8b0bec39646c38c1a183c61946bd9d6e3d441658f6e8d670ff43ab87ac886b0f8c21a46a7874614ce1f385328d3301cc81f844c8d2b09a480d44af863e3dba147c4af051d19de05186bb0ced0cd619a835e832b1bdc343410b9c9a3c1c0ca8ee2805f00bc085468f8c1a4532346c6b903b9113e34c844e8d0f104c0de43c38f621eb430183c28cef0ef413e42f58e9631620aac34503a9012e17a8155009512ee33b84ba8607186c181405d80ba406a2bec8350d8d151e8e6857c81eb03d42a343f787ee468233fc22b04f501be30d88d5049a01ba33dd0b70af50186035806104f919ce2f585e916c519b62d5915a8cc30af415d81dd0df6026232fd02f0aa50cfe301833e8cbb186c5e9465b94da10e453543e5829e0f920dbc3fb036d01c628f857b00e244a232cc60d094e13dc27646558eea0e5a329c61b054d151630d85448c9b17ac2f68bce8c9717b42f38bc88c8f15fc2bd818110ed00ae0158a7114ae04dc55841a587760692321c713057d18f61138313103518ee2e8886e8a4b1d1429c446585ba1faa218ce3b08ca3e3a07bc43101ed0bf6292874081170eec17e8227011622da25cc181097118d60c0857d00ce073a29fc3310a7d18ce2cd8c348a3b113461944b982fa009a021c5b1004e010c5ac444d8c1a13dc8e9443d8c1e076c07384f7094e474c46e88a9106e13bc276851d0dda1bac21e84390c86225c22643cb8c1a13dc1e54495905e44a21c7c1d700c9056600b800b02b103a6383838f16dd004625c801101d21e9c24a44dd908a0f84202828309ba1602318c6e30daa0772316c3bd122918a61de91da8c4f0d7c39646258b6a2cb22c6c5b50b1917ce1fd8436812f1ae4184809723f5177e3e68bd28bbb101c2028c108bb71aec39941af835e1e721bfc74706fd176654485db063a17622edcac303f229ca2ecc5d9158629cc0fc8a888bb317643e7842f077a29cc52c81f7151117665398adb03f62a222e6c7b9017d169e3e282fe879f186c28f86030f561ec43aa83c9079e06f436187c08b3f180c13387aa8b071f1485042bd8dee0af22bcc7cd057d025e04b80f90116009a228c51f20ae126c0a6814708a2009c01a84ad213d15de18f81508aab1bec23342358c1a08d22a2c775054d14ce4e882f30c7914b630684ec8a27)) (q (ReplayFast.packedGroup 6 0x4f60e6857303a904c660f83fd061a02741dd87c500ca084c34e83a4825307e45e0830d17720ff438b87c50dfe01941098bf517d61a7435584a70e6604cc279851501c22f640c68b88815f00ec1e78339067a02740d681f9094203042fb81d906720cf41f0830d058a1f1437f8065083230ac0f98c5718a61d9c19284a709ba07a409e813105b20b9c09984e105020f34070885b0426219443880af0d521ab40948ddc85b31f145e985d700ca1d9c61586ff067a08dc122825f0702084c16c886a89c31f145e985cf0832019437f82e7079a084c3d7869d0e8614e226ec7c517a6173c032876708321bfc409881910ca223c356823705ce0f3410987b10d3a1b2439984f3098906b604e80c10bee0c340fc84a107c21c5c3e2806517a630ac62b8c5b18a61d9c30484dd025a07a4409881710ca217c0d644dd83aa07342c385b702be0f0445384491fa112867059037094106b61f087c50dfe019420c8c2b18ae1d9c19281ad10f61ab2250c1bb185506b630187b10f5e1b3c3a1874f0a56018c0d64213857a01945e985cf04250f3e5c48339067a0e7e1868bc1064a1c5c3e282bd00ca2fd45e988230b9e03840408399079a084a1bbc38f03df07bc025434b8976073217cc2bd0f8a0be2196c7c52142315c1fe82bd0f621eb42e7826f0f761a7439585150872311217cc3cf0cc206f415d874f0ec90b662fb87e903d204b416c831f0e590b6630187a90a950a665e0839f05e60af43e2829517ea0a641e482d917e20f3c1bb42d985062f041cf829517ea1f1415e82f305320f245f580e70c2a129c192874b05561ba416c910309ea212c42783c110ba209c04f85b1069646240fa42ab8c360af43e287bb08ce1dac15d832d0f5a0d8428a843917b10a661418541037a1ba45f584a70c2a039c16c910309e613d442783c1113a027c2d886b709e2111c2504295864a41fc5f54267857a1f142cf82670dae0aac19641ef8532304c14c84e103de300c131823d0f8a42841fe843510fe220442287e51712030465686c90f5a1d0c6158c57071a316a0f7c299183e1f14270829905f207bc60182f305062e242fb80c109ba21fc21a8555052913760ec82f3102a07a42aa84dc85331a8c27086a70d660a640fc8b9c853308f43e290a103f22f0414c8bf117ea10d42638370847b1f1411e46b383f22ee2353c4e103de0be40ed87c503f200ec5e082f305060e7c19290b310fa21c42aac31f1b7508f62aa823c89c3138460986950f8a300c60f8b890c7e0be417983a70bee0304859887f102a07a426e83b51b91138627086a383f22eaa270c4e105e600ea270c4070d2a07e401d8beb1772039c2704695857a1f1436391090ee61aca270c7c5057e2fd415e83a7086a21f444088490fca440c3749087075a1d9c3b986d709c2167c5f845cb8b56073a045c3bb01160514351453f81c2044229cc73d04f513961f584e489130fac32b874b09110e462ab83908a4b331426ac65723220b821f7c39f0a5508ce180824101f20fbc1da823288c70214013424b83f22fe2119c0f101de118c01341df837640dc32b408b86020a14045400188320c0414283ff000203c40ef853f210608cc1258703004906ee0a081ba897705140a5802683771d2c0dd408b81161a521e7c5ab0a3e0f3a02ec311044e0eec02e42c38b560b0a03ac311077601d219dc145004d0ade63680c117990aae0eb908480970aac025838514a60cec2fd9095223a0adc8d5433b94a612ec3eb8a57223a290c523881d0676292a25dc21514b90e1602582ab070a145c3eb86170c6e1794463832122a216b4213842f073a161c1e084d5160a2d8c5ae8aed1fc2011c2bc91a10f2612ec3a28b1516462cfc1fa840d05062cbc19281410b95135688e8617084e0c843eb88c723420fd4292853908722d9458c84d5166514e621c8af08a4b10e45b644d58182129c27a86f287570eac08d43858556012c10a87d722a2161c1908517223a0e145af8b0516b62d8c3098433194246840ed87930ece2bb42f285fb07ea2d74597876102ae146c3a282e1028222e477088ad0eb213542b043858556011c155804b042a0c841c28ca1234217ec1fa86e2870b085428b83850bf646aa1c2c1db0a4a17d43c98321212a10cc8d086e90ece0fd41c286130a722d9458c8b271666129c365840d01ce1d1c2a9891d103e22a441b81f50ab213c229cc61303b612ec2fa87930a361d1429c84a70eb221cc420891d207a1f9c3d09097097a46ea29ccaef162e2074598452586422dc458f8af7194246842fd83f516da2ce417091911c15135e2ff87d50c6d12ee1f983f115c1109627a83c087571f74212438596362bcc5b4881d166902d628d8524809702d40258a4e80f7146c1c2404b816a0aac0258517101a2d245a291790b5a10e45a1404b816a0aac5a591f11602184c5748b4f07e61e4c5a285f703b2145c3e58047194245e459085d10baa17ec2c3840d16921d1428d84bb06322d1c25380e700f61d6441488b9123a1a140fa853905c21e8459d815f025a2cac364836501c60eac195812b0e6a033c158804a897732842fd8b490e8a1e4c5a28ae90bee07645888b47024e129c3ac891c816b02d402442b78de201da05ac0b5160a07e457640b5855612ec8bb84d70bea0c6428b87cb008e32848bc85fb0b0e1d7c353874d0e8a) (q (ReplayFast.packedGroup 6 0x1554103859d0a3e16ac0a780eb04122dec1d185330b4600ea302c0b10051168e30e880b00bb05cc30d863504d201722cec2070aaa08242c2cb850d322e0a2aac23d0a3b081c5c54043804230c41ef823d1876010c28e85a10aa230ba28ecc3309ee1b0c0a785ab16fa201c3a1854880872df46188c351d26249c452851c8043010c100802100860de60fd8bca80431384021820103f62f1c11e8bcf0dde187439b820103f612ac5de855505fe2f241bc80208aab147c0a785398b56415a1bcc3f105061e4c20681db0b363a743a2891d1246207c43887e505320db41bc4043808614ae61b83e5840e2e1a021c61d047a0f94103873717161494295851f029e16ac796874300860c9a295c207170a01cc021cb83124e229430e86ef0e6e0e3402183c08a4b17ac2f68b8a87cb08f430e8c3b0e6e2df4292851f029e16ac1f28f2d07821d0c2d086c3186613e4403452596fa08f461d8c351d26249c45285eb0a4a0f041c68c328a4b18743778737008705cc2878cab0776010a278c5ed0bce2e12274c59b1791138614b8c0703f62e8200cc09f0031128604e91a6852f168c250829709c113963e688f489c329ec0fd8a628943128410081fb17491286605820716ed0d9e1db83668927194424943d591860aaa1e9c8a507190f3e5e384f917850e3630684f90c61070e1d181c2870b024c08d432d89ee188a18ac50f0ef9070e3b481c285ff143c06986e109990ab608c81110a1e03720aac5ab02a907be2fc879307d203040f789d1123a249c43887e916050a6e19284090b02431a14cc40d22cd077e19283e910fe077c42e852a851310fc1ea838c84df105437f839304b60b9a125c60109d108ae15a8249006907be36580c1055a27420efc79310fa21fc438891f0535074615191010cfa1cb20d6c5f100f5063e0e881ac801f003c005818e83af10041ee41d188e611e439041ad8fc6391a04ac24b18bd022604a8089004d054e0c88288808b002c0a94001808a1b4c384800082ff146c8e48370826307440e6809f0b7501e618c86df0c7a02741dd81ef00f102be0bf817b04d1000602283ff090a02bc000804506321b7c1ff87c502c20bfc2e7860317a6447461c8ca3197a330464280e70376331411e812901722f346518cc1067a077c649412983ca0b0434083d30ccd02be022838500020ffc0578bcd04ce0af434a86df06321f146608c9302c20bfc15f910902623312057c315142d000602283ff090a000405781f9008a1f140b082bd0dbe31340d68c1f04de1bec19640af808a106c5c48be30f8a075c17f85cf17a5000602283ff090a106c02280090002106c0eb841b189a04a41154045808a0ff424283f9053202bc6518c39008a0ff43e2823d2142331466081bb01c232f40738c85061a019437f834984261aac17443318a2a046214cc3310e6d02be34a804587f200ec1fc804505320e7c64983cf032202bc64c429987f201141cf8299094230e41e78045067a13841868ca306921b243e282bd0dfe167c35a872c86932f3465c80c1061a2f342fb832505f2331465e8823087e129c070886706924192270c3cf008a128414c8c39067a321465184dd05f2331226ec32520fe32f2250c3cf008a0cc41cfc50f0dba1f1415e84850b3e0f2437d87bd0d3a1caa198c191015e002214cc26700890a5607791ea84930cc40a391a2808b0fe402241df864a1222022c4a1008a0cf43e281df049233046428bcd194619741928281198909260ef804504921f1419e81f91856304c62b83250cba0a0462d4249867a2e241cf8baa83bf011419e83cf03be33045e68ca3064a122405c82b7052a32e20efc24903f230ac62b81df0172030400482958dba3242124c1f3057a1f1419e8bc117120a5414c8bf50012181436e850f090a0f240de8249063e1cd2022c0450943324c1d6cbb9058b07e460f4045808a0b12169c59d19650b161c78bab190a07e46094045858a0f3c0c887c5057e128436e850f01aa121426680cd008a0b142bb82d286c30d841d644a1801204a46608bcd056e14921e7c3f90e6d0e965f18beb09ea2f62133c7c5057a19141334377806a13321a4c4f309ea04640508cb280870344066804285b3027c2db81d485a303840dd42af813a401a155c5931cb50a262cb80e8850f14242db82ae85030b8446084e484571a5460f415182a20a1c25d41d7815e04a40fc81d683df068c144875100c5075e5dc8bab17120b445f88beb01ce1a545e081bb047a2fd20ddc371031b42443424129809602bc09487c5031a07e40d6c2ff0c060ce40b0895107fe1b7c18c8c2b18ae06ec0ef88610172228c0f282c105c21a041e981bd18b506365e0832505fe180c5f88bab067205844a885cf0ba21b7c1ff833d17d62e24253907f17ea0aac3748339067a2f045c48325175641fc5fa861501ce0f845e083250e860c6404e818d019e032c25c81ad010e06f433c87350a2a040c5ec8ebd08fa388a0d6c21b04560d2415d885b0b0a22a422384f0831b0794160822b07a606f2094c339015e1b7c18c81290f8a0bfc0b0860312a207e462b82bf2212316c098c1d709aa1a04775412986720ffc36f87c505fe05841e1860312a20bfc3018bf102c21b7c18c82bf22122fd40eb858b0cf21a0439a81e50a2a04345ec85bb08a61e8a057c04b03de0ddc05781290261) (ReplayFast.packedGroup 6 0x1944705881511be0c3a040c081079a0d2216fc2df16ee0bcc172830f8c7a0c1e306832c85cb09e44738885074e42ca16fc209003209e420c830d0dfe0bac1e683490c7a0f2c28e42d9813e0cc2152cb7d0cae194213cc279182a07ec5d642818a5607ec1008bca84f308041038b78847b18042f184ad0495079e1a8860b14ca035c53b40118b6e00420a2c4a70de504fe311845b061d043e344829d0cbd04162c783a105c902d61d08c82811316240874043864a0e8414040198032010c04480b507ca07fc29240b58c3a09e439b40898bce17b427881ff15e1010e00c8351003217a402187830ef602d410440438032010c082837b01120062082c739060e192a05ac3b9020a0f442bd40898b061932021c0190bda17ac10084871715006612684b505a2010c19c861d00760224010860b047a04fc34a851d0c7a0fc411a820900320f0427c862311be247c3cf86c9016a3a7432840b5875e053c64882b506ce08aa00cc4b505a2010c09f86950a3a187401d83390112008411e84170c7a08d4104850f07e20ebc305854f013e0aac3288e9d123a248c45688bd016a04b40e6815f056a425c00c84cd0ece16743859086827f010c16884b506720224010823d0cc604fc1e081450ed218f427c8449071a237445488ad0d261724296818581c20c520a2c13f00860b4419c8089004208f4305861d0076082421183fd0c46147446e85830f8a05143288df71bf6146c41b84a70c7904fe02182d10cc612d419c8089004208f430e803b013e145415284b3090e147409f8651029e16dc82b81850a4210ac13b413f87e21da4305851b0e8a3a741ea891d1246249c1d188ad117a1f944528b7d0ac202d43c48623027e1a2c0f342a585a2082402183390112008411e861d00760a9402182d10672022401082090c16160c3e286510a3618f427b84a7089a37bc6f588b48557053c16c423d8a9e1a5a044c0890c3a0b4401d84b5008608f41e085a1078218f427c860d061a0aac29586a508923e847d9850f0f8a1782155c63d0c1a0c340b987170cc10a9628e82350c7908f604484b50776158a044c61d05a200ec25a80430b0e0224255852b0c1608f4152851d07fa0c3428785bb052e05ec0a442a589560a942dd423d81120ebc195835d0b0e106430e82d1007612d4021809f0dfe0c341c78515052a046c31e851d097608d40e682b5041102262c3861d05a200ec25a80430c7a18343318089078213e431188dd11be22b448f83c10c7a183418685870c3a051428e83f11d3a0ff4328850f052e16ac0a4852b02be1da415541458b0608f42dd408980860b4433184190c7a183425a830d0dfe0a542c3861d0076027c2db85b10ca214ac302851b0ed2121c044851d028a0fc474e8745123a0f54456839d05be1592331cc23040e2dea302c4b507761812330c51d07fa143c14b4563861a027c28a8caf0ac519465c28207186918f65c182071865158e186809f0a2a07542b181188c631f6c10386328c0b0c3404f85150232046c07880ef0696037600787dd20ce03722f0c3fd0a3b147461d456381de12ea2aac4fb150512d616886ee86e302dc044404383f607fc10082d115d20b44021861d06e200ea16bc81f10920b5c43843d592261f821b8c1fb04022f3c1f886ef0c1e0ce41dd809d07aa00842c783711792053c2a881cd07fa143c18a860519550ff610484230ac50dc60fd82010dde02741dd87930c1e076c3a28e9d00f624744918927115a22f44528371202a0ff45de812d096a13cc0e68209056a32aa1eac6ef063e02741dd81fb04022f3c307807f178e2ef42f0814f0aa207342aa83c102be2f2c1c6876907a917860fd820107e21bbc5e484e91d3a08d448e8209115a143c14b837102e62f2a1fed1d30c462f242a8843c85a30dec1264297816e045c07880351962009a021c307040207ec02185831791010e183804303f6080416882970d2a2ef40dd80e7178d0b46183804303f6080437783fd0d2a0c345de82d10691010e18381fb04020ce40218717179504f625d813c860f475c1dc824c841b1784106407f860e0eec195824101f20d74331802701de0a2c03f460984aa0b9a1a4c6ff0f8a0d243fe45a3986a3a4c5be459d8e4a1ca424e902904ae42022aac61b027a0a9a2a3c3090101149e37f86010c36422c3b5877104ee071c15d875b209913865828b0f13a22be205bc28b01de12b406680b6811314240448119023603c401a44d1882210b21a7c7a30f2e22ea116c0930459082e3ad834f0415118e3b391de87eb0c0414283fb09a10936126803887cb17ac2f68af686f30de40ff81fb15e50de65858205170d045e08c8117010a00d21b3c08503990ca636c8734804300841bd8328867f024423140138026074a194c021049b09cc237416d961e08145c540eb87ea0d9a010c021008608041f2404380420de461b402180860804010405d849a151a010c043004213840b681fb14d218741ef833f0dca2f3c2d5814f01d62ef4194803b0a3e0172194c79303f6268c5e2840d03b60a0c4e883f1123a21c41948bc706eb274449388a5124a223c48e88a9103e1b2c0738235071a02fc14c865906ea1a3a21ec5a1178505b6021802107be138429381fb0412268c5e4823d09562f3c5de8bc70f26113446e881f053205b421e4043808600841ef84e10c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c31188e10fca23744548bc716fa2e9407386590d1e1124374802117962eb41818023177a07541d083ff0dbe1f140de86c483c308042f4801117060e3446f891f03c22de403c83bb044e2e2c2c283270e860bb20f0c02317160ffc36f87c50f62180c21c8b8483ab2f3c1008b8a837b1d0c3a587b30c062f220d7c1e1049505a6011863c82cf16a411e41358b2e059a03ac22700e9043e2f4830682030f841f740d587761282064c7c50425031e185838681571b542344089819e0fd2040c64f0c8901be339804a80430ce4010401983221642001c0c90006031a008c01101aa02ac53c401180de07ec03780810032040409a80110bd61e6449881d514da29bc48e84f7103e079c2ec85df0af2298c533829902d20dd2008c13507e217ac0808089037a16dc03780810032004428381af0db21b4448e88650f9a1a1c2ec858f021e1d1c21f8fe714ce0ecc1b0870b085d04d609a8101811206f42db8081013e0c8408041bd80de07ec1e081bd01aa0064104810e83ab221c53241bd81aa04d604085950269036e28783151956033415a839080df022404080db0b6e104c33b86bb0146127c12b851f0bbe15e403740db81aa02040ea8a8101b6200413740db8102035454087cd0c3a036c38085550a323a2a055c1fb14c1022606a8089150e07ec53840898032020406a8235037a02242d887610b362acc3e68fe6811308d406a85d90102006408781350112050452f80ab14ce0ecc80142358b2a02020eac01914f904fe2f3860b027d06f60de80d50032075411a81fb14fa09be5468023150908d600c8a6514ee08260118a6e837b03540de81d594d607ec54041bd81aa020440081bd03f6196a0dec439150504d654681fb14ed04960be8183066d043e53e81fb14c9040628a82d902360ef40804013813a32ac3be801303a9040604f8013026903ce04f851507560b6205ac141016903568f08080817f0e7427240ab8e960e841444081810202ac2f6810f0032187401d827903f60824060863d017e0a9440a88df0c660c1a040c10f0d8602ac04080190dde09e40fd850f0c7a0354080851d024a1d1c40384f90782027c079410181aa0e7c37740d58dde143c05581fb003209e4087865101aa147485d89270fd20a9407cc0b91955035605581fb0ca21bbc287801904f2020436e82bd0f8a121406a83c9099a02e408084d50e6a0a0433c81bc81e716dc24d84a3047a1112055c6ef021e02ac5e28b910102038407c8bcf05b624744548bc7046a19642c3843d088e03ca07cc10f01562f145be8019175a020407087c507722f242748bc70bd2038418388dd11521a3c374831f0872176c1e040ab8a1e043c04080f901560f3c04f8cab0d76033407e806d093902ae087850f172200645d68cab01a20b7c3268bcf015609ba16fc50f00321b7406a87c51fa631a43c382de81f3043c5e3850f00322eb418682970dfe0c3c3268bcf110e249c452838d0782027c07c86bb177a041425185b1050109be5be860f23a6188c1988bc8821f081c087424982f60922087c6ef04020cb45c082e500322de45ba8081021e2ddc20282f3074e0dfc21a851d1106229431e844d060e2e1417c8696821f0384077863d021e100c331838f0a8a147434b8234821f0e9c18683e306a2027408786630482025c1da91fb0d6a09ba087c4a709ee0c941e5851d0d961d1c08743cb864a1f1438b806505021a5c3b3830711ba238445488650fca196434783810f1e1e3422487490e290d461d3842106fe220c28e88a50e2e1a5c183432d8dde143c30e803b07c6080400c82790102038409283a7065a2ddc20282f3216621f443f8849123e440c8f286e90a3a1b74187810109990cb61d3850f04020c3437f863d061e149428e8887011a1d1c48f876711be2444153838d0f22186c1e086af0502027c3b491fb0cc50c3e36e87c50e610b7e28784ae850f027c1434125865a18c2040c6ef061e0d440fd8bc700320b7c187835103f602045d28315041217a430e803b050610344d1860f03b609e41f480e7094e0ee45e782db0f260dd448e8871024a20da1dcc1fb05f2099c1408bbd06cf0c941d0882281030d440fd860f0c3a00ec187830d01020b645e7843d062a0ff21a8c61d0076006413c830f05be0c5410480bf96fa03042f686c30c7a13dc25380bf05f21bcc61d40bf89ee0a0434b80d7060e147446f88e10c06099c3e2888b0fca198c05f83a10ed21b2430f878c86930f4c493430f86920c5416f80190c3a00ec13c8201040e08241f182e516ee101417983a706fe108428e888305f2229434b830e86930c3418a861d0076080410382d916fe18f430680810a3a16841fe43318b0e1a5c11e843c865b161c34b85a1078208f604f850908a107860f0823c85cb17b42f48b8085bf0b7c17281fb09d20b9416f832d03f62e945e483150412192c19842e5862a006413c861d00760b7c31882e4865b0c5400c82790c3a00ec16f830d05b20f041a481fb1792166419643498ca2166417242df840218c418a820904021944278861d00760f8c103801905bd0cc61988307178d0cc6206861d00760a0c0fd860f03b6006413c83e911ba237c454891f05b61f145e384f7094e039c6a584ef10e21d64374832505020c0c5de432d83f6183c30e803b061a0b641fe8081179d0b96104878316fa) (ReplayFast.packedGroup 6 0xa442fc837f03f20bcc6094113802209241d3800107c60a4c5fc8bab0f2614cc1798283086a2f8c089887d0a1e1804364887106ee0c8c005820d088615da046c011075901ee047807b02e2186428b80470f9645e46508bfd084e163405e85870bca02340fc83c1189e10e462c408d874e221c04689290ece1da40fc888501c610d4604417182e2186428b87cb1942109c2c680bd09622fcc21c8bda82e301ec1d380470f9645e465085870bca221c04689290ece1da444280e3086a2e8a0b6c06d204d01ee30c807b02da109c0fc8c2082db109c5dd407b80f607e40238bfd180e1d7460c407b8f321e4c30c83e316f2145c02387cb19422ff40ed86130b1a2e842f28bb10ec22ed403d81c10e8a12dc7eb4161874e0dfc12985f517de06b45f040919732070c5c7408f831e058404780110122337c63d85170c321f2c2c680bd05fe336c669843919a902460088091012b2fd40fc8c5a81231d1c04881f90a2e18648bc8bfd0b1a16e40b68c42812345e43e58bfd0a2e16d42dc8be10ec22f5c5f484f51fad023e0088161011e024404a416983f2317a048c08f031e058404885170c3216340b481f9180905a60b484d5008602e40fc8365185905a60fc8c588123145c30c9179194216342dc84b117da1d845f98bdb09921d2c22484f51f51023e0c78161037a0784008902103f2248c45e82e10fca217c48e88a90bf207646018c570082004418f874705fe313404884f30a2a314c6228611094e112404784ed00f20a4460982cf06fd010600888650e8e1e4c1d383e103e630ac1bf8769064a4764046878b114e21c41c0866b0b2605c416380408123105c12481e70dfe0a146538295004e02440b441e7874e027465580af0efa0ed406585870aae0bec13e41e1837a40840fc8923117a0b843a3851722fa1d8460082ff189245e43e58c510b7210947eb41bd802206f45ce801107c22e240f381e117e2026c17f8beb094e2f8a0f3c0111712184c31f879309e6143c28a8beb04722f8c5ec84a7110e164c224891d011a207c45488370ab6023c27682990dd203842528baa83c3004430982ff0472221c48e8865087e2f0417f8239110e247445481e10b6e02ba0f0c01117c62fac2538bd9074a11240ea84ec837b45f43b085170e8e0e9c0de858b00e6248c3f287910f9602f47eb81df88ea0f020decbe70f962ff405e8fd7084a2f7a0d6c50d0b19063e008818f058a06b40c74169863205a20d6c7cb0a2e02f431c85b517fa07e460b8c1b087230620c7c011177218643e5890f06b202f45da8bb108722eba0b6cc4b08723152057ccab015e0aba0b4c2690235058600891f10001035e06b83c0827f1ed414782ba825304a460d8745184104a63a382f4821f060c32a410980220b4c66041058c36106415382e7051a0aea06bc18f08fa11dc39040c98022093a05ec5b9017902b620180968137184c0ed87930359025e1f6842104b217140ef40798dfe10641848241076a02b41c982e70ee60a2c04b825a80eb004456e406f8626189a010ccbd0023004430e806f00421cda037c0110ddd00e610d81a68047039c5374019a04214d448e40118f9a0044010801900460de2008c46f223a0042011c8ff064221441ef81950a1e1ae419440198032008c0ff82050042187439b82d116f1008e30e80210032008c39b83210f9a10bc0ff810507621afa011c09b003200840ff816c8033008400c803905a21baa00cc021003200e440087cd00460c84217810507621afc0fd8ae680472bdc0fd8b0e8033008400c83df06f10066010824d00f207ec00c809b00de183c572802300e9026e1fc803880f301e4190803880f3006401080391e42447456f8b0515f2138458785cd160d00e6010803880eb035c57b402395da13dc5774021804607ec00880750212004403a80210136083c60a40218022008c04d80791876408449388a51866008461a844d05fe30c2010c0210b6e004403a809b1866008c03c8c3b2042249c45287e9124a223c491885f0e8e0fac180809f0bda032461183a1020a476481d8c37043604b40f1861b0a3e059c0e78635186205f413484f7094e14dc26240c9849200842db801100ea0c0404f80230bda0dc46188c33021e1a5c0c181cf025a05340f4871f06b5026e103802280f3004403a83010042145404d407580220c640de8021878200840fd802280430044010911d041e09e4008911d02d20044010820f00ea447428e407587fe1b7c3e283c301910086008911d00220bfc01181fb040e16842f680110d6204a4010860b0c46237c48f8079187613fc1c586c90e8601d2094c02303f6081c09f8c2300220c6413c83a1064a079c0fd83ff0dbe0af43e285a702c20f0c2cf85cf0ca204a405c8488827f008c00881e105fe09e4358813e83c30dac0fd85ed0d2a18f41a481e0827f07ec10385a1027e079e0b48c3a827f07ec10387c504ce0afc3288c37028204fa0f0c011040e07ec28e8c232042168c1c58279029e1d0c2f941d581c21df20e4c09d0221026e36f87c509cd008e00883190046145404f811b019e0b640ea871f08320a1404d81c905720cd20eac0110632008c0dec515013e046c06582d901fa01b491240238782008c008911d0c3a0bfc00440238022447418c81e1178e06f4107809b175a008c0ea83ff019106f62f485a109f6)) (q (ReplayFast.packedGroup 6 0x8640008113054a1cdc12580730eba08f2039c3bb013a000408985f907ce143c18f83150026046c05880290b5602e40e68279025a3094039426f8432086c39b831901aa089c0d283bb013a0c1c89683c100c609fc1318723086101460c485c100a23c2a119cbfd0095081e10381fb04120504137420785a6081c0d6414583fa080c52f40f781ee0f02063c2330a1e13cc063807f0002007c1098021041a319c102818302890c3e373872c815f0e64057430d855e05840b481f905490abe157830d23c20a6a186c16903ee0a92185c239110d0c1e18c811b0232032c2ab42118422202c8e587cd1015082e3a9820a8603007c2d79150856f16bc0e74183856e0832076c1830ede0ccc89580ec8323141c05184e282e30eec1ab81a300d61e1203ac17105be05c40c881ef23c201d20b8c191060200042ca817086030004405419183220c0400082188603044c0c8c30103220842180c00103ee0a3a17ec58110420a620b5c09302d50bee37a82e685eb055c29d890a85e308ac0fb81ac851712fc4908f1b0515088e33a822285df1ad434642078272081a175cc3504062e12172cb8303fa2f1a171c48f1d910b7616e846508ee117c7204221822a20441104265838608d20f0c5d31e6506d63e782be826b185c2d784ea817b04e428940918e8a17c43c0407b96ea01ec3e581e080f704d45c881b515c2078404880bd173601ec53040bd836a2b8405e81e0812306d457081e1012202f62d781e10c72145c5304091826a2e440da8ae103c22e6c53085170c7216d405e809123ea2e7a05ec1e1017a2e4c28b83af0efa027418f826505c6107c71d846b09063e3c2148f9885c738e423584831ed210a47bc41b5826a07f45c8413b8bf61f5c312413583c204d42fd8ca114c104d609a8ae1173207843eb80bd17262ff421c8b94826b07843eb8b99032206d45cf874514c20c8428b8413026a2ff42168b9717362e545c681570ec2047c09d8ee109ea2e4a0dac21503c104d60f0813517fa2e5209acb970c22146c0f08215173e1d142f887930fae129c17187f90a5e231409d8135171a29840da8b8e85c7076c5ba40d98b72036206bc4a301ad023e2c5826e80c70c7c047822700c645640658577067500b601687f324090b7e089821303f20a3a16dc3e7237d0b3e23b82ce85230264229401180220a42169c0110a510b4600883a48003004400042638022098a025c01100950ade00882b6859f004433242478022091a163c0110a790b16008863e857b004419e41f3802207ca097c011025d0ae60088b0c855f004455542a58022304a14dc01116510a3e0088bf885170044281428980222f02140c011194509e60088c5684df00445b5426780223302129c01118b5093e0088bf4849b0044662424b80222e2211ec011189908d60088c2a8457004460f421b802230e210cc0111515084e0088cc8841b004465c420980222cda103c011193908160088c92840300445b741ff80222d020fdc01115e907be0088b7283cf004460141e180222e720e2c011179906f60088be2835b00445dc419780222fc20c7c01109f905de0088bea82e3004452d416980222eaa0b0c011190905460088b66822f004462941138022317a079cab300563bb2076c76105f9038e36d83c4812b186431c84910c6d022604a81fd04062e2a006c00d0016022407e4095802233240768095198e16bc5a78c3b03ee2f3a04bc3110709025661d8097196a210c65f8011012a2d3c0b2861301da33243e5804701c6321c46688290531038e0088587199215a43b3876901c63292076c01122f2332206dc77105c502be0cb825b05d5025e5e78c3b012e331c04a81f7169d025e00884c1199102560088cc90a2e1864650917917fa16342f285b91976330c28d8011196a33240238c870c26076c2a78cbf0992129c07384f508923734245408f844e0fec80d8151211102361e4913480c70c4c1fd83bb0a0208640e286b5065e0d7a030c0310cd203b2020c011003e2f340468c6d190a30e40008cc90f2607646628c930082328c19e818e8083004400f8bcd008232e4008850f192633140308cc101f21352030c31f0a1e092408b8417013a0ed406d8cab07ae0ccc11582ef00c60182020c011003e2f340468c39190a0c7c25980f3008102360088c851872324c662808d19460cf426e408d80220bfc65c8011197a000466485f90f2607646628c93094e023466082e10eb222e2046c0410b6e145405740418022324c662800119921d1c65e84a701ce184c2fc83eb1966112427a84ed115622c440a891f1052154c14c815f013a0ed40e6812d098607a200fc011003e025400f808f0c32109c0468097008e177402081f918b9025e0fc8c1c811b18645db8bf7170e101c0b082f3008e2ea2020c1d9074e0f8c3c987470bf240841bf891d1246249c0fc82f105e6217c3f48c1102ee145c65581ef10e202e462583250cae0a5c614824918a9007e047807b0022000431f808d003e025c0b485f92042247449181f910be1f940204097802207cc1d3863f07c62fe45c48bc10f261d1c21f8325012e1694433401f811a01e400883a70002007c0898171002218fc5fc8b8917822eac3c9818f8ed205bc14d401f80220a440b88011074e2fe45f8801f1755044e0088417052218fc14980010802044c0b8c1690022) (q (ReplayFast.packedGroup 6 0x402006c00d024e07140488001051e0a2412581fd03f60e8c203831f001e01ec04f8ef31ec205bc1dd824f035a032430d8747069244ac7c080d30a62440204fc127038a02441448177049607f40fd809d07460c7c007807b013e05a407380cf077605c475540cf82ee003c03d8091024e0714000828f07ce0a24125861503fa07ec20383a305fe06f4253823901ce027400682c50f2606b400f8325110e228448e812d115221c40e782c90b620b44277409f824e0714048824b03fa07ec007807b0116197400f400d8122000409381c5051e05dc125861502be07f40fd8407063e003c03d82ff0472027404f818102fa09a408880e103ea208448f800c813f027c09381c501220a240bb824b03fa07ec1d1800f00f6093c00f86070ed20c6404580d5077647347c6409799561df404b814a801b02440008127038a0a3c1f3831f001e01ec443879f035a1b241fd820f001a0b0400e8316813f024409381c5049607f40fd831f001e01ec04f836105b2046c067814b819600a425c80ad841e007a048c1271015003e09381c50496024409380ad035a003c144880b029601fc0b4414b84960b1418f8127038a0bcc141800f0512105c05681ad05a60a3c3c9832b07c6052c1ce873702ea0274127861302c606f44e881c1123a02e429f820682c70274287831519560d5405882b50695052e12582c5024e07141798283001e0a2420b80ad035a0b4c147879307c610d443e81770c2a039c39b83af040d02b60078289029605a42a2824b015a08420a5c1270e6e049c0e282f3080a003c14482110672049c0e28001003e0a3c166832d06fd02b619c8127038a007c048400f80ea049c0e2824b001e02460fe81fa801f049c0e2824b04220dac1f182930122093c00f81c30ed205bc0cb814f013a0eec8cf8551039a161c00780ad02d20bcc1758364815b093c0b7831f0dfe10640bb829506320ab410c80e1031902460568127038a0e8c20185870b56065c196825d01220bcc3b3865302d102b609381c50746084418f814b02c6143c04e83bb19561df40d680d1016202b425c82f3039e05a409682971142051c1964163824e071412581bd04620eec0d6414b824e07141d1824b04220c7c0b181bd0a6608c40b481ad013a467c37f841903a6052c14a84b882c708442878012815b049c0e287470159049e18e804f86ea08740fd8163072a06b4790828f009e05a488e807b02ee0dd414483250f26102416282fd0495013e1258375051203ac0d68127009e2474432843f0641049e18e8f21051d013e027911d00f5013e125831d009e08740fd404f809e0c74208846d035a1d1c09381bd0a1e468437f87cd079a0bec2174207881a0b5a100c73700020b7c4e88925111e1b2c2fa831f09e61c741888723018e1a940f78207094e0d3c144824f04f21da410042798666001c7da420786a2045a100c925111e247445685f5094e0d3c1258289049e05bc13c41ef8bea071401084a7069d058e1448163049507463b0820702ae3b920c4ce4d018a3eaa0a8c31d0f9a0dd40ff837102a208043b481ef05360ae40c482471e321bfc26881d083df03ac104837503fe05441008325074241fc15c41d183de012c10481d10e8e0d9c789821109be143c7824375863a103a1b8c80100950ace159843e86cb0e8c3b490b3098e08621b0c5150a22202a1a4c23906fd0c4628a851104210c3e0f58441061d09061d8824106210d0608e870f05d10cf61998e568643177c12743018bae14843bb82a6842f195c81b8216853f0a7c54242eb863205da0c7d0c1031d03761dd809d19561df40a1807f01ba02c41a542db9d920f1c08c42a98836002213cc3190431080e2fd85b5067902f60948a8d1506297c05e8a78826f0cbc7284129950e02a613c85170c321f2c5c282a91802080c61a83590642135c2098c49085a316462880c1094e306c09480a90d1204dc21280d916110aa613c8fe105520bac58442a9863e09e428b8cab0efa02c43168c3505520b6c0098349040630042ab80d485b709e418f862d186a0eec3e583008553011c13c420384f2145c8fa8279008e303c1798405170a0a4c1018bfd1891080e5438c590bf20f9c60089d10d960aa40608203124e0b6c0e08b090fd2303c0f483410746306c03f8c2686b707e406081c105490d5e20d873686a307e40bb42a993a21b2c06082a8869f030436584c4869316bc00f4057a29e174431d882f00ad0cf630c8bbe85970b2c543433b83f208d219bc45d0895063e22e818e866b11ec1e0433388f20f02198c47707810c4e2c983c0861311ac1e042cf88be0f020bfc61302fd06be2d581ae815f0c240574063876a018a082c6ff020900360068670851711d414541db80620b3a00fc41b003d025e067809681c70c4c07140db8c36036a0bfc1db02fd011600b8044865f11cc1e0407d840a0a04133807d03890cb62f885f9032d01ce0fc807285ef44a428f867a835f147c03881ae859729c40fc8ac0853f2afc0fc8a6e81f70a7c33782cb05ee215442988f901f61902194c1f1077d05160a28a7f03ee29a200ec01d002e03f2193c5230a950c8e20d803a863311241e04311882a133a055c0ab0b861d840ab82c7040e3b9216ec49d05ba0f02183c34f07810b4e3cc807484df10e41e042198ad2171c2b3407380e609bc0f340738436) (ReplayFast.packedGroup 6 0x4430d85ab0a3e0172012c51701d2447401c831f001a004401481ed004a083c078841901c2041c08180ef0e6e0af41a280630a82007c102821b05020d9c126406386221c740f28251018a078c0ba40298a2e03a488e8039063e018c39b80410c3616ac161915b0ee21dac0be818106be09a404680e30392150409f802880c7145c88e80e90e6e011618f809d0776053c0d1871b036d00e628b8311063e44b40228099007209f408e8133005e0c3201cc099008a0c44896831f007207c4113871b0ff6021c2a04039808a00e4040831100c6114a01cc0c3008a0c4428b83bf0072043422982910a821dac1af806f04d6021a086c467008100e603a912d00020c7c17486a501de03c401c8779068a16ac24985488187011418888511fd2030a04cc04506223b244178098808b0c4418f871d008a0434764882f0281011638e8311063e054c18f8111062244b4099831f0e4607c413e827b0452020c287867f0a2e0ac406580450e461c74188912d0a2e000418f813d0022161c074861b0652147c25c857f057644042be40458c0e41b40208045009617040cf413d862244b438e8517063e0094186813d02a7040c1e384db028302341cd413d862244b4012851701d20c7c16a87370b560102090c6110632086425386ec821316e411940e980e6084205cc31f0dfe106414a871f0559023e32487770f7901f60b481631ca501ce0398075063e01f4047841d01d204243c9800d065a07e439b80b904ce0934140820d030a06ea074c07d063e2424008408f811e09cc03e408f80fa0eec39b407d80ea1e64039807d0f9a23fc047407d80fa01d2047c2c70b7a07440a9808f01d10426094821b04ca094a05cc1f90502099c1268021094e05fa055c41b002101ce03a800d0156050440580110c361cdc03980a9841e0c7c1dd809d02e2089c0d1877d0e1e1c6c391816f0f8101ce054814100e61d1405587371016319c0848e931246249449387e5111e1fa40b9813d07760c7c2fc877d0236004c05c80b10b0e04843c8812d0d5e073411684b882e7027439b413d89e6143c0f7820c821301cc0a08c670212058414180a90e8a0044140821b0bf20fcc0ec87930f3a102c48e881f10e20db4098c29900410426054814100e61d14055873702e6202c18f85f90c362f4c37f82a708320a543b3833f1d26248c3f28109073a04f2084c3d50f16161c08486af06c2035a039c1410e6e02ac405831f002217e430d81f303f204c4131825900e6079c17982a517a61bfc1538419052a0eec04e813d848604f2039c80b041e01ca054c141101602a40fc8266828303ac05541318e8a04a2055c79900fa084430d84130f9a1efc8f080ab06221aec05082dd0ade035a03ec01100f900e615e800d065a04c40a0826705020c944058217063e027405c811b0c42143c01c407d857a0034196813100fa05060a081f9025105060a088a1067504c610281f9045504060808130818b389c0628ed282eb38740628e8082df0f247874169866a001c7224163818a3eca02fc05f089d052e2b6845282633e940628e4a824f3c0c0cd8e4a821f0eec00f4101859e0cc472140f98e6605b416e40ed9c760cc47ca40d3859e0cc472240cf9f960cc472a40c983be066472540c79cba03147de409f813e39441998e54813f066419a8fda8137026c72180071ca1026e19a80c51f5d02460488fc90662394a048c32f066a3932045c0a903ee07f45e4407f90760b92031c643060500e6133826f0419004603c8737042200040088039001a0b7c004835b0076018c04e83b5003e118408783030c3603b437b830480f31cdc10880390a8a01fc00f4011901600e439b8011016e151400f832b075e0d7425d850f0135004617f800d0072000439b8011082e0b7c0fc803b0bf20a94179837f04560ebc0b14039901600e410287370002084c0069021124e1fa403c804106060afc166871304ce03e432b40398072083c6338737075e0cac1ae84ab001a086c18f8417018e1bfc14a84bb011624744928927111e1fa4048809b863e0a5c124817b02610246633800d0002084c2fc83f30f2608340c181e9004207bc2f784250556099a045c001042613fc74989d10d92099c106824906ed003e000821305fe083425383470a36099c155800e80731cdc01c83af082e058a01cc73704360584255824d0c260ebc0068001042617e41f9879303b2083401080e7094e026c133814f00720fec21b87430716247440f88a9106e0a641558559084a13b201cc00d0002084c1f987370956093410d820d0042129c04d826702c2039c30983af18ce274448e82ab1152003e212831909d90036093873700720244007807b00c6003201cc1270e6e049c0e28091003e0034000800f00f60c0c30d86f70df603b40ee809d076a1182006c24b024e0714203809100020a3c18f800f00f60a241d181fd03f600e400681ad003e033c192861b02d20a1420c86ff054e0b9c3b382370702219c48f82ff061500360938091001a07141448177049607f40fd809d07460c7c007807b0116089c0d283bb02e205a40d382d104fe039c3918ea88073049c04881c5051205dc12581fd03f602741d1831f001e01ec01c81ad01160eec0b8816901ce3a8a01cc127038a092c203809100020a3c1f382890746108443f885d001e01ec3a383490072)))) (q (q (ReplayFast.packedGroup 6 0x1462858008808b18e400440418c6e002201dc62f001100d63158008804317fc004401f8bfa002200ed1790011006e18f82e302da046200cc6190011004e26c869100f10046004850d10c5003e77c80b31e01003624f830680170c7c02a827a801300441088001063e002400587cd001a21443998151048e1aec028400d801e00240088211001602fc00680750dfe0abc88e801b0506004c0ff80190411004e00685f903ee0bc47cd8234801f0844139800b8e6e0026006800f04220004039801100ea002418f82ff00ba086c1408013052e0114005820500764084159824c801708440008073063e003c00982970a460bfc022800b001201740108011050201d42938149049a0a1c0af876906320c4c10c88c5123e0e2c3a1843a8027084400782ff001201746338011050201cc03a81610506007400c8205029e004a00cc3f303b21e4c00c401d84220004039831f013a046408d801d006a01a403683bb003e010202ed1e10421003e10891e1001e004403a85f9042201cc004821b05020af4102840b064a2284810812d123a207c432843f049a186c2d5805d02be0e0c3b382a70262058202ec211013a073a007c00904220dec008828103b201741078161001e093430d80a8801f086c108802101ce1854342882510521f9c1dd800e80bb0024108837b041a0044140821b00ea000463389d1123a207c02e824d03aa1a1202ec21100ca01ca01dc5230a7100460088211063e103a004c41b00220d5c0048211013a000420d8073063e025c655877d0102032c0b880fd008201b400fc61b0cd90026108800900760d5c02e801f0422000406e405d8012106437f839b0ed6036c108807306ae16ac28f831f052a106c169809d00ca021c08280af04b601ac1a280f50baa0172043c21100021ae406b40658b56053c8cf403b86ae002401d806506ae0844039860100120b4c00f851f0b56011407a4065842200040398191013a0c7c0a785270d4a01943a982dd0e32071c177406587760844039814f0c0202dc18f836906c6329c19380268077106c00886ff08320844000807306ae0c7c32e80650e66007c087869d0eee053c39d82ed06c61822004c0750012021c1ab83bb042201cc0a780ab00250026006841b00760d6c0044013842202740008013039a0c542d584a8810f0844000835700ea01cc055841b063e0104186861b0b56021c0d781670ed61dc413b84cd019a034425c86c122b5021e20d82bd055214cc191408580020c7c07c8118810300043be80ef02860d1404e80ad012e172a03dc31d1e4101e60c7833680ef09bc019406f867a394a031c5af0b5603a2021c0d30311008e1089095223a01dc060802280672a0c0218aaf03162af4536821123ce00ca021ca8300862af40fc8a6c8087010c0258a6d03ee2a0a021c211008604ec569404394da08440218ab70aba2b541f68e9d124622f417081b50bb1010e19283a100862b5424b8a6c8087084409a85d9008629b2023c4990a0900e60d881a9033a391476d803f1dfd008e1b7802300722a7a011c0230bb2011c54e8a790422018c0da8a9280c717c4108807b03ee291c8f380b51521011e108802323ba1762011c2a1152a08440118a9123ce0892011c2110046291c03d8039153e408449188bd05c204ec54e4039842a0842011c2110046085454f40238752165c01182110866118c03d402384221d0c3a38471153d005e0118047002d008e00b850b0f96000418884f30072425421986e90ece018c2fd88c7040602ec2ec804b0b0e07dc0b28a6d14c629bc011812080c7142c000831100c607dc314804a80c729b41378a708073000400b850b009e080c01c404f828a012a01cc311002e142c0008025836609bc16540178422000628b8075002e145c01280010075005e28b80010a1e13cc00b820d13a2249444781ee802f005c28b803906b6003201cc0010a2e143c00440018072145c0318001004a0c7c279806f009d00e628b850f063e013c3e6803880df17dc08981e7022e129c3bf40638a2e143c18f804f0f9a08f401cc8ff006707dc02540178a2e0c7c37f8017048201e200bc6ff0832145c074802500660f341468455002e1c8c35a82ef0a821ef4180873b0e6e106437f87c10b9e03a4022854a802f143c18f8033051a0f3422a83db0a2e03a401280010622018c38e82430072005c22a841901b61c1c835806f077e02742d5830680df082c11786828073145c01983cd01d20c7c2878001004a106437f829508aa018c12180390e6e02740aa403980660f3428b831f0a1e000401284550072018e37f84190a820c3c3de40338dfe106401285170002143c18f82e700661f34217821f04be19240ae4033863e1bfc20c91ef194e00cc28b80e905ce009400080630e46097c12a87bd043e1cfc39d83dd0e6e0bb4200406388320c7c37f82e7048a145c01280010a1e018c3968541011d018e28b8025063e106437f829501d2329c8f780330a8e041c000803907361dac39b805d868a16ac0e7919f024a075a01cc0250a2e005e01d850f0a2e0804004400b802e002c01c4045863e106437f8295068a051c0a68039810a02e2014cf9901663e3a012c31f07ee145c39b851701d2145c04e831f004a1c3c01483110cfe035437f86f70082186c2d5851f0576191a014c0250a2e03a437f80450082) (ReplayFast.packedGroup 6 0x1e006800f000e0294011402d9daa3e548c782cf00ce00e2014cee303be3b9a010c0130042019c43b8001063e15343994021801a00ec0068013001201e401080290132012a014c0010192067413a8f8e804301e400080a5001a004c00480bf017202642ea80210096064c0ce802d010e00a485580c3076e0224062402d859e000400ac2751f29004e00b80130332077c7264013801200c47268e5700261a8434d869f0d3a38dc72f8e45019e13642af837d007d004e0188e571c9a0b3c72287fb006239341678e450ef200c472b80130e0a397c72680151c45004e0188e57009a39341678e45005a12f400981790e2204640194013802600c472682cf1c8a15bc148404d806239340698013003e0132018c3311f9e00340428013008604547ec87fb014a44b47a8906f0062003400481a10216016c0768159107209ac19c907904460012026c14b0081005626f80148027005c04840098012005c7834009801201442798331013615347184009801238c4028804f091a3bfc0098f1503b61c14788401380a601342598012809f02a40264009809a0024028404d80a21aec027804d065e015c785405180a23c341458e6e80a3013427980971e1a13cc0288e99025e3bfc247804480a303fc240404f89e6011402684f3009e025c2a6809a809f123c24c8eff1e1a04bc74c828b01fe39ba026ce31066200c40ed8f1100a201ac0268e3109e63c3416e8061009d01362468eff009a1c1478a4057801a13cc02b8097047e3c64033834304ea09847378ef7072e3bc425f8373156d015e279809a80a313cc022404f84ae3bc2023c09301bd001e00b800d235e001a01dc02b007500fe8cd913700bd008e23f918e802b011c0278023002e003400a8081015601ec2df8195022a03ac35c80510ec200fc0704051802e013c011800d008e00542df8081032a02ac08a80eb0d72055c64d8b31013e2eca027c08d001a01fc0254049802e023a023c05d002e01ca011c05d008a005e0008051001a00cc02780170046297a01fc74b0e8e335a01dc5bf003900be7e982cf1f7900ae0008072803700ac35d802f0622017418f873300d6006c05082dc805f0c4405080d68057009400ac02f00ba00640578015015601ec06e841301020c74188800d008a02ec0469163200610b406685d921ea055c0f58389156600ac0d580bc805f017400c8015015601ec0408311008a0264041806b21ea0c6c0f540158d760052012c00d00910056046831100ba1cd418f831d009e0036065802f001a02d400680150002176400b8a8506260c6402e8fb2802b00bc06a400d81460174065800d00c601ba006c0d900a200340658063003a1c8c00a8057037e400c012401580c6032c06c872300fa018c06580d9001a41c485b80d103a60eec0ad400d80c6036c0a780690a3e150c0658079001a0bdc17c82a2801b018c0658079001a02dc00a400d81b600740c3803f0019005603180db029e01a428f85430926032c03c845720d6022c06b801500e2014488084590ae900be0468047005e01d4032803a80eb018c03280b4805f018c03287fb008e01740218065005e01d403b4047805e019403a804700a201de00b80770251011e02e809d0396400c0178065011a011c14f409d80c600bc0e585d900ca03048018fab06320a7a017c09d00c60004032802f014e017402140cf9f863f641848e6281933eac0ef8fb8801f003c0c98086807300e47c740c59f820b3c7eb409f8272021a04bcf0703be3c32007c097001d026e0718efe812f077c1678efc8117022c0cc83351be1022e680833319fd021e07380c4810b0234025403b81ca0b72017c05d010900b60168101005a022c04d402d805a027c017803b1cba066401d8fea805f00b406480ce805b1a7c89690b70ef200b4074802f010e025c386872505d204641388127066238b40918e58810f021c72583351f8d03a6391802c810f0cc409b402f9c420cc4759402d805a00043fd80870d3e1de489680510e1e1c9c019834104de00bc553402d8ff6021c2a790b720de44b434f8045022a025c269847f1cba0cc47a78f031dbe0df401640e783be0b3c76c40c780020112045c03b018d022604487450115039601d80f680df01bc19a81991fbd01ce022807500e6029404a40e3859e3c1a070c0e103be0b3c7db40c5818a3b72070cfcd01663ea2062c0b31dad011e2128032800f001c02340a7863e039421481188093051402440a381c201e403180a700c640ac00e80c501460092062c0a300c601e428f80c503721252070c06301c2147c06281b9030d038681580a300c601e400e82cb04de029c0194037806e23a411d400781c20cbc0038fa281c30ccc02340dd8cfa411206dc51f0189036603180d580ba0112023c0471f4202cc7e24047859e077c7d64009808e0022068c2b700110336084800880af015c00440cb81b20022062d01f0011030e17a80088183088400440bfa002002205dc11f001102e60f08008812b025400440a7814e002205bc4cb001102d62648008815f0f6400440ad99420022052c0a5001102ae219800881531414004409986b2002204bc92b0011023e8fa8008811b2ff40044087918e0022040d095001101e630b800880eb16d400440738b660022035c5ad001101a62fd800880cb16e4004405d8f96002202ac7cf0011)) (q (ReplayFast.packedGroup 3 0xbc25e80fb001e3ac2004c2cf000e09b4794827501be002401b8eda8007000400380051f5602cc7e780150002001c0028003001a12cc015804b012606a406f8ee2800b00342b8803a800700047d580b31f9e00540008fab01663f3c13680050cea0c7c7b780031d1603fc75b8261083e016435e88f71ea1000e000831f1ede001c006829d21d220c43ff80730006078c0238ee2801f00040398007007a003405c80110096077c1678fb9001e06a404980df1db5003e063849904ea0022003c017000d00261678f8e800f0034003804b003e02fc04a40078042004c00680450012064c0ce802d04ea001c033919d0051) (q (ReplayFast.packedGroup 2 0x464058806d02f2001c16d86f9225a15ac13d827d02d6009c004800b0e5d00261a683530255001e002831f00023bbc08c400580ba000402180038002011400d800d0076001c002800100060b3c064800904c23d32004c0070ae6024c0028003059e0004064826d1e5202947e1831f1ed200340048fbf0e0a) (ReplayFast.packedGroup 1 0xc8001000601548018049002e010403486cd001a17541db80b9018603ca001c0250003006c00e8001000600d40564001800a0074000831f0236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33730 : (runProg 6 (evenMask 217) (s33730,get4 s33730 0) p33730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h64 h78 h79 h80 h84 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z787 16),(R Z4392 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1552 u78 78),(R Z5215 u79 79),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2360 109),Z6662,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3616,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1042,(R (R Z4774 u8 8) u79 79),Z1042,Z1042⟩,⟨Z1836,Z5527,Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z6983,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z382,Z3820,Z382,Z382⟩,⟨Z1230,(R Z4926 u79 79),Z1230,Z1230⟩,⟨(R (R Z2055 u8 8) u56 56),Z6006,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u127 Z2828 127),Z7371,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z547,(R Z4092 u103 103),Z547,Z547⟩,⟨Z1382,(R (R Z5064 u78 78) u79 79),Z1382,Z1382⟩,⟨Z2239,Z6370,Z2239,Z2239⟩,⟨(R u60 Z3066 60),(R Z7686 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z4526,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5245 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u16 Z2453 16),Z6743,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u84 Z186 84),Z3671,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1109,(R Z4816 u8 8),Z1109,Z1109⟩,⟨Z1869,Z5653,Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R Z7106 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1247 120),Z4968,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z2115 109),Z6078,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2882 120),Z7514,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z573,(R Z4144 u78 78),Z573,Z573⟩,⟨(R u60 Z1417 60),(R Z5102 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6438,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3183,Z7769,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z967 84),Z4702,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5270 u79 79),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2495 49),Z6850,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z1145,(R Z4852 u8 8),Z1145,Z1145⟩,⟨Z1940,Z5733,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R Z7169 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,(R Z3996 u8 8),Z478,Z478⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2181,Z6150,Z2181,Z2181⟩,⟨(R Z2942 u125 125),Z7571,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z600,(R Z4182 u78 78),Z600,Z600⟩,⟨(R u29 Z1469 29),(R Z5133 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u124 124),Z6510,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7795 u64 64),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1025 84),(R (R Z4753 u8 8) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u34 Z1820 34),Z5422,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2521 113),(R Z6882 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3760,Z300,Z300⟩,⟨Z1191,(R Z4906 u78 78),Z1191,Z1191⟩,⟨Z1989,Z5879,Z1989,Z1989⟩,⟨(R u120 Z2776 120),Z7269,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z513,(R Z4050 u78 78),Z513,Z513⟩,⟨Z1355,Z5024,Z1355,Z1355⟩,⟨Z2210,Z6218,Z2210,Z2210⟩,⟨(R Z2995 u124 124),(R Z7642 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5159 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6606,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,Z7825,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3410,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u16 Z796 16),(R Z4440 u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),(R Z5223 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z6678,Z2382,Z2382⟩⟩,⟨⟨Z174,Z3632,Z174,Z174⟩,⟨(R u93 Z1077 93),(R (R Z4778 u8 8) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5542,Z1850,Z1850⟩,⟨(R u49 Z2577 49),(R Z7008 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z389,Z3830,Z389,Z389⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z4930 u79 79),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2069,Z6022,Z2069,Z2069⟩,⟨(R u120 Z2869 120),Z7381,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z561 u79 79),Z4102,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1396,(R (R Z5068 u78 78) u79 79),Z1396,Z1396⟩,⟨Z2243,Z6382,Z2243,Z2243⟩,⟨(R (R u60 Z3073 60) u64 64),Z7699,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨(R u84 Z921 84),Z4536,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1654,(R Z5252 u79 79),Z1654,Z1654⟩,⟨Z2472,Z6757,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1118,(R Z4820 u8 8),Z1118,Z1118⟩,⟨(R u45 Z1886 45),Z5693,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),Z7120,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1266 29),Z4974,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u120 Z2886 120),(R Z7538 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4150 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u60 Z1429 60),(R Z5109 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2270,Z6458,Z2270,Z2270⟩,⟨Z3202,Z7773,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3536,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z979,(R Z4737 u8 8),Z979,Z979⟩,⟨Z1770,(R Z5278 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6857,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3721,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1152,(R (R Z4860 u8 8) u103 103),Z1152,Z1152⟩,⟨(R Z1971 u98 98),Z5745,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2734,Z7207,Z2734,Z2734⟩⟩,⟨⟨Z495,(R Z4006 u8 8),Z495,Z495⟩,⟨Z1329,Z5005,Z1329,Z1329⟩,⟨(R Z2186 u98 98),(R Z6166 u64 64),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z2961 60),Z7598,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z607,(R Z4202 u79 79),Z607,Z607⟩,⟨(R u93 Z1484 93),(R Z5141 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R Z6531 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3294 127),(R Z7802 u64 64),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1029 84),(R (R Z4757 u8 8) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z5454,Z1824,Z1824⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6900 u64 64),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3765,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1197,(R Z4910 u78 78),Z1197,Z1197⟩,⟨Z1996,Z5939,Z1996,Z1996⟩,⟨Z2787,Z7284,Z2787,Z2787⟩⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,⟨Z1359,Z5036,Z1359,Z1359⟩,⟨Z2214,Z6246,Z2214,Z2214⟩,⟨(R u60 Z3009 60),(R Z7659 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z696,Z4334,Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5166 u78 78) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6622,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z7835,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5229 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R Z6686 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z178,Z3639,Z178,Z178⟩,⟨Z1091,(R Z4800 u8 8),Z1091,Z1091⟩,⟨Z1854,Z5598,Z1854,Z1854⟩,⟨(R u49 Z2587 49),Z7028,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3859,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1239 84),Z4955,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u120 Z2073 120),Z6038,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2873 120),(R Z7391 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z565,(R (R Z4124 u78 78) u79 79),Z565,Z565⟩,⟨Z1407,(R Z5091 u78 78),Z1407,Z1407⟩,⟨Z2249,(R Z6398 u64 64),Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),Z7705,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3491,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨(R Z1658 u80 80),(R Z5259 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2482,(R Z6778 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R Z4831 u8 8),Z1127,Z1127⟩,⟨(R Z1920 u103 103),Z5711,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7144 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z465,(R (R Z3977 u8 8) u78 78),Z465,Z465⟩,⟨(R u93 Z1292 93),(R Z4983 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u34 Z2150 34),Z6114,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u120 Z2890 120),Z7542,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4158 u78 78) u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1444 84),(R Z5118 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2277,Z6474,Z2277,Z2277⟩,⟨(R Z3208 u125 125),Z7778,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1017 84),(R Z4741 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1800,(R (R Z5285 u79 79) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z286,Z3735,Z286,Z286⟩,⟨Z1160,(R (R Z4868 u8 8) u103 103),Z1160,Z1160⟩,⟨(R Z1975 u98 98),Z5774,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2763 120),(R Z7237 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z505,(R Z4013 u8 8),Z505,Z505⟩,⟨Z1342,Z5012,Z1342,Z1342⟩,⟨Z2193,Z6182,Z2193,Z2193⟩,⟨Z2979,(R Z7611 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z614 u80 80),(R Z4216 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5148 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3304 120),Z7810,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1033 84),(R (R Z4761 u8 8) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,Z5466,Z1828,Z1828⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6951,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z332,Z3795,Z332,Z332⟩,⟨Z1201,(R Z4914 u78 78),Z1201,Z1201⟩,⟨Z2003,Z5966,Z2003,Z2003⟩,⟨(R Z2810 u56 56),(R Z7331 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z532,Z4070,Z532,Z532⟩,⟨Z1368,Z5045,Z1368,Z1368⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u127 Z3042 127),Z7667,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z741,Z4350,Z741,Z741⟩,⟨(R u29 Z1509 29),(R Z5173 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6630,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,(R Z7847 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5238 u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6706 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z182,Z3645,Z182,Z182⟩,⟨Z1101,(R Z4804 u8 8),Z1101,Z1101⟩,⟨Z1864,Z5620,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7067 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3866,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1243 120),Z4959,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2078 u103 103),Z6058,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2877 120),(R Z7397 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z569,(R Z4136 u78 78),Z569,Z569⟩,⟨Z1411,(R Z5095 u78 78),Z1411,Z1411⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨Z3158,(R Z7722 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3500,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z957 u20 20),Z4602,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u34 Z1723 34),(R Z5263 u79 79),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2486 u80 80),(R Z6828 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z247,Z3707,Z247,Z247⟩,⟨Z1141,(R (R Z4841 u8 8) u103 103),Z1141,Z1141⟩,⟨(R u34 Z1931 34),Z5720,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7152,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z472,(R (R Z3984 u8 8) u79 79),Z472,Z472⟩,⟨Z1307,Z4989,Z1307,Z1307⟩,⟨Z2159,Z6134,Z2159,Z2159⟩,⟨Z2916,Z7546,Z2916,Z2916⟩⟩,⟨⟨Z593,(R Z4166 u78 78),Z593,Z593⟩,⟨Z1451,(R Z5122 u78 78),Z1451,Z1451⟩,⟨Z2286,(R Z6490 u64 64),Z2286,Z2286⟩,⟨(R u127 Z3245 127),(R Z7786 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1021 84),(R Z4745 u8 8),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1815,(R Z5296 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6874,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3741,Z296,Z296⟩,⟨Z1172,(R Z4887 u8 8),Z1172,Z1172⟩,⟨Z1983,Z5838,Z1983,Z1983⟩,⟨(R u120 Z2772 120),Z7259,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z509,(R Z4024 u8 8),Z509,Z509⟩,⟨Z1351,Z5019,Z1351,Z1351⟩,⟨Z2204,Z6202,Z2204,Z2204⟩,⟨Z2991,Z7625,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4236 u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5152 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R Z7817 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3596,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1037 84),(R (R Z4769 u8 8) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 Z1832 34),Z5479,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2550 113),Z6966,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3811,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4922 u79 79),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2035,Z5986,Z2035,Z2035⟩,⟨(R u120 Z2817 120),Z7362,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z537,Z4080,Z537,Z537⟩,⟨Z1376,(R (R Z5060 u78 78) u79 79),Z1376,Z1376⟩,⟨Z2235,Z6354,Z2235,Z2235⟩,⟨(R u60 Z3054 60),(R Z7677 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4384,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1530 93),(R Z5185 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R Z6650 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z789 16),Z4416,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1554 29),(R Z5217 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z6666,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3618,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4775 u8 8) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z5532,Z1837,Z1837⟩,⟨(R Z2574 u98 98),Z7001,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z383,Z3821,Z383,Z383⟩,⟨(R u120 Z1231 120),(R Z4927 u79 79),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6010,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u127 Z2831 127),Z7372,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z548,Z4094,Z548,Z548⟩,⟨Z1383,(R (R (R Z5065 u78 78) u79 79) u103 103),Z1383,Z1383⟩,⟨Z2240,Z6371,Z2240,Z2240⟩,⟨(R u60 Z3067 60),(R Z7687 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u20 20),Z4528,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,(R Z5247 u79 79),Z1645,Z1645⟩,⟨(R Z2456 u64 64),(R Z6747 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u84 Z187 84),Z3672,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1111,(R Z4817 u8 8),Z1111,Z1111⟩,⟨(R Z1870 u98 98),Z5658,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2612 113),Z7107,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1254,Z4970,Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6082,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2883 120),Z7531,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z574,(R Z4145 u78 78),Z574,Z574⟩,⟨(R u60 Z1420 60),(R Z5103 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2261 60),Z6442,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3195,Z7770,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),(R (R Z4733 u8 8) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5271 u79 79),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6851,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3716,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1147,(R Z4853 u8 8),Z1147,Z1147⟩,⟨(R u34 Z1943 34),Z5736,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2719 113),(R Z7171 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z481,(R Z3998 u8 8),Z481,Z481⟩,⟨Z1322,Z5002,Z1322,Z1322⟩,⟨(R Z2183 u98 98),Z6154,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2946,Z7575,Z2946,Z2946⟩⟩,⟨⟨Z601,(R Z4184 u78 78),Z601,Z601⟩,⟨(R u29 Z1470 29),(R Z5138 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2294 u124 124),Z6514,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7796 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1026 84),(R (R Z4754 u8 8) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u34 Z1821 34),Z5424,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2522,(R Z6883 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z314,Z3762,Z314,Z314⟩,⟨Z1193,(R Z4907 u78 78),Z1193,Z1193⟩,⟨Z1990,Z5899,Z1990,Z1990⟩,⟨Z2778,(R Z7271 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z518,(R Z4052 u78 78),Z518,Z518⟩,⟨Z1356,Z5027,Z1356,Z1356⟩,⟨Z2211,(R Z6230 u64 64),Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z7652,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4322,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),(R Z5160 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6610,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3328,(R Z7826 u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4442,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5224 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3633,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),(R (R Z4779 u8 8) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R Z5543 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2578 49),(R Z7015 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z391,Z3833,Z391,Z391⟩,⟨(R u120 Z1236 120),(R Z4931 u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2070 120),(R Z6026 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2870 120),(R Z7382 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,⟨Z1401,(R (R Z5071 u78 78) u79 79),Z1401,Z1401⟩,⟨(R u60 Z2245 60),Z6386,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7702,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),Z4546,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1655 u80 80),(R Z5253 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z6772,Z2473,Z2473⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1119,(R Z4821 u8 8),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z7127 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨(R u93 Z1281 93),Z4980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u34 Z2138 34),(R Z6098 u64 64),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u120 Z2887 120),Z7539,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4152 u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1434 u20 20),(R Z5110 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2272,Z6462,Z2272,Z2272⟩,⟨(R Z3205 u125 125),(R Z7775 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z88,Z88⟩,⟨Z980,(R Z4738 u8 8),Z980,Z980⟩,⟨(R Z1788 u33 33),(R Z5279 u79 79),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2509 113),Z6858,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z3722,Z276,Z276⟩,⟨Z1154,(R Z4861 u8 8),Z1154,Z1154⟩,⟨(R Z1972 u98 98),(R Z5753 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2754,Z7212,Z2754,Z2754⟩⟩,⟨⟨Z499,(R Z4008 u8 8),Z499,Z499⟩,⟨Z1330,Z5006,Z1330,Z1330⟩,⟨(R Z2187 u98 98),(R Z6167 u64 64),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z2962 60),Z7599,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z611,(R Z4210 u79 79),Z611,Z611⟩,⟨(R u93 Z1485 93),(R Z5142 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),Z6570,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7803,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1030 84),(R (R Z4758 u8 8) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,Z5455,Z1825,Z1825⟩,⟨(R u49 Z2526 49),Z6908,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3767,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1198,(R Z4911 u78 78),Z1198,Z1198⟩,⟨Z1998,Z5954,Z1998,Z1998⟩,⟨Z2803,Z7285,Z2803,Z2803⟩⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨Z2217,Z6258,Z2217,Z2217⟩,⟨(R u127 Z3037 127),Z7660,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u16 Z729 16),Z4336,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1506 29),(R (R Z5167 u78 78) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R Z6625 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,(R Z7836 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5230 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2395 45),Z6690,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,(R Z4801 u8 8),Z1095,Z1095⟩,⟨Z1861,Z5603,Z1861,Z1861⟩,⟨(R u49 Z2588 49),Z7029,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z4956,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2074,Z6046,Z2074,Z2074⟩,⟨(R u120 Z2874 120),Z7392,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4130 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1408,(R Z5092 u78 78),Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6402,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7709,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,(R Z4560 u103 103),Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5260 u79 79) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z6798,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R Z4836 u8 8),Z1133,Z1133⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u120 Z2660 120),Z7147,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z466,(R (R Z3978 u8 8) u78 78),Z466,Z466⟩,⟨(R u93 Z1293 93),Z4984,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u34 Z2151 34),Z6118,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u120 Z2891 120),Z7543,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4160 u78 78) u103 103),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1445,(R (R Z5119 u78 78) u103 103),Z1445,Z1445⟩,⟨Z2279,Z6478,Z2279,Z2279⟩,⟨(R Z3209 u125 125),(R Z7781 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1018 84),(R Z4742 u8 8),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1812 u103 103),(R (R Z5287 u79 79) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6868 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z289,Z3737,Z289,Z289⟩,⟨Z1165,(R Z4869 u8 8),Z1165,Z1165⟩,⟨(R Z1976 u98 98),Z5777,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 Z2764 120),Z7239,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4014 u8 8),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1347,Z5014,Z1347,Z1347⟩,⟨Z2196,Z6186,Z2196,Z2196⟩,⟨Z2982,Z7612,Z2982,Z2982⟩⟩,⟨⟨(R Z616 u80 80),(R Z4220 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5149 u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3305 120),(R Z7811 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1034 84),(R (R Z4762 u8 8) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 Z1829 34),(R Z5473 u103 103),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 Z2531 49),Z6956,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3799,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1203,(R Z4915 u78 78),Z1203,Z1203⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7342 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z533,Z4072,Z533,Z533⟩,⟨Z1369,Z5049,Z1369,Z1369⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨(R u127 Z3043 127),Z7669,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z742,Z4352,Z742,Z742⟩,⟨(R u29 Z1510 29),(R Z5176 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6634,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3355,(R Z7848 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4520,Z883,Z883⟩,⟨Z1606,(R Z5240 u79 79),Z1606,Z1606⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6710 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3647,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1102,(R (R Z4805 u8 8) u103 103),Z1102,Z1102⟩,⟨(R Z1866 u98 98),(R Z5625 u103 103),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2602 113),Z7082,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3868,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1244 84),Z4960,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2084 45),Z6066,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2878 120),Z7493,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4138 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1412,(R Z5096 u78 78),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6426,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3180 u64 64),Z7725,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3501,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z958 u20 20),Z4604,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u34 Z1725 34),(R Z5266 u79 79),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R Z2487 u80 80),(R Z6838 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z255,Z3708,Z255,Z255⟩,⟨Z1142,(R Z4849 u8 8),Z1142,Z1142⟩,⟨(R u34 Z1935 34),Z5723,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7154,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z475,(R Z3990 u8 8),Z475,Z475⟩,⟨Z1309,Z4991,Z1309,Z1309⟩,⟨Z2166,Z6138,Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R Z7551 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R Z4168 u78 78),Z594,Z594⟩,⟨(R u84 Z1453 84),(R Z5125 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2289 u124 124),(R Z6491 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7789,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1022 84),(R Z4746 u8 8),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1817 u103 103),(R Z5298 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z6876,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3756,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1180,(R Z4889 u8 8),Z1180,Z1180⟩,⟨Z1984,Z5841,Z1984,Z1984⟩,⟨(R u120 Z2773 120),(R Z7264 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4030 u8 8),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1352,(R Z5021 u103 103),Z1352,Z1352⟩,⟨Z2205,Z6206,Z2205,Z2205⟩,⟨Z2992,(R Z7629 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4246 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5155 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3318,Z7818,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3613,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1038 84),(R (R Z4770 u8 8) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u34 Z1833 34),Z5497,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2552 113),(R Z6970 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3813,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4923 u79 79),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2041,Z5994,Z2041,Z2041⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7363,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z541,Z4082,Z541,Z541⟩,⟨Z1377,(R (R Z5061 u78 78) u79 79),Z1377,Z1377⟩,⟨Z2236,Z6358,Z2236,Z2236⟩,⟨(R u60 Z3060 60),Z7679,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4386,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1531 93),(R Z5211 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z6651 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z790 16),Z4426,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1555 29),(R Z5220 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z6670 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z172,Z3619,Z172,Z172⟩,⟨(R u93 Z1070 93),(R (R (R Z4776 u8 8) u79 79) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨Z2575,Z7002,Z2575,Z2575⟩⟩,⟨⟨Z385,Z3823,Z385,Z385⟩,⟨(R u84 Z1232 84),(R Z4928 u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2067,Z6014,Z2067,Z2067⟩,⟨(R u120 Z2867 120),Z7374,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4096,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1394,(R (R Z5066 u78 78) u79 79),Z1394,Z1394⟩,⟨Z2241,Z6374,Z2241,Z2241⟩,⟨(R u60 Z3068 60),Z7697,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3464,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z4530,Z908,Z908⟩,⟨Z1650,(R Z5248 u79 79),Z1650,Z1650⟩,⟨Z2466,Z6748,Z2466,Z2466⟩⟩,⟨⟨Z189,Z3675,Z189,Z189⟩,⟨Z1114,(R (R Z4818 u8 8) u103 103),Z1114,Z1114⟩,⟨Z1871,Z5661,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z7111,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3877,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u29 Z1255 29),(R Z4971 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6086,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2884 120),Z7532,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z575,(R Z4146 u78 78),Z575,Z575⟩,⟨(R u60 Z1423 60),(R Z5104 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2262 60),(R Z6446 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3196,Z7771,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z969 84),(R (R Z4734 u8 8) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5272 u79 79),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2506 113),(R Z6855 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1148,(R Z4854 u8 8),Z1148,Z1148⟩,⟨Z1948,Z5738,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z7181,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,(R Z4000 u8 8),Z488,Z488⟩,⟨Z1323,Z5003,Z1323,Z1323⟩,⟨(R Z2184 u98 98),Z6158,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z2958 60),(R Z7577 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z605,(R Z4194 u79 79),Z605,Z605⟩,⟨(R u29 Z1477 29),(R Z5139 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6518,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7797,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1027 84),(R (R Z4755 u8 8) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u34 Z1822 34),Z5434,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2523 49),Z6892,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z316,Z3763,Z316,Z316⟩,⟨Z1195,(R Z4908 u78 78),Z1195,Z1195⟩,⟨Z1994,Z5931,Z1994,Z1994⟩,⟨Z2779,Z7275,Z2779,Z2779⟩⟩,⟨⟨Z519,(R Z4054 u79 79),Z519,Z519⟩,⟨Z1357,(R Z5029 u103 103),Z1357,Z1357⟩,⟨Z2212,Z6238,Z2212,Z2212⟩,⟨(R Z2998 u124 124),Z7653,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z683 16),Z4328,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1503 29),(R Z5163 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6614,Z2329,Z2329⟩,⟨Z3333,(R Z7829 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4450,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1567 29),(R (R Z5227 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z6682,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z176,Z3635,Z176,Z176⟩,⟨(R u93 Z1083 93),(R (R Z4782 u8 8) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5588,Z1852,Z1852⟩,⟨(R u49 Z2579 49),Z7016,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R u120 Z1237 120),(R Z4932 u79 79),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2071,Z6030,Z2071,Z2071⟩,⟨(R u120 Z2871 120),(R Z7387 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4114,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1404,(R Z5089 u78 78),Z1404,Z1404⟩,⟨Z2246,Z6390,Z2246,Z2246⟩,⟨(R (R u60 Z3075 60) u64 64),Z7703,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z923 84),Z4548,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1656 u80 80),(R Z5256 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2475,Z6774,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z207 1),Z3684,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1120,(R Z4828 u8 8),Z1120,Z1120⟩,⟨(R u109 Z1906 109),(R Z5709 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z7138,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,(R Z3974 u8 8),Z459,Z459⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u34 Z2145 34),Z6102,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u120 Z2888 120),Z7540,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z579,(R Z4154 u78 78),Z579,Z579⟩,⟨Z1440,(R Z5116 u78 78),Z1440,Z1440⟩,⟨Z2273,Z6466,Z2273,Z2273⟩,⟨(R Z3206 u125 125),Z7776,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z988,(R Z4739 u8 8),Z988,Z988⟩,⟨(R Z1789 u33 33),(R Z5280 u79 79),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2510 113),(R Z6862 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,Z3724,Z277,Z277⟩,⟨Z1155,(R Z4862 u8 8),Z1155,Z1155⟩,⟨(R Z1973 u98 98),Z5754,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2757 u56 56),(R Z7214 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z500,(R Z4010 u8 8),Z500,Z500⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨(R Z2188 u98 98),Z6170,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2965,(R Z7604 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R Z612 u80 80),(R Z4212 u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5143 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z6571,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7805,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1031 84),(R (R Z4759 u8 8) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6914,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3793,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1199,(R Z4912 u78 78),Z1199,Z1199⟩,⟨Z1999,Z5958,Z1999,Z1999⟩,⟨Z2806,(R Z7291 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z529,Z4066,Z529,Z529⟩,⟨Z1363,Z5040,Z1363,Z1363⟩,⟨Z2220,Z6262,Z2220,Z2220⟩,⟨(R u127 Z3038 127),Z7664,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4338 u103 103),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1507 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R Z6626 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z7844,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5236 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),Z6694,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z180,Z3642,Z180,Z180⟩,⟨Z1096,(R Z4802 u8 8),Z1096,Z1096⟩,⟨Z1862,Z5608,Z1862,Z1862⟩,⟨(R u49 Z2589 49),(R Z7030 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z402,Z3861,Z402,Z402⟩,⟨Z1241,Z4957,Z1241,Z1241⟩,⟨(R u120 Z2075 120),Z6050,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2875 120),(R Z7394 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z567,(R Z4132 u78 78),Z567,Z567⟩,⟨Z1409,(R Z5093 u78 78),Z1409,Z1409⟩,⟨Z2251,Z6414,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7711 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3496,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z934,(R Z4590 u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5261 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6805 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,(R Z4839 u8 8),Z1138,Z1138⟩,⟨(R u34 Z1925 34),Z5715,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7149,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z469,(R (R Z3980 u8 8) u78 78),Z469,Z469⟩,⟨(R u93 Z1299 93),Z4985,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u34 Z2154 34),Z6122,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u120 Z2892 120),Z7544,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4162 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1447 84),(R Z5120 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2281,Z6482,Z2281,Z2281⟩,⟨(R u127 Z3242 127),Z7782,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),(R (R Z4743 u8 8) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1813 u103 103),(R Z5292 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z6869,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1167,(R Z4874 u8 8),Z1167,Z1167⟩,⟨Z1978,Z5805,Z1978,Z1978⟩,⟨Z2769,(R Z7247 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z507 u78 78),(R Z4016 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1348,Z5015,Z1348,Z1348⟩,⟨Z2197,Z6190,Z2197,Z2197⟩,⟨Z2989,Z7614,Z2989,Z2989⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4224 u79 79) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5150 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,(R Z7814 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z139,Z139⟩,⟨(R u84 Z1035 84),(R (R Z4763 u8 8) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1830 34),Z5474,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6958 u64 64),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3800,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4916 u78 78),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2031,Z5978,Z2031,Z2031⟩,⟨(R (R Z2812 u56 56) u63 63),Z7351,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z534,Z4074,Z534,Z534⟩,⟨Z1370,(R (R Z5058 u78 78) u79 79),Z1370,Z1370⟩,⟨Z2229,Z6278,Z2229,Z2229⟩,⟨(R u127 Z3044 127),(R Z7672 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z750,Z4362,Z750,Z750⟩,⟨(R u93 Z1527 93),(R Z5178 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6638,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,(R Z7850 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,(R Z4522 u103 103),Z900,Z900⟩,⟨(R u16 Z1620 16),(R Z5241 u79 79),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2435,Z6720,Z2435,Z2435⟩⟩,⟨⟨(R u84 Z184 84),Z3649,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1107,(R Z4806 u8 8),Z1107,Z1107⟩,⟨(R Z1867 u98 98),Z5633,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2603 113),Z7087,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨(R u120 (R u84 Z1245 84) 120),Z4961,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u45 Z2089 45),Z6070,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2880 120),Z7504,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4140 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1413,(R Z5097 u78 78),Z1413,Z1413⟩,⟨(R u60 Z2256 60),Z6430,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3181 u64 64),Z7730,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R Z4644 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u34 Z1729 34),(R Z5268 u79 79),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u49 Z2490 49),Z6848,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z257,Z3710,Z257,Z257⟩,⟨Z1143,(R Z4850 u8 8),Z1143,Z1143⟩,⟨(R u34 Z1936 34),(R Z5727 u103 103),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2682 49),(R Z7162 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,(R Z3992 u8 8),Z476,Z476⟩,⟨Z1310,Z4992,Z1310,Z1310⟩,⟨Z2175,Z6142,Z2175,Z2175⟩,⟨(R u113 Z2927 113),Z7559,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z595,(R Z4170 u78 78),Z595,Z595⟩,⟨(R u84 Z1456 84),(R Z5127 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2291 u124 124),Z6498,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7790 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1023 84),(R Z4749 u8 8),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1818,(R Z5301 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z6877 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3758,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1184,(R Z4896 u8 8),Z1184,Z1184⟩,⟨Z1985,Z5845,Z1985,Z1985⟩,⟨(R u120 Z2774 120),Z7266,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4042 u8 8),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1353,Z5022,Z1353,Z1353⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R Z2993 u124 124),(R Z7631 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4314,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5157 u78 78) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),(R Z6599 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3319,Z7819,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3614,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1040 84),(R (R Z4771 u8 8) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u34 Z1834 34),(R Z5524 u103 103),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2553 113),Z6979,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3816,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1228 84),(R Z4924 u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2051 u56 56),Z5998,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2820 120),Z7364,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z542,Z4084,Z542,Z542⟩,⟨Z1380,(R (R Z5062 u78 78) u79 79),Z1380,Z1380⟩,⟨Z2237,Z6366,Z2237,Z2237⟩,⟨(R u60 Z3061 60),Z7680,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z783 16),Z4388,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1533 93),(R Z5212 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6654,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z793 16),Z4432,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1556 29),(R Z5222 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2381 u78 78),Z6674,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u84 Z173 84),Z3620,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1076 93),(R (R Z4777 u8 8) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5540,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z7003,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,⟨(R u84 Z1233 84),(R (R Z4929 u79 79) u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u120 Z2068 120),Z6018,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2868 120),(R Z7376 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4098,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1395,(R (R Z5067 u78 78) u79 79),Z1395,Z1395⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z7698,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z920 84),Z4534,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1653 u80 80),(R Z5251 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2469,Z6753,Z2469,Z2469⟩⟩,⟨⟨Z194,Z3677,Z194,Z194⟩,⟨Z1116,(R Z4819 u8 8),Z1116,Z1116⟩,⟨(R u45 Z1873 45),Z5667,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2614 113),(R Z7117 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,⟨(R u29 Z1260 29),Z4972,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z6090,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2885 120),Z7533,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4148 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1426 60),(R Z5105 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2269,Z6450,Z2269,Z2269⟩,⟨Z3197,Z7772,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),(R Z4736 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,(R Z5275 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6856,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3719,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1149,(R Z4859 u8 8),Z1149,Z1149⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R Z2731 u125 125),Z7185,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z489,(R Z4004 u8 8),Z489,Z489⟩,⟨Z1327,(R Z5004 u103 103),Z1327,Z1327⟩,⟨Z2185,Z6162,Z2185,Z2185⟩,⟨(R u60 Z2959 60),Z7597,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z606,(R Z4196 u79 79),Z606,Z606⟩,⟨(R u29 Z1483 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z6530 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u127 Z3293 127),Z7798,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1028 84),(R (R Z4756 u8 8) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1823,Z5445,Z1823,Z1823⟩,⟨(R u49 Z2524 49),Z6896,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z320,Z3764,Z320,Z320⟩,⟨Z1196,(R Z4909 u78 78),Z1196,Z1196⟩,⟨Z1995,Z5935,Z1995,Z1995⟩,⟨Z2785,(R Z7282 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z522,(R Z4056 u79 79),Z522,Z522⟩,⟨Z1358,(R Z5031 u103 103),Z1358,Z1358⟩,⟨Z2213,Z6242,Z2213,Z2213⟩,⟨Z2999,Z7654,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z684 16),Z4332,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1504 29),(R (R Z5165 u78 78) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6618,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7831 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5228 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z6683,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3637,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1088 93),(R Z4799 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1853,Z5593,Z1853,Z1853⟩,⟨(R u49 Z2586 49),(R Z7026 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z398,Z3858,Z398,Z398⟩,⟨(R u84 Z1238 84),(R Z4935 u79 79),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u120 Z2072 120),Z6034,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2872 120),Z7390,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4122 u78 78) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1406,(R Z5090 u78 78),Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6394,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7704 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z924 84),Z4553,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1657 u80 80),(R Z5258 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2478,Z6776,Z2478,Z2478⟩⟩,⟨⟨Z218,Z3686,Z218,Z218⟩,⟨Z1121,(R Z4829 u8 8),Z1121,Z1121⟩,⟨(R u109 Z1917 109),Z5710,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z7139,Z2628,Z2628⟩⟩,⟨⟨Z462,(R Z3976 u8 8),Z462,Z462⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u34 Z2147 34),Z6106,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u120 Z2889 120),Z7541,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z580,(R Z4156 u78 78),Z580,Z580⟩,⟨Z1442,(R Z5117 u78 78),Z1442,Z1442⟩,⟨Z2275,Z6470,Z2275,Z2275⟩,⟨(R Z3207 u125 125),Z7777,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1016 84),(R Z4740 u8 8),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1791 u33 33),(R Z5283 u79 79),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3733,Z285,Z285⟩,⟨Z1158,(R Z4866 u8 8),Z1158,Z1158⟩,⟨Z1974,Z5769,Z1974,Z1974⟩,⟨(R u120 Z2762 120),Z7235,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z501,(R Z4012 u8 8),Z501,Z501⟩,⟨Z1337,Z5010,Z1337,Z1337⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨Z2978,Z7607,Z2978,Z2978⟩⟩,⟨⟨(R Z613 u80 80),(R Z4214 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5146 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6574,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 Z3300 127),(R Z7807 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1032 84),(R (R (R Z4760 u8 8) u78 78) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1827,Z5464,Z1827,Z1827⟩,⟨(R u49 Z2529 49),(R Z6931 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3794,Z329,Z329⟩,⟨Z1200,(R (R Z4913 u78 78) u103 103),Z1200,Z1200⟩,⟨Z2001,Z5962,Z2001,Z2001⟩,⟨(R (R Z2809 u56 56) u63 63),Z7312,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,⟨Z1366,Z5042,Z1366,Z1366⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨Z3041,(R Z7666 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z733 16),(R Z4340 u103 103),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u29 Z1508 29),(R Z5172 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R Z6627 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7846,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5237 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2409 109),(R Z6698 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3644,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1098,(R Z4803 u8 8),Z1098,Z1098⟩,⟨Z1863,Z5610,Z1863,Z1863⟩,⟨(R u49 Z2590 49),(R Z7035 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3864,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u120 Z1242 120),(R Z4958 u103 103),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2076 120),Z6054,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2876 120),Z7395,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z568,(R Z4134 u78 78),Z568,Z568⟩,⟨Z1410,(R (R Z5094 u78 78) u103 103),Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6418,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7715,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z4592 u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5262 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),(R Z6817 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3691,Z244,Z244⟩,⟨Z1140,(R Z4840 u8 8),Z1140,Z1140⟩,⟨Z1928,Z5718,Z1928,Z1928⟩,⟨(R u120 Z2666 120),(R Z7151 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z471,(R (R Z3982 u8 8) u79 79),Z471,Z471⟩,⟨Z1304,Z4986,Z1304,Z1304⟩,⟨(R u34 Z2156 34),Z6126,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2893,(R Z7545 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z585,(R Z4164 u78 78),Z585,Z585⟩,⟨(R u84 Z1450 84),(R Z5121 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2283,Z6486,Z2283,Z2283⟩,⟨(R u127 Z3243 127),Z7784,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),(R Z4744 u8 8),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1814 u103 103),(R Z5293 u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1169,(R (R Z4877 u8 8) u103 103),Z1169,Z1169⟩,⟨Z1980,(R Z5821 u103 103),Z1980,Z1980⟩,⟨(R u120 Z2771 120),Z7257,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4020 u8 8) u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1349,Z5016,Z1349,Z1349⟩,⟨Z2198,Z6198,Z2198,Z2198⟩,⟨Z2990,(R Z7617 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z618,(R Z4234 u79 79),Z618,Z618⟩,⟨(R u93 Z1493 93),(R Z5151 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6590,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3310 120),(R Z7816 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R u84 Z1036 84),(R (R Z4766 u8 8) u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1831 34),Z5476,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2549 113),Z6962,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3801,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4919 u78 78),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2032,Z5982,Z2032,Z2032⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7352 u64 64),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,⟨Z1374,(R (R Z5059 u78 78) u79 79),Z1374,Z1374⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z7675,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4380,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1528 93),(R Z5181 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),(R Z6649 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R Z4524 u103 103),Z901,Z901⟩,⟨(R u16 Z1623 16),(R Z5242 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u16 Z2444 16),(R Z6730 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z185,Z3651,Z185,Z185⟩,⟨Z1108,(R Z4811 u8 8),Z1108,Z1108⟩,⟨(R Z1868 u98 98),Z5645,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2604 113),Z7100,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z4964,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 Z2110 109),Z6074,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2881 120),Z7509,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4142 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1414,(R Z5100 u78 78),Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z6434,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3182 u64 64),(R Z7731 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4666,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5269 u79 79) u103 103),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2491 49),Z6849,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z265,Z3713,Z265,Z265⟩,⟨Z1144,(R (R Z4851 u8 8) u103 103),Z1144,Z1144⟩,⟨(R u34 Z1937 34),(R Z5730 u103 103),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2705,Z7165,Z2705,Z2705⟩⟩,⟨⟨Z477,(R Z3994 u8 8),Z477,Z477⟩,⟨Z1315,Z4993,Z1315,Z1315⟩,⟨Z2178,Z6146,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7565 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,(R Z4172 u78 78),Z599,Z599⟩,⟨(R Z1462 u124 124),(R Z5128 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),Z6502,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7793 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1024 84),(R (R (R Z4751 u8 8) u78 78) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u34 Z1819 34),(R Z5305 u79 79),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2519 113),(R Z6880 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3759,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1186,(R (R Z4904 u78 78) u79 79),Z1186,Z1186⟩,⟨Z1987,Z5855,Z1987,Z1987⟩,⟨(R u120 Z2775 120),Z7267,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z512,(R Z4044 u8 8),Z512,Z512⟩,⟨Z1354,Z5023,Z1354,Z1354⟩,⟨Z2209,Z6214,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z7634,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5158 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6602,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3320,(R Z7822 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3615,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1041 84),(R (R Z4773 u8 8) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1835,Z5526,Z1835,Z1835⟩,⟨(R u113 Z2555 113),(R Z6981 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨Z1229,(R Z4925 u79 79),Z1229,Z1229⟩,⟨(R (R Z2053 u8 8) u56 56),Z6002,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7369 u64 64),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,⟨Z1381,(R (R Z5063 u78 78) u79 79),Z1381,Z1381⟩,⟨Z2238,Z6369,Z2238,Z2238⟩,⟨(R u60 Z3062 60),(R Z7684 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4390 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1535 93),(R Z5213 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6658,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33730 ok33730)
