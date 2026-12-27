import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s30073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 7896017207143898185774) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 9076689871766028861448) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 9663963152) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 8264952076524132401176) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 138553498501216) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 135249997512726) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956875) (lf 10603749406) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 8265060165114212745244) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587159) (lf 16846225512) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693418338862825560) (lf 135255903092846) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 47830836371475) (lf 117660831105096) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772715033) (lf 95662343831592) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 1044949473161969744) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 8707836089169320017990) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999886538786652302) (lf 6346382606463792283672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 42336097181701) (lf 117659421818926) (lf 42336097181701) (lf 42336097181701)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 878296495538143256) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 123155503644696) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1130533257969762312) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 135251071254566) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361898509) (lf 112161125400616) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 6420241643651337650206) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1071946881670430756) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 9076843009546522525732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118209782145171) (lf 1008923977362178134) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 1135007169977434152) (lf 516139) (lf 516139)) (node (lf 778327) (lf 1130534364192292972) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 9076843033735778336848) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 7895918115857467949080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1153051256375050252) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 711654507528044572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218125) (lf 819740897712603164) (lf 15906218125) (lf 15906218125)) (node (lf 14027382927) (lf 9932333076) (lf 14027382927) (lf 14027382927)) (node (lf 7852679221) (lf 129755526299716) (lf 7852679221) (lf 7852679221))) (node (node (lf 1543675923) (lf 11543273516) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287234073) (lf 1130517868027969592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 8560262128882793775160) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346057) (lf 702640711539064848) (lf 48929945346057) (lf 48929945346057)) (node (lf 1400987) (lf 7527055302971760164908) (lf 1400987) (lf 1400987)) (node (lf 123710025179345) (lf 101164197019656) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375413) (lf 1153055660864077932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 7527046284777389129752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1008918473160097864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 118757188632596) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 1134996726765027356) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 8264925057125391384604) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 11007123492) (lf 6510223437) (lf 6510223437)) (node (lf 135805189939383) (lf 17181573200) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339658901) (lf 107214463893556) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 8265060166213724373022) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 1130531062973005892) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8707800059272789360708) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007061) (lf 774698305577123856) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 11543314476) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 1008885487811231760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 7852564549) (lf 8707800026287440527368) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 1008895936393117712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940896786378440740) (lf 7896026202248525037592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100344827939109294114947140) (lf 10402988040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 1153049058022850582) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671497359) (lf 1008913529518686238) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 138548935098396) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 16846274670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 17181884534) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84023517546404981246148614) (lf 963882483530252364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639465) (lf 1008901980485435432) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 1130538760359821392) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 9003056051943247773766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 11953940561512599404548) (lf 9298122879135705120814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 114358605185036) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 83567716098072) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059428) (lf 9298167903037351002136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 140747891343368) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522370664) (lf 114361557975096) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1225023080250851336) (lf 123158389325864) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103916265447589) (lf 7527046288075924013086) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1130511269750145062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 1153055656032239652) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782145159) (lf 6346364587667236257808) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 123151745351720) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 140754334679156) (lf 1843423) (lf 1843423)) (node (lf 3424553) (lf 9076843038133824847960) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 810731499300388888) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 918834384642572342) (lf 40136939708425) (lf 40136939708425)) (node (lf 860263) (lf 8559964868217642598414) (lf 860263) (lf 860263))) (node (node (lf 95117487743115) (lf 774708756574732316) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 1008892084880736284) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681615) (lf 1130522263658627092) (lf 16040681615) (lf 16040681615)) (node (lf 139104664576181) (lf 114362497499206) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 878300895061114926) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 9297969747952281223198) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163414) (lf 1130533261190987832) (lf 15034163414) (lf 15034163414)) (node (lf 3326211) (lf 9003056044246666379320) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 6346391609265000529936) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 9297942734051098345516) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 118756383326216) (lf 141302345474265) (lf 141302345474265)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 684626312694005776) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 9297933715856727310360) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745161) (lf 16912449608) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 17181081620) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 107212987236382) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 8264952078723155656732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 12349300792) (lf 53331750363153) (lf 53331750363153)) (node (lf 1112522164304265398) (lf 134154915053656) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 702645114753925252) (lf 918834390481076278) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322663) (lf 138549069316126) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 1153040265016705092) (lf 3375377) (lf 3375377))) (node (node (lf 972878684850667668) (lf 9297933711458680799248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 112161729380396) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 9298077826646756917264) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 11677532206) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8707836055084459556872) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 734172511369134104) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154485291) (lf 963853888912949272) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 1130494775062216712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 118758262374436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222795) (lf 107213926793256) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 783713199668396062) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 16510050422) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1153012775078117412) (lf 2072701) (lf 2072701))) (node (node (lf 87421443301511) (lf 1135019269370642508) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 12080021544) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 1130533263338471512) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 9076897071433748742214) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 711652306692849688) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 918833285130944564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118569510) (lf 130851279847436) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 15944059559947) (lf 10200834072) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234469) (lf 6715326497336932417564) (lf 11611234469) (lf 11611234469)) (node (lf 8707800064226900869260) (lf 882790748511567884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 130854232637496) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956873) (lf 878297596391964716) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 9297933719155262193694) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640521278) (lf 1153022670817132582) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7896026202252887867526) (lf 684626313029550096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 1008918473160097832) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 78074452492296) (lf 1826975) (lf 1826975)) (node (lf 3391789) (lf 1153055659521900632) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 1026915284114751620) (lf 10200875032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 8265060179407863906358) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 118756785979406) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835723) (lf 878301993364799516) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328842320922066958) (lf 7527046286976412385308) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 999913480043151502) (lf 140754333892628) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 138554908754100) (lf 135253218738246) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 29139004465171) (lf 11677491246) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 8264961087021922041886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687640) (lf 140754334187576) (lf 123159866687640) (lf 123159866687640)) (node (lf 3482023) (lf 9003083065844430651448) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 86871082516496) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714764496) (lf 135249057988616) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 734173610343907344) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 7527055291976643887128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996939) (lf 117661435084876) (lf 5167996939) (lf 5167996939)) (node (lf 8389501029) (lf 9003056024455457079316) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046286980976582788) (lf 783715955963707422) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417361) (lf 7896026204447548293148) (lf 1417361) (lf 1417361)) (node (lf 14027432081) (lf 16845930564) (lf 14027432081) (lf 14027432081)) (node (lf 7986913337) (lf 130857453863016) (lf 7986913337) (lf 7986913337))) (node (node (lf 810733705035423876) (lf 1135007172595253302) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653869361651925142) (lf 810742494416699432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 1153051260133146692) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 7527055287578597376016) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 7969876220142187741192) (lf 1925315) (lf 1925315)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 8265105194513416765456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 112161863598126) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 9076842994153359736840) (lf 15906676933) (lf 15906676933))) (node (node (lf 79174032212100) (lf 878288798956634136) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 7896125281440327368728) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 1130517864806744072) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 101166210285606) (lf 909359) (lf 909359))) (node (node (lf 11745353871) (lf 100066497314856) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 10603528222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585662906428) (lf 9002839860469435924516) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118207768879239) (lf 15033983072) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717040857240) (lf 100060390408232) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826911) (lf 1130537662458789992) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 9076770976141740277840) (lf 3309861) (lf 3309861)))) (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 6715326495137909162008) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 7896125296833490157620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 9002758782482003574796) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 1008913529116033048) (lf 42334217707533) (lf 42334217707533)) (node (lf 12684992677) (lf 8264852999531353325596) (lf 12684992677) (lf 12684992677)) (node (lf 14027415751) (lf 10403037198) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 107213927022636) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 7895990176750040891422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1130537658029604902) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042656) (lf 1153056755678101542) (lf 17249042656) (lf 17249042656))) (node (node (lf 13745439023113) (lf 9297843639466133225488) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 16912449576) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 8559955857719852957704) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 1153052362060709992) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 30239724216359) (lf 6420241640352802766872) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638249700) (lf 8707836058382994440206) (lf 15638249700) (lf 15638249700))) (node (node (lf 95118293082253) (lf 918841536836894748) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452175) (lf 6715398554930970476572) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770662473870) (lf 1130511268676403222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974935) (lf 129756331606096) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 1008901984982138926) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 1008893184392626206) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1130517868833275972) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507017) (lf 918813493921382416) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548445) (lf 100067101294636) (lf 1548445) (lf 1548445)) (node (lf 1153045214430691536) (lf 8560027915313891016712) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 9297942723055982067736) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 9298122895628379537484) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 114359276273686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 86866250981406) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282405043) (lf 963856087936204828) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 16846028880) (lf 16309215443) (lf 16309215443)) (node (lf 7852597337) (lf 130857722298476) (lf 7852597337) (lf 7852597337))) (node (node (lf 30238650343447) (lf 112163272884296) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 963864884028997672) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1130537660177088582) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 8707800060372300988486) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 810727102596153360) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 9298167914032467279916) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 7674737322161552801800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 10478164998020038606860) (lf 8264961079325340647440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564857) (lf 8264952088618760306734) (lf 1564857) (lf 1564857)) (node (lf 7047258149) (lf 1153030365385375752) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 10939924496) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 9297969744653746339864) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 9298167937122211463254) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 17181098006) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 9298077833243826683932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 15838961772) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862825528) (lf 17181818990) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 30238650327047) (lf 138546787188803) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655849) (lf 918829986595848232) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 1130531063778312272) (lf 8389402717) (lf 8389402717)) (node (lf 3490077) (lf 9002983994349209714758) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 999903581552459926) (lf 6420169582758764707864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940561512800755778) (lf 123156980039726) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 783709901133471768) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 138548666662936) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 1130534357481406472) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976913) (lf 17181229094) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898505) (lf 112163272884264) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 6641602572536254922782) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653068487) (lf 1130534359360454692) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 1153049058962374692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100615985488007) (lf 5756068777307456864272) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 112155286896680) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 1130537662727225452) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 1153049061915164752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 8264852997332330070040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 138550545711156) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 1153052355886694412) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136398098442) (lf 878288799225069596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 918820090991149084) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845521) (lf 10403086356) (lf 16040845521) (lf 16040845521)) (node (lf 68727329415221) (lf 134153572876356) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 963877534184423468) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 98966650126366) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1130522266074546232) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 9002983986652628320312) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 95669054717996) (lf 2056363) (lf 2056363)) (node (lf 141302345490649) (lf 107761266884616) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 1153056760509939822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 94568200896536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 1135019264605519944) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 1134992876326379548) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452239) (lf 9297942725255005323292) (lf 16040452239) (lf 16040452239)) (node (lf 53331750395921) (lf 16845668388) (lf 53331750395921) (lf 53331750395921)) (node (lf 135805928259798) (lf 127557845188696) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 9298077834343338311710) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 1130533261996294212) (lf 1810643) (lf 1810643)) (node (lf 3326221) (lf 1153035866970128452) (lf 3326221) (lf 3326221))) (node (node (lf 119309428007049) (lf 7527046280379342618640) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 963864884029227052) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 1134986279256653840) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2105529) (lf 8264961095818015064110) (lf 2105529) (lf 2105529)) (node (lf 7852564517) (lf 9076734907762302648328) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869319544422404) (lf 1008913528579162128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920940896786378440712) (lf 8264961083723387158552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100344237589254090412032012) (lf 16845438984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 91270471270436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745239183) (lf 1134993975838007326) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 8265105201110486532124) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 16375832692) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 6789149506826970382372) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301523) (lf 1008918473160097859) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1135002771930857512) (lf 3825639449) (lf 3825639449)) (node (lf 8389369885) (lf 140751448268880) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 9076843028238220197958) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 7895909108658213191704) (lf 319523) (lf 319523)) (node (lf 125907840311429) (lf 9298167915131978907694) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 118756651761676) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 107212584845336) (lf 13624270987) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 711654505716105244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 140754333794312) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522370640) (lf 118759604551736) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1225023080250834952) (lf 138549404860456) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 103916265447573) (lf 94568603549726) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1130512369261789222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 1153056755543883812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6715326495144419672198) (lf 6420151563962208682000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 138546787188776) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 140754334695542) (lf 15101321375) (lf 15101321375)) (node (lf 3457321) (lf 1153049062452035672) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 819738698689347608) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 12214403126) (lf 48933703852103) (lf 48933703852103)) (node (lf 860233) (lf 101164599672846) (lf 860233) (lf 860233))) (node (node (lf 112709673787531) (lf 783715955829489692) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810471) (lf 1134992876326158364) (lf 61026049810471) (lf 61026049810471)) (node (lf 14966907023) (lf 1130531059751780372) (lf 14966907023) (lf 14966907023)) (node (lf 139104664461493) (lf 118760544075846) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687640) (lf 1071957876786708536) (lf 123159866687640) (lf 123159866687640)) (node (lf 3350935) (lf 9076843020541638803512) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988180) (lf 6420178585559972954128) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094074909) (lf 810742495758942252) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 127552476479496) (lf 141302345474257) (lf 141302345474257)) (lf 3473719))) (node (node (node (lf 13355786375) (lf 878285499884830736) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 6641611576436974796824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135164195684672269221896) (lf 1008923970718318664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 1153035863748902932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 774708756708950046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433773) (lf 9297969746852769595420) (lf 1433773) (lf 1433773)) (node (lf 5436416017) (lf 16845832248) (lf 5436416017) (lf 5436416017)) (node (lf 135805122822326) (lf 135254426697816) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810733705035423890) (lf 12214362166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135801968320663) (lf 8265105202209998159902) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130517868967493702) (lf 1827027) (lf 1827027)) (node (lf 3408145) (lf 8707908145663846449220) (lf 3408145) (lf 3408145))) (node (node (lf 972878684850667656) (lf 6641611572038928285712) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 1153022668803866632) (lf 1892547) (lf 1892547)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 52228882882575) (lf 117657408552976) (lf 52228882882575) (lf 52228882882575)) (node (lf 614467) (lf 963865983540854830) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1153040260990173192) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 702645109250031640) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 1008889885857742872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 828747552714588168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 95668450738216) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 810734797835272222) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 16846340214) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 8560118002699601379364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 963869282075574312) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353229) (lf 1130537661385048152) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1153055658313941062) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 125357547602052) (lf 12080185396) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 134149814779916) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 10201096216) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234445) (lf 7526983236581629083676) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132620) (lf 936833944040112140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 134152767569976) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915996881045) (lf 783713201413275678) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130533259983028262) (lf 1777753) (lf 1777753)) (node (lf 210014103650366) (lf 8707908129171172032550) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7896026205551489900678) (lf 7526956208386795044880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 1135019264605519912) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 1153056759033544792) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682161262724) (lf 963853888912687128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 9298077847537477845046) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 127552879132686) (lf 15638249700) (lf 15638249700))) (node (node (lf 86321394720901) (lf 85766739353628) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 94568469331996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071971074081079438) (lf 10403102742) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 134706416615604) (lf 17181491270) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 13087653934) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 918821190503039006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034163352) (lf 891820488761327684) (lf 15034163352) (lf 15034163352)) (node (lf 3514795) (lf 9076897063737167347768) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 8264852992934283558928) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 17180983304) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473723))) (node (node (node (lf 11208417415) (lf 711647910458277904) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328511995280900106) (lf 123158993305676) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389501005) (lf 1153049057888632852) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1171471) (lf 1171471)) (node (lf 11678351504) (lf 8264961085922410414108) (lf 11678351504) (lf 11678351504)) (node (lf 15101206673) (lf 13288824902) (lf 15101206673) (lf 15101206673)) (node (lf 7986815065) (lf 134155988795496) (lf 7986815065) (lf 7986815065))) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 819749693805658152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130531063107223622) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 1153055658179723332) (lf 3162391) (lf 3162391))) (node (node (lf 1286299) (lf 95667175669776) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 123156845821996) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283)) (lf 3342667)))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 9298167898639304491024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901))) (node (node (lf 83572078723204) (lf 89620398538776) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452171) (lf 8265060162915189489688) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1130522262853320712) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 114360350015526) (lf 16040943791) (lf 16040943791))) (node (node (lf 6420178585566483398790) (lf 107214597963816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025196665124454420) (lf 963857187447570462) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 828752501791981604) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585126035516) (lf 1153022670682914852) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118209782161559) (lf 16912769148) (lf 118209782161559) (lf 118209782161559)) (node (lf 516157) (lf 12214255656) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130538761970434152) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 1153040265822011472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 711652308840333336) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503909063) (lf 8265060178308352278580) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 9002839847275296391180) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 1134990677303123992) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611185293) (lf 9297870667660967264284) (lf 11611185293) (lf 11611185293)) (node (lf 14027415695) (lf 16845488142) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 114362363281476) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940557) (lf 918828892922937388) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 140754334040102) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 7969930289725995352120) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 5829873768000938803216) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 1008923970718318632) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359023) (lf 9076897090125446414440) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 56628003282983) (lf 6641602569237720039448) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 9298167919530025418806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908966) (lf 82473304375316) (lf 1908966) (lf 1908966))) (node (node (lf 112710479126669) (lf 10469269532) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 7527055294175667142684) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 1130522263792844822) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 130855843250256) (lf 974903) (lf 974903))) (node (node (lf 99516071190675) (lf 1135002771931029550) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 1134993975838048286) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 972885282054144068) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 8707755023276515573828) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007063) (lf 9664004112) (lf 119309428007063) (lf 119309428007063)) (node (lf 2072765) (lf 7896026213243641315372) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821))) (node (node (node (lf 1122313) (lf 79169669586960) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 7527082313574408159256) (lf 31338833174537) (lf 31338833174537)) (node (lf 1925323) (lf 9298167931624653324364) (lf 1925323) (lf 1925323)) (node (lf 110016824868412175078228012) (lf 118757322850326) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 25840603750411) (lf 107212987498526) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 1008892084880998428) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (node (lf 7852597305) (lf 134156257230956) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836387863) (lf 589891) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 1008900880973791272) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1130538759688732742) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 9076734941847163109446) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 98965710602256) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 810743595270570030) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (lf 3490125))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 918813493921644560) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105535) (lf 7527091332868290822190) (lf 2105535) (lf 2105535)) (node (lf 7315693637) (lf 7969930263337716285448) (lf 7315693637) (lf 7315693637))) (node (node (lf 40134926082057) (lf 9664225296) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 7527091320773662916632) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1130481580922486792) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 1153035863883120662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956871) (lf 963877533244899358) (lf 9731956871) (lf 9731956871)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 16846258284) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862694456) (lf 135256305746036) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836371463) (lf 138551552344136) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655833) (lf 11677319208) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 1130533262801600592) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 1153040265150922822) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 999903581552459918) (lf 6641530511643681980440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 138550143057966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 101164465455116) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 878297595049787416) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1130537656016338952) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 107764488110136) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361882121) (lf 117658683621416) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 6715389548831227346974) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 140754334023716) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 1153051257985663012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532423) (lf 5829855753602429288464) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 589864) (lf 417835) (lf 417835)) (node (lf 778271) (lf 140754334613612) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 8707908156658962727000) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 9297870665461944008728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 8265105214304626065460) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 9076897039547911536652) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098436) (lf 89620666974236) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709974640019669132) (lf 10469310492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730767) (lf 1130494775867523092) (lf 16040730767) (lf 16040730767)) (node (lf 8389566517) (lf 135253084520516) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 1044936279022436408) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 9076770962947600744504) (lf 3260675) (lf 3260675))) (node (node (lf 48929945329673) (lf 9297861653864642740240) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 7895990184446622285868) (lf 2056347) (lf 2056347)) (node (lf 141302345490641) (lf 108860778528776) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424565) (lf 1153056760912593012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 7895981166252251250712) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 14362001480) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 129752305074196) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 7527082315773431414812) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 11141341222) (lf 5436448785) (lf 5436448785)) (node (lf 135805928259766) (lf 129756868477016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 117658348077086) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 3211535) (lf 8560262135479863541828) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 94567664025616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 1008900880974020652) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 112159850332176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750240579768) (lf 9297978763947629002798) (lf 140750240579768) (lf 140750240579768)) (node (lf 6778560549) (lf 1153035862943596552) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209030) (lf 1134986279256612880) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920940896786378424328) (lf 9297978751853001097240) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344827885064449117683724) (lf 738675560167014408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 101166076067876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911371) (lf 1135014319085289502) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 9298167905236374257692) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 16846323828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834835) (lf 1135019267223158860) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 819754091852234792) (lf 3825541145) (lf 3825541145)) (node (lf 15101305037) (lf 1044953871208480856) (lf 15101305037) (lf 15101305037)) (node (lf 3473695) (lf 1153049061244076102) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 8264843990133075312664) (lf 352291) (lf 352291)) (node (lf 125358017388738) (lf 100067638165556) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449927719) (lf 127552744914956) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 918823944382414872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 6346391615862070296604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132676) (lf 10403020812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317522337872) (lf 127555697705016) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 79724190736521) (lf 138551552344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 7895981169550786134046) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1130522264866586662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652382) (lf 8560118003799113007142) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7895918115861830975622) (lf 6641512492847125954576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 13690830888) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (node (lf 3309867) (lf 9003074076237361938520) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 810742502000967812) (lf 83567715876888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 963870381587365942) (lf 57729796874311) (lf 57729796874311)) (node (lf 860201) (lf 108861181181966) (lf 860201) (lf 860201))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1130533258775068692) (lf 16040648847) (lf 16040648847)) (node (lf 138554908754148) (lf 127556637229126) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 107214061240366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 100066161770526) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687640) (lf 1130534360702631992) (lf 123159866687640) (lf 123159866687640)) (node (lf 3375365) (lf 1153049060304551992) (lf 3375365) (lf 3375365))) (node (node (lf 10330573028832560988168) (lf 711647910793822224) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 141302345441489) (lf 129751499767816) (lf 141302345441489) (lf 141302345441489)) (lf 3178809))) (node (node (node (lf 10134610055) (lf 702640711203520528) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652258) (lf 6715398552731947221016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485877768) (lf 1135024762163740744) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 8707836061681529323540) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 774706001822973982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745468561) (lf 7527091322972686172188) (lf 11745468561) (lf 11745468561)) (node (lf 6510223377) (lf 13153894427) (lf 6510223377) (lf 6510223377)) (node (lf 7986913385) (lf 17181638744) (lf 7986913385) (lf 7986913385))) (node (node (lf 810731505810817156) (lf 963877534855512118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 9298167906335885885470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 972886381565771846) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 9003056050843736145988) (lf 3457297) (lf 3457297))) (node (node (lf 972878684850651272) (lf 6715398548333900709904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 8265060173910305767468) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 123154966773776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 1008901980485648430) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 878287699444989976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 1134990677303164952) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1130511267736879112) (lf 114912724082885) (lf 114912724082885)) (node (lf 909419) (lf 135250937036836) (lf 909419) (lf 909419))) (node (node (lf 10671480967) (lf 107214061027368) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 86866250760222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 2097307) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585663037532) (lf 8707691955289546227748) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118208171548823) (lf 14362894422) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 1008905279020367912) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 1130538760896692312) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 8560262142076933308496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 6420178589958019465240) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1135006070465953844) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 135249326424076) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 13087473688) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 86871887822876) (lf 15906218155) (lf 15906218155)) (node (lf 8707854107422429315212) (lf 1130531059214909452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 135252279214136) (lf 16443662547) (lf 16443662547))) (node (node (lf 14026940559) (lf 819749701120606252) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 7527055295275178770462) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720439936224313406) (lf 1153049059096592422) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026205551422750854) (lf 83572547584016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 14362001448) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 7305577260705321746440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457325) (lf 9003074085033454960744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 1008889885857480728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 135249460641806) (lf 15638249700) (lf 15638249700))) (node (node (lf 95117487743109) (lf 107212853280796) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 7895981168451274506268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978771065159822) (lf 16845553686) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 138554908639412) (lf 118761215164496) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 29139004465157) (lf 963865983540641827) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 10603790366) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1130512371275055172) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7674737355146901635140) (lf 3547567) (lf 3547567))) (node (node (lf 119307280507029) (lf 783705503087001616) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548469) (lf 9297969755648862617644) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 878288798419763216) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 7895990173451506008088) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679563) (lf 138552156323916) (lf 1679563) (lf 1679563)) (node (lf 8389500973) (lf 1153051256911921172) (lf 8389500973) (lf 8389500973))) (node (node (lf 17043571204107) (lf 810734798842003486) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 918820090991411228) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 16845946950) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986815033) (lf 135255500439656) (lf 7986815033) (lf 7986815033))) (node (node (lf 17044108140563) (lf 112155286896675) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 918828887084204072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 7969930297422576746566) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 8264925050528321617936) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 138550008840236) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 8707745983091911983112) (lf 1990851) (lf 1990851)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 5829873772398985314328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845))) (node (node (lf 83572548509830) (lf 774702701744513048) (lf 83572548509830) (lf 83572548509830)) (node (lf 15772016811) (lf 9298077831044803428376) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 118758396592166) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 10939334696) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593222676) (lf 1008893184392364062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 1044925283906158628) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 8707836070477622345764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 963870381587218472) (lf 499755) (lf 499755)) (node (lf 794719) (lf 140753058881640) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 8707908152260916215888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 24741763391493) (lf 7526983234382605828120) (lf 24741763391493) (lf 24741763391493)) (node (lf 14430036103) (lf 9298077846437966217268) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 8707836057283482812428) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932933) (lf 1135014318682636312) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906218149) (lf 774704900767809564) (lf 15906218149) (lf 15906218149)) (node (lf 14966988999) (lf 1130531059349127182) (lf 14966988999) (lf 14966988999)) (node (lf 16309182643) (lf 118760409858116) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026940553) (lf 11543085091) (lf 14026940553) (lf 14026940553)) (node (lf 9002839869819446395028) (lf 9297942726354516951070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401625) (lf 1130511270958104632) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 8560226100085774745656) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 702640709391581200) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 1135030259721961512) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 90169080578056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408175) (lf 1153055660595642472) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 6715389545532692463640) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745221) (lf 13690830920) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908964) (lf 101165002326036) (lf 1908964) (lf 1908964))) (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 95667980976156) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1130537656955863062) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 134154378182736) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 1135014320159031342) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 112160789856286) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 1130522266879852612) (lf 778267) (lf 778267)) (node (lf 3293449) (lf 7969930296323065118788) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 1008885487810969616) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 13745036271621) (lf 107212047974416) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999399) (lf 98966247473176) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 127553416003606) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448974183116652550) (lf 918821190502998046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308936883) (lf 112160655638556) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 16846094424) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852466233) (lf 135255768875116) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832447000599) (lf 1597512) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 1135001672419213352) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 140754334302278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 1153035867104346182) (lf 3391773) (lf 3391773))) (node (node (lf 10478020865789331144716) (lf 8264952072126085890064) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 7527082325669036064814) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437)) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 9664266256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548473) (lf 100067235512366) (lf 1548473) (lf 1548473)) (node (lf 7315693605) (lf 8560226073697495678984) (lf 7315693605) (lf 7315693605))) (node (node (lf 79790579942186610048679940) (lf 13087408144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 100065759117336) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 1130485978969063432) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 8707908120375079010326) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 1008895937332641822) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579237) (lf 123155772080156) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 17181868148) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47832447049751) (lf 13690830915) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638497305) (lf 963865983540641832) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 1130537660848177232) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 8707908146763358076998) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 7526974227183351070744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 108861046964236) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 878301993096364056) (lf 13624254603) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 9298122867041077215256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 1130538755527983112) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315726417) (lf 108863999754296) (lf 7315726417) (lf 7315726417))) (node (node (lf 1225023080250851340) (lf 117660831105064) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702322573461) (lf 774706002158518302) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 828753601303609382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 1153052357497307172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782210711) (lf 684626310882066448) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 117653516124200) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 1130538762775740532) (lf 15101321431) (lf 15101321431)) (node (lf 3375401) (lf 9003056061838852423768) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 774702701744554008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 6789077437138304417806) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 107212853018652) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 1130512368053829652) (lf 13624729743) (lf 13624729743)) (node (lf 7852564533) (lf 17181474884) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509721) (lf 1130531062167699512) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293443) (lf 8707908139066776682552) (lf 3293443) (lf 3293443))) (node (node (lf 48932092846101) (lf 711647908646338576) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 8264925065921484406828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709890961617) (lf 114358336749576) (lf 123709890961617) (lf 123709890961617)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 8264916047727113371672) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 15033172040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 135249863294996) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 89620801191966) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 16845684774) (lf 6510223433) (lf 6510223433)) (node (lf 135805928128694) (lf 130856380121176) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 6641530511650192507012) (lf 1008913530995081268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 8707836088069808390212) (lf 3244303) (lf 3244303))) (node (node (lf 972861642219094152) (lf 8264916043329066860560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 1135001672419442732) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 8265060158517142978576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 918829986596061230) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8560262102494514708488) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209028) (lf 1135014318145765392) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 10201137176) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 747682759421771784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 114360215797796) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671480971) (lf 94568939094056) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 774706000279437342) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 16509747227) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 8707610890496253411364) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879251) (lf 1135019264605519939) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 918833285130780712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980386013) (lf 1130531064315183192) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 1153051260267364422) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 9297861658262689251352) (lf 417827) (lf 417827)) (node (lf 112163408068740) (lf 8264961099116549947444) (lf 112163408068740) (lf 112163408068740)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 918841536568459288) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856010252) (lf 6420178592157042720796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8117504253868195217548) (lf 16845471756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317388120144) (lf 129754720993336) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 9731956877) (lf 783720904101576748) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 8264916051025648255006) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1044926383417786406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 8707691956389057855526) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7896026205551489900690) (lf 6715299469142098378768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 963882476215304232) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 5534662808028219293704) (lf 14967038111) (lf 14967038111)) (node (lf 3375405) (lf 9076897081329353392216) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049378) (lf 918817891967893528) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 114358739402766) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852390) (lf 774704902646890524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978771065159878) (lf 1130537656821645332) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1135041812513980596) (lf 134153707094086) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 918829992434565166) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7896026205547059920926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376728) (lf 1130537659237564472) (lf 14564376728) (lf 14564376728)) (node (lf 3449251) (lf 1153051259327840312) (lf 3449251) (lf 3449251))) (node (node (lf 10330573028832560971784) (lf 7526983229984559317008) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094009373) (lf 98967589650476) (lf 4094009373) (lf 4094009373)) (node (lf 9445746397716005191888) (lf 134149546344456) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 878287698908119056) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 783709902878392344) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1135030259721961544) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 8707908119275567382548) (lf 8389501035) (lf 8389501035))) (node (node (lf 7527046286980775231620) (lf 878296495940796446) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (node (lf 15101206733) (lf 13154607172) (lf 15101206733) (lf 15101206733)) (node (lf 7986913369) (lf 129757942218856) (lf 7986913369) (lf 7986913369))) (node (node (lf 810733704834072708) (lf 1008913531129298998) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 783720896249823272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130522267014070342) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 1153049061109858372) (lf 3522833) (lf 3522833))) (node (node (lf 237595) (lf 783705504831881232) (lf 237595) (lf 237595)) (node (lf 516151) (lf 9298077842039919706156) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 138548129792016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1135002771931070510) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413))) (node (node (lf 684626317392527492) (lf 711652308504789016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 112160387203096) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 1130512367248523272) (lf 130306155323595) (lf 130306155323595)) (node (lf 909415) (lf 17181212708) (lf 909415) (lf 909415))) (node (node (lf 11745222791) (lf 98966985670696) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 918821190502776862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 2097403) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037500) (lf 8781478931584518651940) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 100615582834823) (lf 15033172035) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 1135006070465789992) (lf 12416622745) (lf 12416622745)) (node (lf 16980353181) (lf 1130533264412213352) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 8707836094666878156880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 112162266251316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 17181016076) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 963877532842246168) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125901) (lf 7895918118056491204636) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1130533258238197772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 17181376568) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 878301994438541356) (lf 9731940489) (lf 9731940489)) (node (lf 6936804533563976614036) (lf 95668115193886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 1130534359494672422) (lf 6510288983) (lf 6510288983)) (node (lf 17249050849) (lf 1153055656166457382) (lf 17249050849) (lf 17249050849))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 15033172008) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 7674512142180183867400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506477) (lf 1153051262549065832) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 1134990677302902808) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 138550679928886) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638249700) (lf 17181032462) (lf 15638249700) (lf 15638249700))) (node (node (lf 112709673787525) (lf 918820090991370268) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 8264916049926136627228) (lf 11745452199) (lf 11745452199)) (node (lf 1071978771065127054) (lf 1130494776001740822) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023543) (lf 127557308317776) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 963877534318641198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 963857187447832606) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 936856485035114564) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462601) (lf 79169669365776) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548461) (lf 7527091331768779194412) (lf 1548461) (lf 1548461)) (node (lf 1153045214564909264) (lf 6789140484234552836104) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 107212047712272) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 8264925054926368129048) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 8265105227498765598796) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 101165136543766) (lf 7315497005) (lf 7315497005))) (node (node (lf 17043571204103) (lf 878301993499017246) (lf 17043571204103) (lf 17043571204103)) (node (lf 3691421747) (lf 10469572636) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734800) (lf 13959913552) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986683961) (lf 17181769832) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238247673875) (lf 112155286896707) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 11543085096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1130534361642156102) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 8560226107782356140102) (lf 3277079) (lf 3277079))) (node (node (lf 1269907) (lf 9297942718657935556624) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 8265105209906579554348) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819)) (lf 3391821)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 855771350710796430) (lf 702645107438092312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 78074720927756) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572548509828) (lf 774708756306296856) (lf 83572548509828) (lf 83572548509828)) (node (lf 8633859947400709554314) (lf 117657945423896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 1130531058946473992) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407344877742) (lf 127554489745446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 9346855575561) (lf 13086818344) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740197) (lf 1134993975837786142) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 1130533259848810532) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 8707908128071660404772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 1008906378532012072) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 140754334580840) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 9003056057440805912656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 86871619387416) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777927) (lf 117659824472116) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1153049057351761932) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992653) (lf 783712100156768284) (lf 12684992653) (lf 12684992653)) (node (lf 16040730823) (lf 1130533258372415502) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 11544059948) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 810734799177547806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 1130512370469748792) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 9076734934150581715000) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301641) (lf 6346382602065745772560) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056371) (lf 6715398563727063498796) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 91268592222216) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457327) (lf 1153056760107286632) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 774702703623634968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 963882476215304264) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 114359142055956) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 7895990175650529263644) (lf 11745419407) (lf 11745419407)) (node (lf 5436448841) (lf 11006148635) (lf 5436448841) (lf 5436448841)) (node (lf 7986667575) (lf 135253889826896) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 878301994975412276) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 7896125284738862252062) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955020955674) (lf 1044942876092203076) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 8560226106682844512324) (lf 3326217) (lf 3326217))) (node (node (lf 119307280490633) (lf 6641602564839673528336) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 918828887084433452) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 918841536031588368) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 7896017195049270280216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 129752439291926) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 7896125283639350624284) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 15570526312) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 17181802604) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650327059) (lf 117653516124195) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 810743593928343592) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1130522267685158992) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 8560262136579375169606) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 7527091316375616405520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p30073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c82c5101882e4402873d0e70d1144163be8788a2070a741e35101809610ca87fc6390ca943f6115862f04c143ee3f590f104bd43e63eb87ed1ea50afe0f1809c85670afc15983c6a1ef40d43f450f5800e004c879c33102d943c640a87a2a1df18ec42d90ed8bde1a7a875c2c1095603aa289c5170a2615f2874c68b21cf17bc3665091881e1824213452f88324242296c52d0ad614ba872c61d21253f7e20b8fdea1c7022c3aec8150eb943860ec806701350dd6320806b08810dce1b983b306e904b601d812d0dd5437e30886588f9b08a43e64767907e1d9a827c5f50bd2413a86ec00b000e06aa86dc007035920c6115814103760d1413087a183121e843bbc8310eed0d062799072867b0d041d5833ca1b307c42ce83f50e623f3c10c503380ee40ca86bc5a90ba9072601d8095002203aa0d9c1b31cba071475541b38386072473041af8366004c0d750d5a1aa435c74982811d59435e14282871d1943566e58dc1050636f2869cf071d2e0c4c7344dcf9b66373c1898dbca1a308c4022824ca19f11d426846d58286059a368c6d50bc21b42348c019019e3f9a347c6910bbe1a3a866c2ad219721543dac8390f691ee63ec87b8a193028c07350c7821e0082862c3fd06d9430e0a181aca183177485fc5df0d3d42f62b784d09fbb3f7416950bb81722c02121c229005e0a9412150b98146046a85bc5ad0af91bae05180ea8dcf1b9c2f486ea9fef07d47fb857c8bb315842ec48678b5217442ecc565099d175e2ec85610bad1f5643383a70fb21f5285ac353216721843e4c8470f9108962008224a1631b94371836b0a5142be1af8528841b07cc10650ad87f21a7a855c5ab0ba10c861908166852f08d414b8020a12b015c84a50a9802a17e27d7c1251db93d4e3178437882210da216c41708593d167a986fb0df23d127a9cf530dfe3eba853c41100c610e2852c2f9078d428e0ec906a9e831bc43778f40a143012c0b4509f904a1d6284ec14b0a2613f284dc63f00d209ba84cc9fb0d8a285a84bc0890f2b1e54425875aa12b104421b80890fcf1f9c4248758a127105c848c0410865423e35e83c6a11b17e438686b90af9422e30b871d0d161b342f482eb0d3d42263198654908b1adc366474f8e9e2112212c40f0849421e42487e6a10b15a42bd84ae97330d1c5cc50838452090a840c067012d41fe1e68716a0e31c34838507d86460f1a83dcd1119f61bcc67f5079881e180422c8424a0ef11d42575075856a0f1a839c5a90ba141c635a857c8f9b0c34301803304891e763ce88490f9941be14a80a9023503c60a1816881db03b400480f09fc30ffc7f0506d83e20fb40bc82188ab31b64396449387a219e438d422383ea088a246c48d0ab2124a7eac5870ce63f52394c50d20561e2a0b8c5930e5105ae38587270e521acc30b85f8813f05ac0058170813b027c003809ca0d7019c04e4741809610ba39fc0050e821cfa24cc0a7093203aa834c5bb20cf1ccc832cfcd102d1de64238778a0c7184c21650618c06090a82fc63904e14176119863904dd0b9605482e50235416e18083c69f33106431b84409e7f0be41b74f3d809605b279dcf991e763cf43798f3e9f333e647ca86f71f413e6637f86f51f3141660a181b0a0af105c2195055882e08c40268020897b12e425e85210af9414e310804d08611f8e40a87e2a0a3212c3ca504f8a361102826c145078d1e6e024833502d91d2e3a5879a815b07e4056504b85ba0b5c1e35049890e2e8a821c58d08ea13bc25747558f2216ec3aa88228f0f410c3c350478c8609c2822c14903551e0e2c88782a087217440b50418bde1b3a81fc2eb148d40f626284cd1d9140ee81785ba844b16c40fa8119044940a60f9902884e708cc3228272a04f07cc81347e182ae1f843b8c8310ee120be41f882ea073163425750378e161ca281ac84b0fb940ce32282708ffb21743fe50318efa20623d8c8510f6140be4278818a05b1ff442e884c900b2084402502b8e9e2002811c1f3204540a62ca902787b20832812c59309693f2e2ca8fcaa047165c1f3820ca0431b141e68718a03f1984345501d906e1aaa80dc6350ca540662ee86e48cbb197437c86fb1d55197675686fd1dc5196e32d85dd0cb93ace7598ee90dfe3bca80bc389202b08ec74650138ea6215a42dc63b0dc91d5e42d864d0eae404641986ac906f216c42e88328ea31d4441b4fef879e3fba807cfcd1099403642f900b909e3fee1e58ffaa0130eec174500781c20832802c235046e0f1a801c4790af9400638583e50d0e1caa7ffc6ef0dda3b8a7fec2791d293fee2c586c50e313fe63a8876d024d1df6428877c9fef052c11147c390a21f0a7fac41b083a15f27f9cfd30d5d3fc633a82ac9fdf162c33a871a9fdb0be414a83dd078d3fae0f7858b04013fa61ef816104153f9e106820907be05b27f2c2f706a53f8e2c587189fc307d40c982229fbf1874219482590921e7239ec73d104a176a7eec73310c61efe41c87be9fb70b4c41987bb90ba1eea7ecc14300413f5e0fa82249fab1aac38d8fd3906a213e428884e9fa321743c34fcf90ca1e3e410878e9f9b217442d4fcb83e603943c1c3e304191d4e3a987829f9307bc05a8203024e3f1e3be88510ed516fe2f785df07ce165c105872b02c21b4a105c1f3041516f62df85550b79) (ReplayFast.packedGroup 6 0x18b402a8123059a022484f825e86530ca413885dd04a6094418f82b120960f1c1ac826a86530ae4194824ca34f1914137476185620f1a39dc0690135030639d87610181292e0ec90808f3b0d14525438f8f3a0e3a8d2c035061a091202fc05f068a09828d1c61f04a546862b0852aa33f1774128519d8c6e19628cdc18f0299466603381d70135465e30a8250a32b1f943a582449fdb443413782531fda09428c9c62104a546463108250a31f0104217518d857609428c5c06703ae02528c4c03f0499461e2d69114a30b41441bf8244a30701a404a518180d602628bfc5b1044545f60208098a2f705841ef8595041545e6251842e896f18a413f825e896312c42b284b69e83158426742e785ce3d02893c061224d0ade15b91778cca45a28bac5b90f5a20628b9c2f9066d45c6321826ea2df0a742fc516d8ae215ec268516b8bce1a22334c66922d3029414f516787f621428b2c6331021458e2c7872286af0d5c0d8511780be445a8b0c3f90819457e2c684aca0f300c483c515d82fa10e23a1c74301f9456e3098430a2b30f64105515787fe087a3b3c06901311d0e3b38742a2ab43dc21c509b85c2426a8a6c0a10e7d451e30c913ca163010403590b0a27f01ac7cc51338c26415a88cc479015943f62d88220a1f73f4410c50f38c7a1102858c4410bba415a845d0f121f941e62419078a0c315ac2b984d0a00f031c0104ff18b563f5a7f3d0730b5245227e4c2e11e8318fc1374eb38b52433a3b8c771000921760d681b107fe21462d88fd6909319142204847a0e616a489f47218c2e1c8241fc1bd2231052e7fa814a9073190c858482d83e63f9a415c3cf1f9120a631d91328c5718ac87d48278cc2422a2dfc70f0b7d20861e88ff08cbb1974759481f8076453240ac065228d204e0f090f29023183c32a4321828a0c82407c6ed1e81202e11490608ab316842ac420183de080210ac1f10429086e0f8821a8fb3165480342478452091a120c229048109161148244840707bc10141fd83de07f20ffc1ef03fd108e20784228853103c214421d83e2087210cc1f10431085e0f8821684c708ac1314439882210e212fc22b04bd109e22e84268f231f643c847858fb21e123b7c7d90edd1f4641087d08ff7208440f47d790421fea3a4c7d70e911d8e3eb87628ebf1f5c3af4747902a1d1a3f5c8150fd51fe641c87f88fdf20e43f747ab90721eaa3b6c8390ed918c642386308f8b211c3e247a9908e1ea23d6c8510f591d1642887448fef21443fb47d390ba1f4a3e3c85d0f8d1d3641f874c8e77212439d4631905a18c22edc82b0bb5202641485da8fe7209c2ed455f9026157a3f8c80f0abd1f4e404855e8fa320442af47ad9016157a239c7f308e51d363f88472874f1f4c1d347458fa20e9a149c7ad052500e63a68038800b1d1400247438e86001239dc73b00091d1e3a380048e931d2400250e98e3a185c874507580ba41d287ac1e121e9413e03a904ea1fb018c87e437588320dd284dc2332135090e3038242a13b107484e4f5380c63d4a0b8c70b02e11f3614187cc8e83105c3a05063882e418a172c06f05c91e0e0f98782829b07dc0a6429f846a0a7a137c23304dd09b6119826c840f07cc103420983e60822107c1f3041d0956118825484a708c4129424f8462093a128c23104a109ae119826a885f105c217466b8e1e19aa393c70b0e4d1c9638587248e471c2c391444188321102181c237060513f620e84fc849b08c4126422183ea0882113c1f5044d087e0fa821e8e571c2c3954fe387a63f8a218c41708610dae039836a9063190441840a9846a02a2139c07704e5414e20b9052a003164c800515387760ed41b75151804217ac137506b826241aa8a7c18b0041453609b8094a29701a411982df04dd45262b284d4a28f04c404a514582620afa213c035084d450e20c851906e945062b0913f8aca1342889c61922253fb61fe8fec8f4b1f5c3d2511784fa445a1aac355078d44f623a84b2a27718ec371506980824382823c59d20d10dae119836b208d44e62b98530a26f16c489ac475099d09c6119827104de0d5482546918b2a1a42883c233220d109e2078601084d449e2089126829741c42be814b09f944ce87686e2a263103c21342618456098288bc22b0c52445a054c665015143ee1159075059a43ea897c627086d40ce1199032a25b044401051278a0610e2406c5091003157c4008847101940ce1ad9032a20f190c883510f83ba449a291c523221d132e265857c9063106403a85250881135e02f883089a7134c2b684d68f43015c0dc81410f4144ae23a85128f430d3428387a121f944a60ef9127807a026a880c613220110ce20b804708651f3e42e87cf074d44962f38654a24703940b451218d661b8a88fc1df21f1212e031884b21f944761199032a237074404d505f8466417a87cc03d0129212e87c87a48fbb1844844408f8fba212c031808ea23300d40a0842703121f6c3b9c8490ee5445e1a28260a227105c0239112a22b11d426a50f1a1e21faa889c4ab08614446254849d0af9443e28f857ca0eb18ac21b40a985b20ad4054829e86d30d8c1b483c68e431a24346872120e944361198270a21718dc3098658a2130cc4369408f8fd23d4a046c6610d1900060468001011d441e1ae8270a0b3103c015842683a7)) (q (ReplayFast.packedGroup 6 0x356e03b91a68ee3169492a8fcf20d9055e3b881569aa7354c6b8844708ba35b26a9cd531abe11446ad4d719b1a35c298ec5e30bca0082989c61900824c4a972d2e519dd36362228d8ca63707dc0fc8417008200824f0ca05138202fc4f052118b4a4842982c04926094c5630c931489431864250808c8873015c21c531983ee07cc0b453178c324c4a98ac4a108594c4e2508430a62307dc1db83bd03ea06b40da81db06dd2b3e4f08acf016e2f7a987c0530372021a972ccf3088e33fa6abc59f25c932ce28c83709963106426c4485996612142408cb0996732cc2438d56842f05ec10b4fed8c8a01dc7f6530d817e080a333c70f0cce15f2985c58524154c268118043259906960cf81a500414c1e2ce81ef0b0a1eb2982c33525a94c0e36486cb0bf14c062ce925f20ca16e297fc07f02554bf61ff85af034e088a97dc5e90bba1b4a110c3ff0326087a0cac5af032a088297cc5af032a088a97bc3ff0346087a97ac58525c14bce2c292e125e340c42dc52ef8b0a4b8481885baa5db1e1c2de48238b7a049c3b7c76f10454bae041812aa5d318748da905701c2083a973c5730ada14aa972c21b055f1e1c2dc42ab855e0e7415552e39f9a3f441fa92a304361a4c07984d8a27316b489c84d8a1b31b5c0b990d8a5c30f3c05a8202a5bf11d425a52dd9ebe381c2248f76a5b7041421e84d2a5b3145426852d787ce1c9a939c59724e54b362cb92cc908b211419b50418c2e410434552d58c3e0952967c597259d4a762d6843d09b1487e1ef929c8927160490f8492a5a716447f452d190c21cc2967c161259b0f9c10547b3815e1eca965c3e7204612940b843178d8a0f4433a871710a621543e287b5062d1f063e387c0a52b163c94a52c98c8609b2963c58320414b163628c68a58713ec0a652b187e20a4407c869925614b061fc82f2a57f08ec1c4864d08163c4a95ec03d01314aee1ed873723c54ae63dd87aea56f13bc2e852b587b640da959c64d17554ac616987bf10c64a8a957c3d5072e1032956c06f04d54aae1488677255302fc1564fb98c9a3ee2953c29104b20b3a952c69925470fd42d28732a543058c010529f88fa02b294ec161040d4a6e270901ca533186c128527d8b1619d493e871aa46f053c91b52978e6e1c9c81b91d18c2e474434652958e6e40da949c51509b143b62f490eca523161c38d528f8b220d0235cc6b909f94a3635d8758a45f163c39b922ea5171644917528980e609aa3d9c3c905ee0dec11d83150f660aba943c61b049d4a16247855b0b690c5e11d82a9074a0c5a7e9cfd30d514a0e36d8b33242a4a0634c872ea4ff0f64206527d8522213442a87bb0f6a1d4416782a904f21aa293dc24f24f3187c30d872aa4ef036c814527585220ab2939c3e7206d49c62c38492a4df11d425647b38f8a1eca935c7b10f8649aa936c54f0b4e1752935c2ad074a0c6292dc47d24b549a613290c4a48f1684923526786da0dbc0cd8828a4cb2014286521ba03a1aac2ad921b1069498e34c8fd4a4c33f3492fc59d23f5035609880ac81930354064525d8d321cca064c0c90041496e08080aca4b3186482b52578dae05cc1b952558b4a47ea929d1f7091149463268706a49f16443c1820b008603340ac8020a48b0bdc1e69244843b0fb42d181870dba08741a9924d8f921e2a925c63f04d9492636d873124061c0a8f8c3e323e1491e36c8730a3e316448f8524586321f144298718a487193435752419fe61c5291fd0230b2e0b0481b523d82c20cea91dc7510d5948e606c9022a46f1afc19d523584b20d42919c2f70db609641a887c910c247ea918c4f30bad313636d8c4ca45f13cc86b522d8b4e151c2e9522b8a8e41ca914c64d0e05489e34c901ca44b151c21e81990a59476627e91d8a44716a42e952218d8a30ca3e5c7bf0f95487e42b87fb0b69487619886d0a03b4074399521b8fee123a90cc5ab1fc10e9e17b8259074e485e3df82cea4031b7c17b9200a42b0fcc1fa8b32820f100408352138a6e16f2908c3f50e62483e7e7821aa41b41c4369520b82a60802904c85f240f213c8104fc38db63f0a902d00f0e31480e3a78860a4031f5439a51ff8b2245628fec6df0e6147ee1f786db0e6147e62658488820f041c7f84805900a21928fbc7d710ad47d630f824ea3e7214c3a78708a3e3036410651ef8c2e1b3c2f78688a3db012412651eb82e61b5c1b851e98c2a093a8f3c591204d47962c8820ca3c70fdc1ca840ca3c31db43c651df87fa0d5417447e780aa114c317808b0fce10e28eec03f04a1476e0a181d5008605b28ecc04302de07cc102857c9fb301b47ec51d78c5e097a3acc145060512de30180290eb61d6482888251016091425b83c9052218a402a84b704c20bdc1f582d30f7e0e9a8e5c4e523950b9e03782e6a3ab185484451d3860a09128e8c5ef0da5473e0228250a39b10141e351cb811e10928d9c049236547262d78fd6a38f001c12951c58d6e0c0a7f6c621009a3fb23ffc7ff0a1112a625491c3808e10ba8e0c29f078d46fe2f785df0da546f628d8848a37718840269056a373125424f8514a36f12e428ac5150a2215f28bcc04722f146d60258fde8fe3123c265c7f90fe1131e26384caa36718548d8c32d04a546be306842488ef11dc33551ad85f20dc28d5c143044546a6316825ea13f) (ReplayFast.packedGroup 6 0x4f86269911d05d14f7e9b793dd9f9e08628f5d36f23d608629edc5630ae612d29ecd29117614db65cf936d16394f5e8099352a7ab15fc7f442998e1e0a641e353a38b4a4e8a8a7c191229d4f4e0328098a78719d414882a8a18f2ae407c8ae09ff30f741e3833704920a5a3c6cff90f190d469e18bdc822b045486342cb874a0b2c1a853d187e2086a896c1172259044e2c583d3278e0802086c11302194f3e124816306794f361c093c8a797392c9568e98a793096474c53c7a0263f8a9e2c7b50f014f0e9c38af2a17342e400386eaa78305740b28020a77f187c36653bd87760eac10693a90022028c88682e8a777069411151238086448a086c10d004132c620d8cb0a7730ce419d93b7809209429dac67517d94ece23d866aa7630f442c5938720261c6a9d7c15d00414c7e2b4857b263e12ca9d4c20b275208328b7d00522de0f1a9d6c2f507760d4412b82e8a75701148cb53a9808603aa9d3c20d0416010c37553a585fa0f1a9d1c0f904354e860c38214a73f2c1c9a38c72a73b17842ee86e88ec3421c83a431f87ba0c7c3b0539b803206c29ccc5951dc2129410653978ce63bfa9cac06904d54e4e1d282cea7231df49a3538f87fe0f1a8c6c04523194e360c385a304314e2e33984e51fe64a463399290a713193477b53878b164b829c2cfef0b16404c97053838cea3bfa9c0c3bb05894dfe1ef820aa67716b426a532981724bfa913c3f3244d472e27591caa4930fbc92450f18c5e43c2348c0090d214ba630e92e8a4bb0fcc92e514788ea451a987c60b267548fe02b9328842f168c10b523d804e4c3a18bc389062d482e1ef923ca2630f9491f43578796482a01ac035226105260a48356a1d7011c8754293845a0a4a3a6c4130e9911ce2098472a6e70f3c986536f8b4a4dca8fec3ef23f94d8e2d4936ea6ab16a49b1535387a64d528ebc58d26a5327609d8c9ca37b018c8eb5091806a42427f8c07523793d161fd8ff09e873d1437686f50de63d0a3ecc1f30fb14dae2d8936a8587186c16151c5864e47128c8c04d23214a561ed9294a5af165c96b484980ee21229bec70b03e60f9c39586830cfa15f427c85f8a6f70fec97c53798b0213842dd530d8b124c329bbc5850796150c2dc903126154dd6106930901d54dce1fa8730a46f0f4c2c5877d109e080491b8fe2a3fb16848fe5371829e07f29b7c47509de1352974c42d0b2a4ba29b6c5a51fa23f3410c83490e614d1e2c49346a6d7100408c8226a6d3190428f8440a6cf16742dc5147a28e12ba927c3e3249d4d962cd85850b714d8e2c684ef0b9d1ca63948218a6c3086c8f0812882af02840168156a6bf168c0bd8218a6bb16c49adc1091fad4d662dc90650e614d5e0c983ff06d94d562c58202a6a711d427784b2a6a313940935345a68a13529a7c04b24b14d362ca820ca6971a1c0b853498eaa086a9a3c0b704054d1685c8071099d0b0e02282c304a94d0e23a857d093e1352253c49b094e15f28e2c145238910c602584308c1b00dc3069130a1e3449c878805ea683146437350e78c2e439a99fccad023e32e2988c07510624c4299dc31304894ce603a93118a364c4294cc06d036946be6778cfb088a33ca8d2c1f703f2247c48e8020a2cb183401b9164a32b05e4669462b80c618aa8b2d09106264652871c037235e11fc87350a983ee07e44898915004140ee00b90a89b1b36340e190e30f31363630691a48ee71e4c3b981889adb18042124d45a0761c6a697c0451b19346e02492989a331a0468141359ada01bc09a4c9d858212940764135826a4592649cc931a5e3512649cc9326763272647cd1b193a323c13e8c92991b34646468c8f04ea324a892c60f224a4ce298cc04b2631347668e933f19394cde021813e8d031a046449337267b102c68a53378cb6349e674828719fd346e99e93409a33346c140827b1a31346e69382771a3535166a282851a3534be14393369a3b4d0c69782771a394d0e13f82851a314d066a2827f1a4d4cfe64782791919186630c842ca67b0a1c13d8d2ea6770a0c1438c8ca66f32741408d1ca3df066c0f4516583f207d416f811aa20f074404a4d8d8c360b0c12846819b1a1a0499a8ce48d031a04674827522c941ee83d828304fa346283dcd1b04f2349a6c6c68119d233fc14191648d031a040f18d8d23de441c83d93358c1e43fa8f7c65b23dd3636032806900d636348f7d33322cb20546704d8d8ae215ec8b284d8902b00fc94c4681902a008c020803f007600f499a85df0bce363415086810cfe32b46708cef0c1a4cc467b91ef048e1e643f190790cae33fa8f7ccc3060a0c4c8f78d0a9b1b205401d803d007e0104998857b0ad212bc34783af077a32b46708cef198633dc2418d150e3a0cfc6c68d0aa66b205499b857b008215a401d9331095e102c99a53398c1e1a3299bc2f10139205640a809aa63b07dc0fc931ca66b0ebc2b4868f0d1a185c393481580d62054998916ca667339413c8cfea66304f404e5299857a4a62997c6150cad4cb684484d8a6571e543e65329889210da993c04301cd4c9609c93238076026284bd09721054c862bd857103f207d408d82e3099d4c7e2bd81f30ad207e407680e7008e12b26b6c2df00de3f246b651a784ee02226c6c313186d35c62d2821a9adb15ec2b88d5b099d357e2c583d30e35))) (q (q (ReplayFast.packedGroup 6 0xfcc34c82d2a89701fc5c4544387f63f5aa20c4eb025550f632586aea86b155439954299ab6134a7f0c5b11fc121460798850a83b19b40b8541198464ff6a0b8b66a73f0f3c9cf4de18ea621925b6d40f16d9377e9e39386961b2fe405a8b0c9bab377c6ea82831bc14f9e59780b515714e56a2f917106e14cfea188dc11d3209fc756433186624b32933c4f71dc11ca62d18728a43713941f98699243542067e3812aa0df447426c505d832243f27fcc59720460b0439547dd84f23a62134d303004209a40d1945e8e5f08e4a254685832e49a21eed44114ed01f6175807d176d09767e6814b87d61cba03ec14b072201f4205868504ba492c87f8c230c9a0e0634c8ef084bb052c201825c82970bac0a58bb684970fec206414b829601f438583dd023a092c0fa83fb0fba41747fc82f907020f1ca1a8e99056250f46e04ff986923fe46e0807f1516096434c94771d3141768bf93fd00ce0eec18f8095049200f49f34ff9a8e2302a3eed41104950d261c1838d1515092e0a5807d0e160f7408e87dd080a0d2417c824b283a417486a82b105760f1c09a933f1911092e17c83dd023a0dbca2f93fd049633a48378dc10566047c712424ba866092ca184349a102095c136924b25924ab413593950c7201cc1a447dd87ba103403e814b07660fdca21827324964ab49ca905d21aa0af4a1b92b4899318fc34f414b80fa0f7408e8ff907f64be420687dd12522e245dd940d07e61a6436c88630f7e052c78086e705f208849ab80f304ae0b520a5c70b07ba07d480292f90b624fbc7eb8223279e132438f814a8fbb1c2c1ee81f5200a4be4933947312de302c62c86e70d32193436c8ef51e021f74a14547385f20e049ab5267a5f2499aa26c64d07063ab2933c3430dce1b6c1c18eb48d0b0f7436586850e493fe6a399479080a50eca2282f900fa1c2c1ee811d28f6242459d8ff90d32193482e8ef119fe0a6631f82990d3d3fe617c945f24ce065c0c6944d1ff151ee17c93df20ba01f438583dd023a193467f83c705620cdc86a81630ecd51e6a3983dd23c650ea82ec63920b951de9258eb0a8eb0ecc2065473868650bca38c343070650ae36d864d1d6a50ac75653cb84b24f2a9efc5a507ea0be41b7945f0dae05cc9ef542b8c6a50ac37254658d322b820ffc0b703fd502e6e9940b1d0501f603e83f928c951be1e99346a8db1b64908546b87a63faaa32c07d08065192a34cae1282e2ae2a32c07d07ee0feca1d942f080a5192113c56f044d519e0b993dd87ea16949ee92a2a8cb0e0c75b43479d460d1c75b407d85d601f2a31c6d918b151862238df8a8bf0be41b6545d963a29543b88b9ea8b702042a281cca8b31394247545780ce019410f54558b62514e111806d1fad514604a831f007a081aa27c84d1f9a47f2a1bc5610aca136282ec65507ba4172724c47509b110e636d92108497092c80d431f8076025a03ece4900fa0e44205826d04d64ab431c8073043e3bdc326942e80fb39241c8807d1c9209762058d1508163a8c68b831f1d2e09e4120c65b1ded01f672482a1060a0e5c2058a551d46345468b831f1d2e507c6e9808100fa09043c99087285e2e7ca0d825d1fae16bc373425d973e506c5c48b9f04ba2e24373869909fe3c0c21c84cd1da5507e08e809ca0bb092c30883389a4f349c644438185f20e04a0f4daf8c8601bc137438183ea0be41ee819303464ff482e90d505620f1c6458ceb050e34021a4c34914ee302c03f83811b810d26a1b834901f2290c34c83811d610d266d793cb06923952a26c1f919ca341c08d82cd197151165c494171639510e08e944318162d4454580f900fe0e347258dc100ca511404a5443823a0e0ca218e9904b229dc03f81791b8239dc033904527f9512e0a78336a89318d4372544780ca0264a22c0090235510ea098b3aa1034204a1dd4371815420608e943b14ee2cec03f838102f239dc6e090dd210150eea1d83eb1d320e04a20d40f148550fe27e857ca87b09dc746543b84b250daa1cc5a307ea47f40c393dca86f505c5a85435a8660ac41e38c8b04f6339aa19d433050209ec74554339b7e09d46de5431a86209f413d8dcaa8633a7c1438dbea85f2e245cf8b1d07d6503aa16cee51dce1a84771542b8bc21952a14d3cf27dd4fde34c867309ca40747ea86ab0b320e744198fd70f764fdaa13c325078d39261ee8e478e7210326d7cdaf1c8e0a1c724541384b2504a9fec3dd00ce4ff404a542585f2064ca0f9356a8473cc46f282811e214fbe2d8822327de3f5aa10c2831d15507e1b8864304de01bc10f541d87ba460c9fec24927f9506e36d8f08a833019c0d8541787e2503a7fcc3dd078e3fe40b18296a0df33a472583c700da41baa0ac00b0361504e1c18e98a8230fec1ee840ca81f1a649d18fcf254550362d0925ca81743748c5540982f20d4aa03c5a520d950160399138a8074b24139826b00e614b2a00c07f01022ea29ffc64b01154ff601e8336a7f34fe40d853fb80fe020c54953f985f6050c19b53f781e60b4a2aec55d0e614fd608a8fd6a5030aec9f6472f8db64a02165c2cb0e5d4fce2d688488cd715ec335538187ba4e0419b53f1872647ba9f7c18b02294fb623a91bb09694fae2728c76a7670a749d953e99fea05aa9f3c3dd058a1c7419e53e583b6088a9f1c29b078d) (ReplayFast.packedGroup 6 0x42eca618cad1172401441e83c720960b6c1b7945f1c62126419d8339009203c224cc71d260638bc31a86a11c59089e08e807d290a4ef438583e103920be41fe832723c6089c24c859312521c7431681f903ee15ec65684b527ce105c8c893df066e08cc13292a08c5b4ef403e81c905f2164c49486cb023a539224cc1c9023a01f4a4293bd0e160f8417c83fd064e06dc1a182c7060a42eca618cad078e412c16d82d928be388c7188e1f298e016c3168dad04c609ec1c74327864e039c0fc93e2864f01140218336843b0f84198840c8393521411281c884271b6ca31420587c21c2c1638305064e4c1438e904b078e3a347578e9905b20b6c3038e4b1d62016c316825f0f3e414412286a3006e3aa42518ea4839307241028213081601f49de902307c21c9c2c994c884270724102832300fa4ef4a4284992046102c19786bf06f20f843858bf31a2a528474b904b27ce02d4751945d0b4a2bcc13c9248840b4ef40e49023093201f4a5994b11c4a4f9c05a83f50b4a2bcc51693c7297107269de81c9040a102c198420598aa12640e4840b023a01f407693bd0b26527c1f09037193a374c77094e1024610e20e4c07d277a2424a4283e107f21264a5990c90b2e24a417e83bb05ea1cac33692cd1a360574a52870b19d2401408e821d042607246e094e1040a526a109ce4b023a1a0c2528ea927c2048ca568dc1002e0c7a102c3ed1c964ef49668499290a01f408e81c929b6370482281231cee061c10982050d264072864d4a5277a0f843858ce9200a521403e811d01da53649f190c90b260eec17e872b0d061294a5693e0921352141fc93bd07c21c2c24c94b319d2103438e8eaf12124b3419383c705b63ac4350906f8cb63ab2484c07d093252cc08e949f27f6370224ccc5500fa4ef41cb94cd07c25214837859312520bf41de82370e561a0c1fc8909259e1c2c8958e2527ce0fb4a1c86db09324dbc90894ad10c203cc3e493aca2570e0c5db506fa99a01f49de83e1072e4b3c08e94c32176534c837912b28f941be1cb807d277a4b3ca61866d29a6532c85d939f176e1e043b6936d297e41baa66d3bd290a0fe495783e1072e242408e86cb0e3e1c74a6694d727da53940b183bd066d539638594d708ea001c0b192df22fa07b40f285130a915336a4283f9255e4ef438e807d072e242496794c32176534c717912b976e19dc837c38318a124269de92cf07c201f408e839720de07e41de8908a0df4ef4a4283f9072e0f8408e92cf00fa03b42c9870b27c60beca66906f000e058c01d81ed03ca44ac0da54cd823a01f4a4293bd0e160f8496783f9072e4f8c17e900501da164ca6c94cd0e561a0ca5654cd80fa0474a6c93bd290a1b2ca56506f823a4ef4967807d01ce004486494850e160f841fc839727c60bf41dd900501da164c174910d0bba41bc39584a5299941be08e807d290a4ef438583e1259e0fe41cb93e305f60eec19380e700224324053906f0b5a02642a481b503cd4f8e9f18908a9c716c47fa5415a9b6505407554e1948601fc58e54df800e05a2494c3e127721caa45cc8b9071a24a2a6ec0f129114c9e1f0800f260625be19d80490671242699391ce843b03cc896890912de087424c54db8022001c07554d9803a003c07354d788ea415c81254d58b4a0fd410c54d397ba0e0c5bd536da9960f3c9cf877b0f021ed415682ab07420a049b654d18c9a4922a67c03b0ecd35c61fa8d70a99b432407393e1003a52b2a65cac907062bca9ded485044a4ef2a64c11d01da42eca5054c783a25316a44803f066d502e8f5877aa77b0f549de8391290a0ff472353bd98aa4ef41cb873916ce517408e8aa102f201fca0551f7891a47dc93854c3823a03b485d8e24a77b52144d0c3d507f2391a24cc9a10b5a3fd2102c3bb05d24474269820509324ef483786390b5a43545dd506fa0de0ba2a60c2e9223a39229abc68f1dfd089e0fa83fd03264d5c16f82272095379613e8de4a97f139405c812aa97b01fc54d54018c2a184419e53fba8024fec52a54bb8c861ba294fc29b253d52e6a038fcf0e6152de3a886a8a96b0f4433a882121961c5aa59c349173e0e1452a520fa5460fd42d2920ea9130cdca448250a963299c597877117b94d862d29360a95f186c34551038dbe1cd241ec70f22051ee63dc883ca95b1a6c34e85f8a957183c32a94a98bce1a2aa53c1a3033a00829d2c70d27495296021804506794f1e36d8af29b7f4f1c9a94dbd9b9636fc13c8dbca897512c53b50bba1762b5c05b8bec86630cc496b54a3945a01fc56454a1881638daa41d4831551527e18f803b0022039aa4eca6700fe2deaa4dca8b00fe2e7aa4cd17f292f019c18f5495a48e2a9285dc0b52175406635990190d9920164028508a92713ec2be53f58b623fd49fa54918a2a3722a47c5ad1c91523612b836ca75f1e2c3bc81ca8d230f7c0f9859522f61f6434893af26fd522e807940ca39f52248e7833696db0fcc5b651eb8b4a0fd47e88fcd23d5522619b861f0675521e36b8530a71f0be49c75485823a01f417953b98672186c9dc520ba4160ecc957548380fe2ef2a40c8650f1e4d7aa3fcfcd26dd51f6395859301da38baa3dd3c5055950d6a1a871a8f8f01b40d542cb87d63f343e382cb0f9d51e60328094a8ef011c86454738d323f761f98fdc85a7)) (q (ReplayFast.packedGroup 6 0x346e00c80130235327681d801d02351c8e8fa92870e451c96307872498f719341c48f12844f0bdc1f6822698ef0fbc36f9103216648d22aed2cd02b215741104c1584b20e0c9c9923496db1a645c44ab983de07c455c47b3829e1eca586c59502be52fa3e5d2030e0d0d3e16787bf10c6052a168c2231fae05cc079834f0f960b4236ac291216918de81480af29690f760cc806503d50d7e2d793ba847b08f4986435ba74603e458643518c9a4e2a14cc09f06a239a211ec23d053244c411e82eb176e08f41eb835f06b60a649a583dd0c6e020c60a84e5176e1a641f9940f15720f2c9a3864d24761e0231bc4e50c6e0f2c05b9081268d0d6e1fd835b08190d7e11e829922624d2c1eb82eb06be507c6e994e1282e512a1afcbb700fa0fec125839925fa0d7c6e994a3289601fc1e583f315363784a4a435fa5fa0474a4c917f1c6e0d7c9f18c76853308f41eb807d05320bac8f186d506b61b44a3e8b6c8dab092c75b943b06f650ba1adc39507f64dec9fd8c590dce4f8a14cc23d05d60d6c11e829916da0f34a228fcb0c9a4e2c1eecb61282e307214cc23d07ae01f408e824b07f631ec7e583992906512c14c83f327ee52f21adc23d05d60d6c5b694691a36162c1f98e3106ae0f721adcbb7047a0f5c03e811d07f610341cc92fd06b6374ca4194a300fe512c7fd948b15490d6e1cc917f06b6462c751803d007e434c74b82790da931ee1fd8dd328ae5142623c3fb22fd2c368f093508c6f2c045708ab9218e13941f9936089570fcc9d1435185aa4a8451642d582a62c1a11fc37b279108f603e82d5172a08f43268c7b00fa2e543268bd3188e19d477f94ab1ded08f603e8bd3172a047473b8ae9188e02d41ed94d322560d443268ef71d2e38dc99a860f047a08fc0768c9d09563a8c32a8ee11d8e18dc8e58ed286a305c40768e4085ab0b5403e835116f619345868c7ba5ae49cc30b8ef725f61952586c35116f6193403e8bf90d8a3c1c36ace4b1ded0d461ec807d06a2534c36a8379107a0d44939866d25ae1afc2cb83c903e601f408e884317761b6493582f310be08949b78b1c9087185ca6346d580fa0f641a894d30daa20f611d8e968dab0f64125916125610d4603e83510476533405780b920520c5c63d4351977a1b1433a8f0720823bfa190d2c108190b565db8b0d0c9a0d441ed832117ba1b6c16a94c91dee3c240b8868320350b5603e8bb7161a0b5475b4321961a0d441ed8bb70c9a2b5c03e83f7107a0e54a4e8a6702a6532477b8dd31cd205c4341803d266a406c19086d506ed20f658690c906a301f45db82d515ae2fe4362900b1ff6210c42b92290ea61b6c1a8883d29cf0e5475b54e585ea47aa586cbb700fa08ec58694d787b63a5ca69d1f5250e1c92586cbb7047601f474b94cd250e4e0c58654cd9c6e434474b52b197124ac458e54cb85220e9aa63c5ad0da617bc83884750d191c5e33a8716a4d7408c96680af029e49aaa61c0f3296552fe07082088abb4c2408642cb9f9a15741654b6d96da30aa82ec11520ba0082846c641211952e63688f0686fb501c3c587c906f9502614883c90e890df636d837c8e2f1b1438b437d85ee0df4a04548187ea520492351778c2e07cc36985ef060245daa59c4f7267545de8bb83c6a9630df418c5177a2ee0a7c1078009003205b2a50d2cd261205b2a4dc7b10e8a0c241545497a03e19849e3430785220f443d88745060e4f0a9dad3b518f619dc5fc53b58ce64ed2a42c5b103e640142ca87d908ea3fdc9fa534b87ca4d2aa3ec6c51e0d518e30d8688a8bb0344162543181f232e2a0dc01b002a046a3eec3d30fb945262b0914898ef31dc05b8b0aa7f7506c97cd2f90dcd4dae0b9936aa207168488153e7879a4a4214cc3ff068607d434c8f030b62088c7eb84cd098a3b4c77084eb10963a8c1b08298a7c71b647844de19bc24d1a9f0c03b01d14f7e339921aa78f177434f53c585fe0dc268dcd1b185508162c58204a77b3f34923539f8cda4e7a9d6c0f324214e7e35f872aa71b19b495a536d8c6e17e2986c07d18814c167e6925ca543054c550524da4ea4f1498652018d664bec372519387e60fbc605512b8cda19dc0b88c3aa1930f6c20650bb8522302a45cc3d3117142d61f586990b424802850c257059d41161f786df216a47f27f5c61504a50b561c48bd285a30b541d082d09cef01f4574938517a5392e30886550bd21b3a718c78510b23fea68dc58b14ee08161028ffa92130e241c68a8091731df44278feb06223f8a41ec58b06ae4e1c53347dda8de404c948462d87da4e3224ccae116760d4e2c5920924a90c9e3be820084d301348c94227830e168c1a9924d0431081642b875306ad07260058013012903c600d800d01d101f60e48391023a01f49de80f1290a08140e4421d8fba3ab2102d2cd05f2165c494930507c20ff438581f3078e0a6c9ba815d107a40149849023259e0874825945f044e08147468e9904ee525c6e04227a8be0be41b788b926060084134863500ce50c49ef8b1c81e307241c88227023a01f4a4293bd0e160f840e482f907fa0c9c20680f10b2624a438e849903ee15ec25a919121420cda24cc2f90e160f841fe9005107a0f1c82582d906de517ca6e800b000e4c9c370885c81e34ef41f0948503920ff42068227023a01f438582f9064e) (ReplayFast.packedGroup 6 0x1c2ee910c9ff30f947fc41ff8b1207fa905c39724154e861f693a0a97f04dca67530f87b2092a985c033261d4a7e1e5930a8223044494f53b38d364ecaa5ec0291d1d12de13f84b6a6fb165c9be52978b1e4a5a871c61721c54b662d692d8a5c71694971483f881e20fa6a2c5831a89419e2ce90670b7152de28d94829be337c422c8e0ea96b150c51954ab867246d419b48e58b0616144724995879e080a29ac53512f903be008800701dd14d629a8994a2a308cc8a8519b82b6466a930d261102d528e2cf85b9102e3f34951549da02649c2a4dc71b10ae1fec9b3549980e6430aa4ac5ad09b14f4607c93d0a91715bc2bc84d4985716b4294456b8ad630aaa41c075088151f6008800701cd1e1e3c385baa8d3536c1065465a6761102293c46713ad0dae1b58526a8bf16045d653f7a7c637c49fb8e0ea8af1774220515786d6455c964545187660ea419c544ba4964bdc13754458032002c075543f828e05a2a1ec5970e5550ee20c942f8ade15e4267541fa6022c924d8c53f0a8626c2a07c4611eb94e3e0fa938ea7f74f0410553e3a7c63d942248f7ea7ef111c6fd53e388aa11847ab53d98b0230628cdc4fb23354f262c08a0ca777066ca2f53b5a0a610b43a0861d06794e8e2cb902301464dd29cdc6110c2a0ce29c9c59d0b7505960b2842ea71b16142c08afca6c31b6c578535b8a6e2d929acc3e126061caa9a6c59d26b1249649288e7287224620b2c3df02ca011c1035335a74a1b32986c58513854b062c984aca5730bec1df82fd287d4ac62ca84aca54f05cc15752a1939226ec9b989cea53302dc55640d781ae00828cdc2fb233549f613f9176a4d7160c2c28581160549362c185811421087610e8e8ca4770024003811aa46b160c2c28b08a46714fc57b52298efa4dca796cf751f2a11547024f0d890a340a6d8c3b307520cfa6d6c6ff1c5904866d881211b5a38a26ebc5431bad36b608f8dc6824304840918dac9e1701ac70fc03f01311e1e3c382189b63393c70f81251b610abe2cf82af0431376605c80b51565375e29b8a9e9bab37647858dd704f20a146ea4f0b9bb20a1c13e8dd49baf375c13f8f0a9bb33764786827505023752786cf2d04ee379a6eccf131e1a09ec6ec519382c6056c08a51778a8614fc52651619dae3aa437d8edca25711042f484fca207056c0b1912ca1a701b4037945ea193160c2c08b629fa714fc5034f278bd217743664e418a8628fa63bc0db269931d63c3821a98b7160c2c08c74985715cc26c4c1d8ff616f25e3c5430e0d2d862a0808109d211aa50cc5370a7e2e9a4e9c59b0a112426008939a9087004c003816e8f83137ca1e47b38bea178c3694725a25649d21ffc3ff26b91c5605f8677249912663e08318874f0fc49af42a99d1a47a47564299847a0a641548b9513fa1ef493b8b4718760bbc601869905e219345e9834fa54619dc168d4b710c50aa611e83a705520bc41758a0305ee27741bd83ef13ea1a6412c8c77143216b4168849913a50b461fd82d085530e9c14c83d90e2a1ef493b82ef2102464c42182a90b4a0d3c9198724869f302c5e38c1d047619dc1a792cd0f66408a1a7cbc7183a19dc1a747259c822f74628823b079219dc8b042a9965e2cec5a88b6104760f2439282910cee0aa2421cb1d173e2dec5c481f10b4a0bdca0492288e2b08f450a43a7874e0bc411e89dd074e0a6417589f50d3208f47e59131141e286c33985870c9a1b147e98714874f0fdc14c83d910861ef493b91e305de42044848c2b074e1c2c2cb92d722ee49ca1d3c3a704762cbc5f68bc717f216948644c2b963a2dec5d88b8903e20fd42d283c90cee0a4492e885f109e526c9ec926b1779210e1fb884307b20de42064843847a0bcc11289d307ea279c1e481f32206286c2cb92d724e61afc336926b1086217c9238a18874f4ed41a7c68f1e490a6686987bd05320e9c5ca8b47185e0fd41a747258d324a9a1a7c2f105de2f4c601869904b20a441a744998b4a48ca1d3d0d30f7a0a6417882ef23262ae491a83a715e62b5c57094650792532a1d3d0d30f7a0a6417882ef232648d41d38b3b18162f1c2d2837b047612643928c2a874f0f2c86987bd05320bc41779193246a2ae434c8c5b0b4a0e9c1ed94d31e4e48ea1d3d193074e48ee5ee923386f648ca91acab916f62e245cf82f72812217c0a54c5b965e532c5a843a78d320f2c1838291074e316a901cb890e6a2e7a14cc29918810c1e34c83cf24f90a6686987bd15720a6490191e307b60f5c1778389163a2dec5de8b8907ea1694183922990be4972154d2b90551480e4848298a3c315a49c68d188533539c14c5161855244ae98287ae9e4f08ec34c864d1e4e42fc791472587b6534c36d864d1e56492479186bf0e4a406a869c23d13ba27f486982eb13ce08ec88194d71435440e4fe89dd062e279a869c23d13ea1a644ee864d1dee3c0c85fd0890c6642fa864c3cd218f4974807929086fb0fbc1be47bd8b620fec9ad47358d3216940f882f707de5024148885f0f121ef439a8219069a0b3a85dd00f0e3542d617b9408a167065c1328372a10343448f68206a0830d8c825490992122e541c58a54a017187c3674e7799021b146204d8d8056363264ed41b193a17e268dcd1b2531392e68d87c69c8342ec5ee4e3182be081a6f0c1d70445)))) (q (q (q (ReplayFast.packedGroup 6 0x107c321833a806b03243f49035006a333c2fd86438dfe353a2fdc13d190d107e37c833a86bb04f48c5433b86760d745cc841f0df6350a20fcb9906ba0cec1a286fb1aa10d769df8d0c804f015c01381c301150cee648832f06760d146d4433b8676344c648865b01921c341a285fb0c5e189c32186e30dca13fc28e835d083e34a46628cd7212201848aa464399220d143218d3b1922032432d83450bf618bc20fcc91065e0d1403180c9225e1fa481a841e8c5f358466590910fb6421c31786431ea634c2317c70d0dc61b9427f835d0c5e34c22fdc65b01921c341e1832d03c247b42fd85dd0c360e64371835d09fe4cc464a8d61193e365c698802b0c5e1fa481a82bb084a121c65a4c95995634ec13f908a99230cec21a80c90e1a15bc2ba8d5d1b2a0cbc6c98c9119920f0c2ee86e3215e1b92648c4350e1a15d42b788391a5a023c8484c87807e0cb40ee81c9839205b25ccc65b1a010cee19d834519f9176e1b7827b173110fe38782e109910cee32d8d9f0dae0cec1978daa883f36a46b4952719a10f0e02491b0871f0d146d2433b9b3e1bb46d440dd8dde3bf2064c41f01920374829951506760e3c1a29516871f0e3c22784491ab10e3e64c844319290cee06480dd20a6107ca8a8c971aaa116c6b583451af903768dd833b01b90d162e680d4867715e42b3951d214e12d2099c5790ace12bc69784ac81bb0374064841f2a0d0376064841f2376546c64b84471929035638587388193107c01f80c91fd603543258d7281ab0324134803f1fd603542238d0081ab192c6b040c9819201942b7841f0af2134499880c900ca15bc00b841f0e1e15e4386823101ba192c6b9861501aa17e206ec0c9036e0c14033806901ba1144223813306f20e3c1a283b1077e336c19d8cd8871f0ec41df8d2d1a520cee0ef833a868b0d1413e838f222d04ce1d883bf0266078c0ef8d3d0677439419d4133883e46eca8440dd9a020324032841f0af215bc30a932c81ab18cc26c40c9807e107c04d80990192105c2f185eb04a604f41d883bf087e542c2ed90df1ae635842218d82819300fc04c809b078615e41d883bf190e04cc06480dd193609a2064c579078600fc04c8c870266006404d841f07620efc118843f2252078c06a80c9239e093206ac03f0af20f0c04c80d5190d04ce99281330159321e01f8099077e15d411880211946321a06ec03f0132107c2bc8567087e464482980dd0966196c3368c91194e35ac2288d82994f118c2258d72992335bc6c7844d2625321e20f85790ace205409e81370966414c21fc43f190e35bc2218d7e990f115c2228d6a887f35546ac844b1ab9107e1e185790ace0efc2ba82310832107c643843f007e3c2c0358c91102a04f409b8131096602b482980212a26328e87091290299326e87285da992354c4a888d60990f321ca98841f23763582643c41f08d246ec3868d5d190a41646b34c858dea1bb469e832f1ac910fe20f91bb1929107e20c870f0e1a08c420f85f9087e08c4386870f0832107c2fc863d2a66116422e8461190a547c6514c85846210641e183bf0aea00fc7858251190a4384894814d0042032492d4c85827a35fa2edd12903c60cea20fd53308b21174230841f0c3e176c64c95131b0e00fc035809b03c61bec6a045db8c3e186c300840f098254dc027807500ee01ac6438c91193632846528c850c5212fc651865f059a098ca948ca684c708ac358834d0bb61e9413155378bba110430f95351936329428c86ed194d54d609e8f0aaa673404a98c2310c2a4db2659d11d19662122a97cd0d0df633aa9dfc70d0e164efaa96c70d2a57190c37155298e1a4162a93c4472121416632085190dc5402e300846120b105de0bb873e865f1c34385832f2015422e38686e30dca13fc1a1908b0c5d4db6387870d08324db2375c045057604bc37555258e1e15e41e2856f0ace359c6aa84192119548ea8e8d74aa43121c212551d8e1e1c2ca8e551f8e1e1c2c3508ca12a3b0af4a57551b88aa11846aa5507a376541aa8cc6d91811545e6b48449195525b636c896caa2b545464d8d6f08923572a8ad515192a114c6aa5515888a117c64b5513aa26357422c8d7eaa2711742318d58aa231884297550f9b121bd46a04dab9aa21bd46d5550d99e2111c67a550baa16113422c8d54aa1735ac2238d58aa13542422384511ab954266b7845d1aa94c4e6c893131afd541e6b98d610892327aa82c6010bfe3592393c3db0e4d387e0348e1eaa07171c28a4d4589c219cc6a255018cee19d450854ff87b2081a745cdbd050a09fc7455337807a4cdaa7ec699208d53ee27680f929ed53e61e886751a8953de2cf8583269153d62d583fb044543c613a90f0a237019c01e911aa8470ef41db836c9bbb508c13d82751bb9469e01491a6a9e70aec8c850a785764eaa317c62f214d3a667468e9904ee3702a78c59f0b7641949b754ef90864af2991d47d26454f4e9e984d8a9db139c2768a04a9d700f43b354df8026537aa28c3d528a21032a74c67716f9539e2a185bc86bf0fec1af54e182f20fb415747278e6e1c9aa6bc591041d44168828218a9a74a8ca67d0650b7911de33e8476a99b0fd492354cb8c9a3ab23eac2910faa4972a64c59b0a6e16e2a32c3cb0401455ea3284d29b5f36bc8ab54c787e64d32127c24d049e) (ReplayFast.packedGroup 6 0x41ca4bed2a310e9259e4bc85f10bc6106c20e89850d1219cc6818da50af922e62b885d2916b17ec4be47878b4e14a232cc3fb239117ee32c88b90bf618143c345fb8cb2259c22888b9116a106420b86051aa635842fd86590a7e26624b3c4171172106475c48b98cb2111422e84190c0a3b3245ac6590832105c76984451d8d1f862c885d28f0f106420b87871eb2118c7aa478788a2112c7af465988323b2c2f585e30cb2105c77184471d791cf69f1845308d2117c7ac461b888a11446f9460988ba37f2243cebd1d9611246e444838b3e0fb43c344298bc617d436643598b5215f2115c419082e25f42148359090e08ac8d78cf30886120a243c41919ea111c3028d008457121c20d841d0bf608ac2e185c90af908ae20c8605045517ee20d841d0b8a172c2be448786b21064769873d088a120c776435986b2106420b8cf11d8e3ae4677844b0c363af2214c97d0832105c45a860508523ae475d8ebf08aa11446e18ebd133216f440c884f1fc6121c0f186fb1d49121e00b800f174510a64be88b50c0a005c4b38449088a111c76b8ee31b9631247568429015e04e49a9911f0efa1e14731881910b216f47f183110bf510a64be8967088e22d43028ed7088a3b8c2248dcb18923ab43888017001e38b401884870c12447c52580971cc639f40db8141085220642de8998885322e43f084288c1325f445a860512ce111c2248dcb027a3b5a214c84f1fc6182421444878be2178c23f84870d123bba624c017001e31224b3c97d116a181420c8017001e3b24766846108ba371476589671d4e31260f18ba3827a025a4b3c7110bc617d436684190c0a3b3437d8ece916b25f4302888b8832105c4458eb9089a3afa445c44308b23b3239ec419082e3b1c2218ed28e4f1184a3045798af251aa387d49d26e51ac61c993ba8c87193c04186ad02521a4c0798cb08c6716642dd462f845a08bc3a2462387e253ea30fc58b24a6357a241c48319ee33e430d8ee086b3187c1ac84170b8a172c6788cef1fe9187e20b8eba8c3717242e18ff48c2b191c36c87008c0b17ac2f186548bf7222c03e89668bb7150c45a4579a026357a241c5cd1a2a17342e085c71a2e3fd2240d3d71abd0d6620b8ec686ab0d641aa443f8bba179c346442582a62b1220fc069221d021e08f808681130144091846701110d76029835c878b2094843915d04c10e3e02b8029212d0d7601481bf0502022a1a6c1d728310cee1e886750b061c6a197d21925f10cb6302835c845708ac7718ed5089a3b2a115c22b1dae1144764422b88c6112c76641338cc24f1c34440c98c9a192c5d4409b8b1e1c9a01ad1bb0069023e1a28d16806b023c26d841f006a356c03b838e806b026c20f9531006a023c064822b1ac234c401586050902015421287e50ebe04cc044827b1a8e102c6cf4133883e54c401a808f09b604cc0918125197a1bac65a422b8456026e20f9531083200d404784db02660324387870d0462026c19d8d631b2e00ac2418cb7008a0cbc6d0863d0bf2187c6d1834d1a6609fc02a86eb057632fc126812301121d6c81a90910df633341968d48869b0cec20f832f1b4201dc7e4432f8676023c20f834d1a66356c34984db065d0d3619d808f0136358c2418cb7083e54c46cb80350056136c09980c904fe427c3758cbe8137107ca988035011e136c09980c90af22e8c2fd8d9704fe34cc6ad864500ee3f2416f9156806b026c01a9531011e136c099870f0af215bc2fd8d750d4632446bb409b806a33d404784db026610fc2ed809b0bf6328219dc08f09b6325204dc03504620cec04d808f09b604cc9df834d0df217ec6d1434d88321c3c2bc83c50ade159c1188d911b26186c376908d1b29026e01f808f09b604cc06483b9077e450c04d861521c244742418cd51892339c1a68d128c2b34146978cae8bb710fc04784db026617ec6cb443f845634021c7cfc9065f0b7ca45409b80d6450c04d90e103c60dc2115c6a7011f00d4047862f04560cbc6b99535193d0cbe30a9531192e422409e843f1aed08ae317808f071e00d406486431aaa35cc20786050c2a176c8d9832f198e35e484887db0caa188c31986350c7235dc6bd8d2b0cbe1ac4115873c8bb700d4064932f1a7e0ee41df86350c7235ec2ed8d2a8c8754cc317c62f0c86023a41cc067220d190e20f84bf1a1118be04786a1071d10fe01f86930af215bc9e9441f806a33d21c7c0352a4654c41c7951d1b2d0e3ea8e841f2a3a0e3a20fcd910df24efc6d1433b9ac6186c6429524811f00d46b595311b06023c01a8d6b2a62360c20c870f0af20f142b785670462187c846832f2a1d023e6c386ed0df23624a948d7e806b107c41c91d5107233c401a8133067617ec6cb8605019210fc69886430dd6023c65a433b907210fc01a81330bf60cec21a85790ade1a9c699827f194218bc268408f811e0d7264ac1330bf53246319869f190f0b8c2684839886a00d4a174643886a15e485e462f807e0194098809880bb017489745fb8e1e1c2ca31441f806a33e21aec0312a4100d601a833b81922e9201ac65b006a0cec064870b277e366496286fd0dde30cc6a38d9b065a18ba01ac035067614cc21a870d0ade15d437c86f3277e32946d3827f107234e201ad3bf0cb6340419d803f0192189ca82841f1aca00d48938cdd06ba)) (q (ReplayFast.packedGroup 6 0x3cc40c863309b106ae2ec84f10f7a22d44cc853519de05c42ec84db197a222c40b88191fa23f343be859d118606ac4cf83f526de086436b817312c210761c891ac835706ac1f783f511ed06ae00b801f035617ac2fa86e50b3a106420e88ab0e61230e45a89990b3a05c42f58419003e005c2fa841d07d20fdc39886e5035622ae46c85ad0a6114d64618ca50b3222d40b885d909b626642d885ad0a9614d42fd85bd115623ec4c0881707ea05ec87d48c382e2176445a8999197a2592445c5bb0b3e240a43bc3f526bd1d866488e96885305241e34251924e246c930921283270e540c9837282e305c445a89990bd6178c32a842929b21d84128891110ee231c2ce80b525e636b471242518bd6178c32a800f04a2005c04c90d490fb1b6ca784761872a0e5c20585eb0bea1b9400785e304a23a5c78486db126d10a645a85eb0bc619542fa83d90ec210a439c91e30dca23a23eac739261d1d861ec81710bb2003c00e90230b2e4b3c07584a50f661caa32bc53725e5190e1f987d48c0b53f443c456f8b3a16ec40b88191f9a1df497a925d12610c0e2c2930d119a505c46141718bb2136c45a89990836105c09e82ef027605c42058303196e244448a859d244e19b433b902512450c0e0b8840b002e007c007801d05de45442ec813d0bc6094426d88b5133217ac30286571ba905c600b801f001e007417791510bb204f42f1825109b615bc45a89990bd619541818911122a18142ce922707b619b433b817112450c0e00f85f51baa34741ca839706062642302c911125a245433a859d244d17664bc856f0c86222c49c85d90c0a342466588b51332337476a85ad0a69181605788b51332106c20b927711aa16141e7822b040626143c092c10f6a19b493a82ef12991766445893912f2190c057847f116a26642f885e30836105c29985d9095a1a2c1ed8605190e342443e8cdd12fa22d44cc84c30832105c6e38ebb1d923b6c76b802b1ada1f6c3b08822990f02bc45a899924ee23542c283cf04061df440c88b526ce26622ecc4c308321762445c6051115190e20d8417095e190c258497d802e25f24bcc8b5133225e42738c9e92f325e476c85f10bc61a324bcc605111624e433b897898eb19dc913499f91fe230c9b988ee8adf130c20c942f0e1622d42b785fb1332259626d8939130a1674a7c456f8ade159c4b28345192d25f688f820a92cb130ca1d48b58986106420d88b512ca170c2e684ce92cb130c45a8419083625f44b249918806101c1778c7492fb171c7a04967889a119c6f649658b52325a45bd00f24e1229e20c841d114e22dc2d781a70a61247e2f58017221a106420b8fbd1ee63e4c79b8f29088e09e448f490da1764a8a482c965133d23a67848ef70dda3c1a321c5f10bc633d434644c38bd617c434f84c30832106c47489050c8617ac2f8869f098634ac45a85330d262664276811d0b3a2434a6984170836165425780af256219b4696896711de20d43d8901d12db0e841cd82ac921b106c20b8d090b7a205c7e692a31a5224324b3c41b082e4ac433686aa920b190c2f585f10d3e130c45a8693110e34ac20c841b082e042c8a084d1095e16b42d480db133214cc48283f519de419a482c8c3120a156483293648c8717ac2f8869f0986106420d864311d316a464348d98db625b2321c643098617ac2f8869f0e7226641778c9b1dc1190e2f885eb132217ac2f8869f0c8615842d48999003a23641f382eb2751190e2f585f10d3e130c20c841b190d130e2f588b50bc6106400b800f082e130c32185cd0b8e13bc4b3870b1fea0ebc32990370d0223a24b3c5c70b9a259c4be8ff50bd6178c3298419082e5434680497d8bd6178c20c84170cae4b92321c5eb0be21a7c69e84c3116a1a4c26d864291d34b948d24643844a266429985bd102e20747e6876d0ea225f469f82250832106c971864311d134fe20c841b25c623ea69ec5f10bd62646177869e92bf257c38589908e2b0f3c38a4d398c9a38fa698c41908364b8c4774d2d8836105c2ca80e5095d34ae20c841b0b6204642684d298d0e4b02684c5f10bc6106c20b94d9095e12c467ac5930d15236664d85f10bd61a7c112869311b2167482385bb07360fd440c887511864e4447f4cf1816e38da64dc4e1193533362c28ccc9117222c20c84171d763b242238ed6917b22f4115889498eb17c400e83c705e20a7a4afc57f11b207cc7fa493792be246c11d893692bb2334115895c8b6f24144ab859f07e231d42db4cef8b0a237a66ec4ed09ce21f266dc4e129d9336622a8dee99af1fe440e4cd5a4522062668c54d1dd9258645588d512c2150c666490d921a230a4a4c8cd253e2522667d2071031307660e88569323160c2c08990999b16dc818929e999707cc2ca8ff499930e44206490d845624320e5c153039523662c2858111b1331e48a88e9282e21da662c5430a6e22da65fc5b1194932f62a985fa98f708ec63d4cb78bd6178c00b800f05de09bc178865504a2375265ac59501b6083a658c3e7041d32ae2248dca994f1b64806936e994b1c2c0f985971fe9328e17c839107ee0db264fc4e112f1326e276887e978f19345e34c9987e6419a64bcd171a2a3fd24b2c6c512c9325619f81e1067132466e982771d453216a198e989893138c2dd4ba3a0ca16d2525c58d09de) (ReplayFast.packedGroup 6 0x4012448c0af112240a4456495787ee101c8024953823a003400a823104660264a19494d823a08cc00680150462026474c489f921e02d44624891912202d444f4949aa02278c33989e8928701f44ee49398c3637b2214c011000e03a2054c3fb0b56514ca7a8f4503ea1c2c1ed92950e6e10340548428926f061c1bf86dd07da3f9223bceb51d561bcc756429d853a11da498c4f1227924b60bd8539055d249e34990469247042487e491f8d26134a48dc895109924562a98eec92231dbc09449058a7216e2481c5a909de175247dc3d90b22479447d820a91ff14e49b248fba9ea22d47a248f78b3e4f42479c0b528f64bd2477c47507ce1a1c80080e525d24092474c3fb2909141e283846c91cb16ec46fc8171f9a533246cd3af0431231e09b8dd4911308f444448bda64245b245ac0a30086003a457cfd707520832043c6610c7a0982012c051004a021a453cedf1caa048c6e84157a8d6055c9a948958b4a2252452c77b109a22669a98d5f015e19b48eb489587ea3f447e68d710e6603cc3499362911f163427a85d4801f003c7ec435f801e0d7a445c00f27f5221e007935890ff003c8c94879801e440a43ac00f278121be00794a69057003c82e47b3801e453a2aec00f0ab91e8e00794ac8d23003c3484605801e4fba301c00f225904560078114821b003c08645fb801e45ba2fcc00f249d17d6007937c834b003c0d245f1801e4c0a14bc00f052d05ae007816a84c3003c2fc4021801e0082122c62900aa0a04014824504c217c41c2808a8be3180c8c2875a848b0154301828100521e7c3d190510eba09141c5808a8987118482444b780aa12dc26145eb8e7208f22f1c1232129106e20d8dc5088a370a20dc45f08a63ae218fd259063d0efe2c1949a868b345c20d8b990bc600d438683b10e160efc2f58339068a1b3430b8cf90d4e34122f5c41b17321c2c368952e86e345c41b8826a89af18a426b45e39732106c67e86ff19d5176e2ed86750ce62f322edcc3d0cee2f522dbc0692251154622290f0898701548d344258b9a154a20dc40b1a2d0c7e259842e827304e418f44198bba1b8a20bd2c5244230d2181c1471fee0ea4105426f89664d3c83b4253887644e2128c3bb075a0cda06bc23b0555032e00780cb01ad092e00780d3200d059e00793370042031c0b3422b884a2e4210bca51176e14e45da41ab8016436a0b8d2e3102d046617c91ea803f13b42de401785023632007c17105e222d44cc800f023221fc2c0801f002e05c42ce85bb102e3f3492e82eb10f1064e9f2824a8233003c0b8801f1f9621bc0fa822b111e1c2c2c994e2803f003c43a8171116a266420d84170232064c986886f0456223c34392c109b6007a0c9c119001e21d40b888b51332106c20b859501ca34b425a84db0d0e0fd4447858305d6181208cc00f10ea22d44cc800f10fe160464d8171003f0bac43c83f129f900761fa935f0a724bb200bc8b51332130c20c84db226e326a007c8b5003e005c44a800f0326222c7848cbf0e71003e00f8017098605c417585f10bd6178c20c85f5193a50dc7f487b31ff222d43d9817107ae17ac2f1800f120a1ce48f1865504a6247a00bc01f02e222d44cc841b082e04642bf85830b0206ac00b85ad003a039425a85510d0e17ec4c2401d91fe22bca408988802f05c42618419002e106c00e84d905d6046a0d5c8b5133205c47e585b112bd046600f8119116a05c47e584c3083610642d884f7099d04660b882eb116a266426185f10bd6178c20c841b0bea327426c84d30b3216b426d8887198a4d9c40b8fd11f9a04640d580f92902255a0d5c2170b6d046692e88f2803f046400f8171116a26641758302803f22d44cc82510bb622d44cc8119003e05c4a6382eb1055046645a8999003e09442618419083607d42d884d9023206ac45e88e512ba150ca6341ab8e163fd42bf85db298e254a00fc5eb0be209bc2fa85e30356327436b82510986106400f80170836221c46384d90b5a23640d6841d87ee1072443c899282e22920d5c25103561b6c45341ab84a222d44cc826f110e1b5c1fd81f50a86231c46688d9035616bc3858ff50b26254c64d85bd11ab205c468cfcd118523361c88f3e918f22d44cc84ed29ce205c40c8fcd0efa2524461c59d24b9229e36b86d9114d09be175817084a305c417582510bd6005c13781930bc6195466388c308164e22461ccc70bd6178c00b826f0caa003c04c933e83271b5c9bd819311b122ae27688a187e653f2128c251112b05c41758887803e005c007801d22a109461288887111717ac2fa937b0dc5221e0b882eb04a217ac2f885f50bc63274261841908365254371482b916a266446688f309da1614a78425182e217ac2f182eb0caa094448a864d1de909462f585e302e20bac26185f10bea094464e86339d423c041668e5484a322d44cc85eb0bc61954276937b03263bd432682508bb31674624456f8a864c0229acba324bd06ae47288bd0a864c04468822b12e505c629a88df0356221c45a89990bb2136c0b88535035618cc2c2882b10321df440b8fd125c215bc2d685b1128621dc477486b829e08022b7c8b5133216142ec84db105620643be92e1102e15bc2618419083634c408c84d8905722d44cc85d909b64e4a319c4c30832106c450889510d61614970882b0efa))) (q (q (ReplayFast.packedGroup 6 0x32440198ed119363ad432d8ef51cce43946e891bb08aa009c9958e948067327c64d8eb50cb63bd40198c971ba1091676f86a51e0100ce25b8c9b1d6a196c77a835d1d4200cc122435d99363ad4733807b0cb63bd43e687990eba0a0c5ea8d111a263fc49f988491d0214441ae923d194a047445384bf0972540c9a184f6896f326c75a8bd50cb63bd47338d110c4e18a43128ed11d423c043938ff11092426c1708e951d0213fc6e882730f9a014c0dc814106861dca12fc4b70bc63952019c65b1dea09e412b805508aa119c7688edf0066011c25f8e35187a1e4c4128cb104bd30f61218c3c80674c5c77e8033054a32de8bc8e348067196c77a82791cce00cc12b880b0f26209412f84bf196313043194caf8d4e3b7a656c6a51dbd2f56775865b17aa3bd2652c46709823b7a2f1c44f0bc5327e8dd8e94896f12dc71a80a3025e43ac3538efc896f03cc6878c9f1ba2119c09286a5096d327e032813122f9326e2058f08992f4394648c6fb1e09322e7808c87897e3b7a624c4bf1e0130f698a8efc865301a401f8328982b3bac5eac6ff1e12102c75a4b998cf247da4f1c3e72879267e1ca86e68a9715f428a85c10a9506c60058007036123fe94f903111fd26663498216860f0fcc1834727806a3fb230dc4530c3518fe22c872685cf0b9c31f4839807a20e2466c3f711990176226805c932300d468f498d806a348a4c0c0351a4925a638593e892970fac60a494783ea4fd249fc3db252d1b561e486d4924b2424a0a488b87be222a31fc63f289524761de92b88e2f0f2438b400d801a4c9a467c3d127850ca601a8328842f11d4278933a802b15fc46782170b5a517c2c28ac508ea13b40f98015036e04743859177174a02742de8081102e5244971421789da00540db85b3176a085c0bd85bd102e3f44a6a40159232233c00a85850afe2944a2f8ac5176a13b48ac9027161a056405780cf004226245c284750b5a10f430184d90d262e9432592e320212466276890791be484a481c3e7273249ca467c583177122fe17f818d218922b60b982f72089227e78182cd1cad08de11a8d171a2a08dc1e3823107b20f544658947080e0c32448c5f30bda42b243ec87d080a17b443e85e5112219541ed870b046608d411b8231078e102c83d8cfe91230f6c08d870b0be617b411a823711220f1c177869f12261a646834891880a21f61ed870b046a08dc43e8d15078d21f6119823110fa3a8c74b827508063ada444c5f30bda1a7c2f282330bee08c4372865511121b6c7958f3904f23efa444c94b0d323ee243ec11b10e30bbc2f985ed0d3e21c2165c91312321a6416548719e061a6448943e98d323c0a165c6e51f85046e00a888281e31b6c16540e99ffa3a8200dc59f11ee13b43aa401581d20054456801b09da0f6c2029023023a17cc2f280f122624e64346401b823a10144444015802a1c2c175811d001a006c07383db07f240142f685e5046608c46708cad113e19549994015927e03a400a8959282e241a00ac93f01d204742f985ed002a0fa41fb869f10fa224408d88bf09b621c2448c93f002a0fdc43e811d283603e42028e5690fb23c4465894b0b0a13b443e4015927e0474a0d83db0e1617cc2f68233046e401400a869f09da341c467898111e21614a7886d71122102c1b748cf99ca32e41668d06802b1c2c1ed9005023a24fca0d800d002a4784854943111cd03c693980f091370f2c9a348918db61a644a540e98e6e03a41f388ad0b1e04742f985ed003624fc1fc913128361a7c9b19374868f42742be40e98e6e163c2d485d31136151c48185ed01d217dc48e81d903c622443748233068e233c6788968923b17b42d4858f0ba6226c2a385e50ca608cc118830f127e4aec492489b846208cc08e800d002a025c2f685e50ca60c3c48e889b0c9602046e5493f83ea1c2c49f40e9823a003400d80e701d21a1c2f2800d08ea13bc82b92c090e31614a7e411b802a006c08d823311e221c448384ed1c9e3a6c1668eda931323dc07c878c930b3be476d86a71de1260634c88ca92fb1a649ee42d185a24a8a4bcc40b1d4522e62b488b892e704f42eb497189e63f9a1a3c3471e11254e81794c8926b254c49a49658b3e41b24b0c59f0a86160c2dc495f816a07f24abc597196125161e88d449277255c4a28673127525762f685e50ca9255e33a86771319254e33a8970927f0fec49f44878b1a240a20dc41b090d253611d8f24861f3a2c6de8e9f04ee3a4a186ce971d6e0c3418748e18cea23aa464c8e10cea232244cc77d109e2262187c30f022503c6006801b01ce4d2c078493f87b64012456c1f30e160f9c80248918bda08cc2fb86e306e502564488235046e025449f8caf195a0fdc1e383db07aa22b249fc11d001a006c07381f307ee0f6448bc3452009025604a8891023a08cc00682370462006c48b80e701d607cc2ca83f707b245641b69005107250cc6754917846608c47108e2304ea389204ac891012a32bc6568956915b245c49585e50bee1b3c3628e32812b0474006801b01ce04740f985e50466003411a80150bee08dc11883f707b20e541c883c7012a1c2c6718ce719161b3c13b8d0d122e1b144954891912222b405c80af113e40a449048ad921e22464a9893f129a0e5405c811d001a005404a83f7080e224403f8c8b1912) (ReplayFast.packedGroup 6 0x179411981bb045204dc118887d05e21024202868b01d224c449d8d0301164012118c40b037508a6119823112ba0c3a108cddd1e623c6c13b8dea837708cc118895d1d2e3bdc13c8ea282ef09d479a41699e9a3cc413c8f1a8237167405040e98ace15a480240a189da53e204ac6db004d022636c802680c74814a66405f82e6521a02dc05b0236266a02ec64b1ddd016e08d805b07ae0f641ea8409080e17942f9868b04623bfc33a88c9061a24ca02dc05f122e0174031805f267a07d4473805b11e10176031811b0be61794175868b00ba07d44708d0280bb046c2f285f305d61a2c031805f0466401402e8089011619d411288ea8117264469982751a91022611288e680bb046c2f285f305d61a2c205805d1b4a19d44874063823617942f9806305d61a2c02f8883012a022c8028d151a06102c33a8935011233a2045c5e50be60bac3458d171a0a102c33a893519d602261c1890e80c7084402f8883023617cc2f685e50bee327403180f9197232ec80240638be617941198235046208dc205806312b2160c276859f0b7653e440c881d125e213c3b68913190a01ec09580af058a19b43448d5f1f96232a031c5f30bda179434f93630d12253c3398d051a06401202fc5f70bda0fe41fb8891080a2224165405d8bda17941198d3b130209e432a8d9e80b717cc2f6823304621a7c34c8057200a352c69a82751a41015e4c68d4d04ea34da02acfd11f9a535492b936e80a744741b5404f8b261caa018c36706c20f1a017c6ef004d00a602c80a10e85009e0138ec50cb63bd4014844708b2118422e8ed11dbe37447758031005e54d407440318cb63bd40138ec5005211846e884591dbe111c76880312a6a3a52018cc9b1d6a00a40138ec50cb63bd422c8edf088e3b44018845d1dd611846e8804f03b2077c7408e670f9a1e4c412805f005e3a82027cc9b1d6a00a40138ec50cb63bd422c8edf088e3b4401884611ba201ac22e8eeb005e04f4750911f012e399c00587cd0f26209402f8e810a36130442e40318cb63bd43128c4880571c7487340298052374432d8ef5004e3b140159035201500ae32d8ef50c9a196c77a8c150eb6009c76280291ba200ac7848031036e022c02a805300ae3a847408ff11da100c63ad865b1dea19240278ed100b63c04352803080b7009c76280291ba200ac32d8ef5099a39540448c86809f1fa40138ec5005248fc6e84031884a3b7a014c65b1dea30540138ec50cb63bd40148ea121363c0402d86a11dfa013c74a80692252399c8b28f050062017475a403180523a8484d803103c6451499884d280b700a4750865b1dea016c74a82831d6a426c78080631dd6078c9988cac80c700a4750865b1dea016c74a82831d6a107c733909b1e0200c47688627004e3b1421387db210e449c83a8e811caa075c835405b80523a84027ce1f0cb63bd484d813d048900c60148ea1109213fc32293f300d208cc0138ec50cb63bd430094bf229644746ad8e55068604440178eeb0062399c21387e50e96013c01f8e950f9a3ad48198e8100b220fa027c06904661cec010819b00670bfc9614031807a446c01081470a5500bea5f8d5b02220b74163911d068619148a58e55109213fc03482330cb63bd42db851b1cce3a040a08059005e3ad465981bb05fe06240108775007e41443e68e94805f52fc71a80a1004e3b14018840f1a220ca415f8e95023a08a43a1402980523a5401788151df900be0148e95007e196c77a80271d8a1a9c76f9535027a4cc47688099005e40d41968e350576536ca3e917b049900be03187e9225d00a632d8ef500663b440148efd0d4e1a8464540298cb63bd460a865b1dea09e40198ed100d600bc0278f050f3e095c8948e6700ba3ad48a28e5500b600a44138f0880bb196c77a80271d8a1f3478487990e3a1f8c871404f804e3b1432d8ef50df2459477591291ccd00de2f7868c8067018c0138ec50cb63bd40198edf027a44bc01b82790fd21fb482887a5101646f415082c705e500ce0138ec5006e196c77a82790c02472c4eb8137026238d472a907921ee0172017d035004e183476240299d423c0431991a8804f009c01491011de900a601391b51e0a1bec64f8eb5004e3444689802f1ba200a4750803308d211542338eeb1da23b7c9f988490a22130425f93430e8100ce0198ba48053009c8da8f05005207840274029804e46d47828029009f1be47754029805200bc6e8802700963444689874120ae1774027845508ce3b4476f91b90881013e013804b24b23bf43a0802f1ba2015431480331a22344c5268caf009e128c24a849f028e38d42a582431da21e4c1e281431d0100a60178dd10066009c025801300523b440388f3d009e1d040b4832b1dbe229c63b8526809f012c79e874102d20cac251849f041900a600980550c5200a40198027236a3c142ff8455149a013c76f81771caa01b474083c50f26474c79e41778c563c040bb89d7023e32da0bbc11d02760e3c71a82a1054a128477e404f8c5200a412f402f845200cc013804b083e466488781dd1d423a04027806500d6027472a8ed108224cc409b8edf1c6a113402e80a1005e29343f48177109500ce01380331d6a0d7474a828504f2374420f8ea086bb18841e140278cb63bd464d8eb5004e00ce1418c9e804f326c75a865b1dea)) (q (ReplayFast.packedGroup 6 0xd7433e462b83e218aa33ec67d12022c34382c3fb065119f6314899d03e2166c315c413082a160c8ba45098802043410f435d88d618ac28483ef07e60d72324c6ed0d5d0d764b5890106ba2542235c6491165040e08192f68747166c20a841113a611ac81583a325a1192633e86488d23160c4a990208917122c2da467d82f619f2245ccd7091519f60b98c471201192631488dd0c92104420a859b0a1640ac40d85b90b06267420884150b36142c815881b0b7a16e42c0870b0cfa178c4c346218db2188233ec8fd24ee13b44394649882210542cd850b100e1e44a6a463389da539a314c02f132d189e1fd824322b1132e26583a30c5518960f884ca88d710542088690805f00bc4c9846b12f624041fa872688d711ac312462187161c12287c5a90f3d11ae23586270c9207bc20886330a76132c287860b11f9143e313846b0c52188428746338c4e11ac314864912ee18844c146298b4207bc20a84130b16132c3d6853b10be18ca310c737090d143e31381ef0822260c485853b0c16132a235c6270db216840fd81ef005e53d40b986290a1e162c401902b0fde218431085330cfa02a44c188bb0e762234275846a8e77041ca06895a8cfb0fec19780268c4315fc2d590ab09de1882324c1ef005e16244c984150826168426586290f5a14ec0b9885f29ea18cea6688f88c53105420985a11002143a313c02f1325132e20a84110826168436c880c805f00bc3de8628805f18a401784cb0b1207bc20a8413120216943e9877b26e60bc44a044cb899622142d38627111e261a313c02f03de105420987370c4e261c4ce87bd0e962402017c8dd0c5200bc93b89868c53132c442402f8cfa18a446e84cb110a11fc1ec802f0e76103c94585cd1d7518a646e84cb130e183693b88848a47225445244cb805e151c4bd864b1166020408e8489813a196c6e5409781e64d8a017c4890b220d042448591012e00bc32440978912127c2d3879f0f9a132c47c890b0b0e1ecc04b87928997169c24485910ba21f343cf84db23ce02bc20a841303e2169401784cb0b0e19cc3f844cb9306025c45d402f8b4e12243cf85910ba20f640f983450f9a11fc207841125a61cec3688ebd1d723b0c25c8523005d12263ed87cd08fe169c3108489023a132c30687948997169c3cf899c89131f3423f87e30b4e18843cf87db0912183444684cb012e16943d244898f9a1f6c2d3879f08fe188420787e3082a104c43688e30f4618a404b8489073e224c3fa937b0fa6169431947e38b4e1e7c3ed87cd11a618344c147db8f9a19f626f897a8997103c20a841303de02dc265416b87b619f40b54097881e10440db8545012d1f3652589868f670f3431447a591764dec48547a38cda19cc94a88e28f3f163c39b85d28f2b1e5420784150826234c46b886d09be1ef491788c111c6169433991f88f2b07bc0f8886d0f7a2302310c57f0ba61cdc31088e30b12263a3c9c89725a623d23b9c58d256d1d6e0238fde8e9716943e988a48e870d142be473b8e82470ca6b47278a7618aa04bc0811b923af404b8eca8d2317d43ff446b881e1044040846a84670d0c119468b8dce009a344c42f085a001ca2b4649881e104443d86490c96151475e8ee322163b2a324c34110d1025e020806b012d19160ac836a8c1b103c209860c8c67103c20988f911fa230426f860c84671b9c119462b882a104436c92470b422012314c40f0826139433992532521189e2c5899c892349c433c88550ff21242312c49f11b9143e20a84110db2143a265c4cb0915157e0f884150826157c3c882188c43162c2c388d68c3f19cc6af460d8ce6187a305c60b0be114262d1841508221b64284860ba0562184a66460587aa4292301c6bf0e1118062de876f25fd17fe7a68e1b04f63cd22fccbaf0cee2de22fbc5d92062226a2fac413082a1eb22f9c4ef1d6517c62ab85550db214222f6c67d04991796356883725450ee60ac824a8517010489942638b06482492f41298c9a01fc1c692430d5a0734094828d05161c24383865f0d2e0164305826287631d443d5876d0c9a01fc97f838d24860a9414643038b6211d42ca811506060ee41d88223001e082a181c1f3060615f22f1c3d911d117662c085d88b6f0f9c9d1455d87c608322a5c3b3201114ae41988351f9a213ca1a45278b5213bc89a44b789da4bba250cc33151e054c57b405b80b622d2043c05b010d127e02d88fa8497016c125416780b6059a065c05b0195003e02d800e86bf016c1af442780b64db2212c05b1115107e02d8886880f016c43f43c580b621e21e1c05b10e90e3e02d886e86d7016c415436780b61eca1aec05b0ab90cb602d87a28657016c348432980b61812186c05b128d0b7602d8602822b016c08a410d80b60432165c05b12d10afe02d85f484ef016c98d41a580b60692130c05b0be1097e02d85f882d7016c0b5424d80b60982010c05b0041091610382090752090e2b08222846f1e54985423589de48aa119c6dd004d08c61c58e5c81d30a44169408b81b616542d88109115d016e074808b10e2016a074c87d0462022c02d85f30bca0bbc1788409080a49dc487892b12261a2c07488c50cea0f4414889311abe02bc86642318116016c3de82ef05e221f4490890f1256239c48983d104534a4442681bb9f9a4a92045c05b0be6) (ReplayFast.packedGroup 6 0x19cc27292272482192c60945e3893e1fd457f44978b0e31c2241c49712390d363628c3e842b432c410418381c240a20a6c0cd0ac60dac1b3814c8047008c509818305d61f4a0c1ca1309da0bac1128b650b3e160c2dd8819109e0cec5f8417f8b0616ec817927082271b9c9b08026804721e42448023142605fc03e8c27047a3114362818302262fda0c1d385052218dc5854113942601f462286c516d6309c07c83f11f962c2c7fd8113109a214c0a78fd10e9e08540b98183072a07a45dd85330c9a0e243844183984e31641bf840b27962eea0bfca1302fe1e4c59c8b2d05224e1419d8ab710aa40a43da80af104105fe1eb81b714263f2c4398b6502fe0e5427685830b3e188c2dd8819109e1e8c3a5417f89da160c2cf86230b762554604881907da120c3be884f29ee060c0bf8ffb02ad04961438de48047284c2f584891426160c39c8d170bc621b401193850fb5008e1fd83290046002c2d882231fae3f840db83d701c610349568e37069a4f944bc8dd31dda049477084c10cb63b4c77b827f0fcd0ae615882b9078d220e36d951890ff1b6c627487d8ac24e9a43dc87b017202dc56a487b97d602d457f47558b3e1d5447b4879942621c439c926690eb05840f4487395be188c55b487189da4faa437c6730cea2faa436cb0b11562b7a434c15f01be53fa1cec39d268d212e04e8dd4896712cc54441298e1a416a017c02f025100a6017802882af00bc0ab4005805e00123a4c02f0e911fce01787f2901300bc4044747805e1d1a39fc02f0e7d12262448a9e907f192c3834837914a22545b2482ba3ae496482148278ce65162412c7dd1835131e1a284c68feb3d1407987f5102b1a64406c67309ca3f54355839d07363f6a405c8950ef5201e04094408913284c244809d0cb62e9c03f864d1b95122650980810c961222402d41718251e363c68d7090032d7c4008b3890073b1c2e68ebc9003161c9ef47ff8b160d5a3fac22515bd1fc62598c588fdb1b4477447e9879a35123f2c59d0b7620643be88a115be4a7c60047db89da1f6a3f1d45506551f6e4508bc48fa7320c03e8c4517ee0c5c5dd47cd88163a323d9cc27282e2daa3d6cfcd26de1b5c7e894d502e60dcc13291eb05fe03823d2c54325e51e8e17c92368abf0e442af4795a6022d3a3c9c59f0c4602845e2479191562ce23bac583199e25823a5d02118011cee36d8b4e8997150c2c184ca8e4f4ab4135807321f91ad620e9499119919f633a87248c574b3402d90228327164c80084750d0e15f435a93db0c3a415c00584fc815316ac1fd83db0e6e02a40c9879e8c53213c38b462587f61c2c2d885e30b6e3f5a308c05901f603063be884f0181183e39b9130818300bc1e9858b28d6080c9488141005a03022fac7cf072a53922afc3d505f248dc2074205a9aa08146b844b38dce025220accd526f1104e1da91ea8823102c7834205805e1b1402c82051ff6044c42b814102aa1d4c0c49353229a1dd2207c78910be4dbca6a835f8dae05cc20e435d849638c2181c5930965091630e842c844314cc306402f848a18a42ce802f0b0a10542099307103216ec26d81ef22ea14cc3c4885f06be4dec48092a31ae253549b7869304410916122802f0c52161420a841303de16748ba853f11510916314859d005e161420a841303de150c8ba422181e605cc36b860c832b198c81b402f805e18a2051c3fb0b5e0d7432c402f91ba00bc122802f06be0c0c4ce80a30442103c208846b259a408c75c8159087a0382051c02f06062674235840f08224b34811930902b2157c0ca80a3004201c475c455f8b3a14cc48081f107ea157c2fa817310be1e2440c936f254635c49c986d70d2603cc26d860da5ce4cea248c63509170e7c32a446b87ce1244974846b12ad038606780e100410e7e308860f13c50c0e017830306bf14dc4c94303860616742c1841508264dec48081f107ea157c3e987ad02e6213442f90210e6249544b186d7083a25aa181c02f048b150c459416585223f7206cc10f060500be01788dd0c52122c4c98165116603649bd890082cb264c2c1859d081e1054209824522ea16e41cf8819109e1c64306927719da05948298cdf0e820d7c660831311e918362c185b9103a1fbc2078411110a2d844bd44cb999e16e2245c02f1326122c31488dd133a0e8c48084cb24ee091447789411166221427685bd103a0ec400a44cb84420912248c04b236a49644f1448b91ba00bc4c9899d259a408c984848b07462402245c8dd02b218a41228221019e00843068245044216b423a84ed087a05c42de446ba226278a1afc5af081e104432c83fb29fe028c111835f008e3af428d8eb8874716bc32c83fb20464b341aec05b0445091620a841303e2167c8ba40d98b3e18aa017c8dd0c520d744c3835d01b222142cd802f081e104c2718581048a408a017c99d005e132a122c0af091500be01785830b0e262a07fc18d032e092a06cc46b06ba189406c92cd2612056407f8221805e08844cb40d981b2316c31440d981b205640af80ff805e265c48080ff12d61b7c1d140d9805e10542088997133a24044c3859b01b2081c12283e302e62504285902d24e1036605780d3018e0364248836712451246207841311da124447e462586ba18a431282218b02261a07fc221020603fc010435d88d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51440b88191fa23f343be88f71136300492f8119181107462c287e5114229d20a2c8a118350236011814525ae165c95a808d1fd21f4c50981d104ca121c8e842658046051489841d1a5ae165c95a8fe9047a074424491d083a30f6c8f18597204e02bc19841459426008c1ed87d3011a165c7f490270e6e0ddc0a283f7072a074498482c3259a0564057859703e61c2c1cf826501c2008405280a7025213f42be8599084a31145dd901717ed09960cb9269216609941dd83010dae44ec9d682e8884b21c424185bb103a1db4095807b176a321486a826709150e7e58d8b2d202e2d120e8c37705e505161bb80230e6e165c0469027015e3fa43e983db142605141fc839f0b2e3fa481380af0e6e051498482c30fe213b420586e7004e4b340ac8597204e03841ed8fe903e61c2c21292fb238a412c17d864d190a077c0e8806b08d6437c766821d1d3e3a4c75f8ee30aa239f2212c9e3094a3aa43788edc873f4b342cb81f30e164ea405283c7006f47143ac89e30bc200da1bbc023011a4b340ac93090b2e409c7f487d303e61c2c50980cd00420ddc1fb839505d6065c7fc82c105660aec97d85bf0d6e40ec371839f06e601a486a87e686ef008c2cb90270e6e02bc3e98a1306630bac0a2c8450f6502360119309259a165c81381f307b61c2c5098837084a4ad496b861706420cc41cc83f705e6171411e808d2596175c8ed8813221243d497d81450d6609c41bb408d8b2e07cc385808c8b8b20dc212802307b60c84198839905e6165c95a92d70c2e409c0f9870b142613b4481808d8b6e4ea404680a523bd109641b8023259a284c39b8425154a2eec5fb838d00fa47b43248c44884b284c27687d30046167450992cd0b2e409c0578737106e1cec30088010b8a033c21291ed0bf229fc5298a650f9b0e24324c23b0f9917e61fc80af0bf2102c3d645f98ed2205c09585bb00fe0052212c3f90b2e07cc385842505f20e44302826524d243648a945c594261f4c41b880100464b342cb9027015e1cdc39d860107f2053c0f983db0e164ea42e280a5102e206440e83c70c0a3f343d887c30eda1d4417a812b104217e453f8a53153219dc06b45f9a5fe2e4c2fc936f07160f2432483188e771b9c3f8859d004e1cec27688250b7a16ec00a86331512193437b86ef2491180630084ed0f6521be46a94e6908b1b9c013873b110613b44c44837804644c40118fcb0b2e409c3e98a130e6e21c417586018c021eca412c817103a3f447e6876d0256209492f8a88904b41b403f8b9c8c0302bc3f3882501ca20044c48a750a861802412c5c50fea20744c4876d25fe29d2410ca6500fe2de240ac4db227a21c20e4c03d039120065208b2d1636539c1d8881c803300640a291c08feb2d7c2c087908fcf2c6ca0b8b868fb747ac40b47d380461e4e2cb870b0eef0fec3b0d15926120c32161d2d50586278a3a5cdd718f90c362d891ab06191c26a3b926e8d774b2c2eb4637802611022f1cdd719a117162ec85bd0a862a62256c0df0041122627689028907160463844798c9a490c9cf8702800b1ddc00242ad817219dc15644078b0a160457f434d81c6064a17dc6db1739039e1b486bb297501de32585e4804731fc203834d00ee008c31b85e301ce148c5968b1b062e2d12073c3f909120f541cb92af05f602bc07386bf1b7d039e2c681fb294a039c00c81f9053611e49d284fd0906171425694f3067216a448e45c58b1a17143a144838cda34bc6af833d10ae053c3a9946a85f7120c35f90e91fc6215c3a9946b029e0bec2e684b12322187442242fb83da531417c82fb0e11120e24191d68e1307a40f680670369120e2c6866d2772357c42b8753090651ac0a7833d232252bc33184ae890716342e284828d7b01040f6463780ee07ec50985e301da1a3c0fd887b10de38ba2f1c2eb0699101e112834d869a01dc0118407106d125e3738883004d101e011834d0b1a12240fa85ab07f653d4a29818b068a11d42be84fd225643b4293435181da21ec71b434d80ee284c1a6835109ca306ca0b8b5e869b008c1fd848900ee07ec19792190b16284c1a6887b0d1e21bc77e8883243621fa1a6ca1300463d14079848900ee125c90c92ad080e0fec19785ab0652178c6f0834d008a102c3b0434d869a1b447f1884d1f9a1af405b8815110639122f1c3fb004612241948a131e8a03cc24b9219255a01dc31b86eb0bc518de1a686d11fc621347e686370d7b306c0a58c4e8c6f0f4c05b938b1c7609f471c440787ae3d14079921907f60e5c95684970652101c9e7824904a2439c16285e38076321224bcb87102a2eba1a8c3d306a2505c41243519672498c5af40778046122424b8351160a4b4c8f391ff161a3f2c06790d102b200842d484ef14960b7486781e103be196c03b8dd517690d4650984970bc62bfc1758ad5158e0f441a845e38046125c24491ff02b2057c1ec91e70b2207cc1fc85a9068a0bac075829b014e0f1c2be86bd09f9125e01184891426125c2f1863715be2adc3848af88c6f12248ff815923ce4b4c2d484ef08ea4d141a290ed23b1178e24f921915be2bc434c93610296218443187c90f7e252c56344978046284c2f1849715be2bfc55b80f91029125e01184891426479c05792d3069a125c40085a50c6e306c62f87098d32192c27585e48c6f) (ReplayFast.packedGroup 6 0x3de00b86a105ca048c9bd865b07ae345407b84db05cd048e7e5934b246a4dec1eb8123031e478c139418f8cb61542091d37b0cb60e5477b8e571ba609cc4bc827f0246192c0c742e5802e1a849a585b305ca106c91a85531dda13b41f2441b87f6005c1eb8659081a16cc2a9865b002e200497e92ac85cb3f2c35041c78dca14b207bc0f31a2e374c77b81c704fe0a1c7518eb7255a0b941aa40f581ee03d43a3436184e6356c1b183610835154609285508d430a5c00bc2eb002d130e1338820838f071c3f343e58a860f9220dc273227246b47e490c1238d0f96720875514e5071e0e38fcb0783160400a8b16838f161400a8aaa80570e141c58b8c802f005c01580d1a88e4dec04e402b8056005c26280f30b6613dc23a84db0cb6102c1eb87390d0e400402890d501a24dec91d81c71fbe14cc39d9024831f2e043aa8b1481a3196c2d991770aa650b200bc5b3005613dc23a84db0b5a101420583d7002e01ec04e87390d0e4004028830301321d9c7ef818f00d64a7481290ed218202bc36983310d6214cc877852c802f16b4a2185b3005613dc23a865b08160d1400b87392002164c028860121aa0c0c0688fdf087a0f945c0941716290c0e34380e30782058c9c041c78d0e16b40f581ed031e058c1e040178b6600ac27b84750b5a196c20583450e721a1c2c9860100a243542a9801680a3164c3439280802f16cc27b865b22ee37247558e511dc63b94028811f0d4238ac77382bb2246128c25f8e911cc23af420d80168057196c202840b0b66071c07986a3288e48ec2768ea91dae371c37f8739104602bc01584750d0e0c0a015c65b1dae3aa4143842f1d76130c76c802b22c11a8e2d6865b26f6514c11192fd013a09ac99f84ed22ee3aa476b8ed50a3a17f637a8026838f196c20584ff0bfa027427686a303b2077c73c8e5f038e426ca1441c79dae3aa474d81c709ad1a8e76b8ea90dfe3b522fec65b08160a8409082bb058243542768e4f1dae3b646e38e8f0bfa0144a5e90830f321d7435181b727fd1a8e2d991770d45208637083728dcb13e43724667a6de28d2264c667099120562d684d320c243bc2984033834200ca2ffc52d09f2216a10ec21d02ef05dc13e942082ef3a4c13a8e9e807f0ac415d8f0b237600fc9ed911901d230aa0b4c16902ee09f41418f10824b17fc0928deb04fe3cc20bbc1771e45200604e89791dee3bb493e8dd2838f3b5c754827d1d3506ce0d98db31b82071c6e447f59d56372413d8e9c8fe317748b547e78f660fd42ae44b18b5a461c86790c121da01ac2978087096202623f2c1f720991f4e2c18581153909ce13992ad249609ac96494048f6722845884797a67e43546ad8035056200c42984791806a0f5c15891cc8edf0bdc0a994b08eb311a422e8dee8c93192477b475789c2228239dc0af10451c7e34994c28de3180416e46b79fa61662359d25f18ad1a8e2a98ed4883f164c20f467b89da4e4a165c4e315f906560ca82ca8cbf14fc5aa4649888e3b4a258c0e309610a5e2d98648831f063c0cc80e9052e51722ccc5b30b31192666d92668c4722844f9460d914227ba1f2c3e50c0f181c2238caa8c0f3b342308dc487cb3ae475f84551b850f06071847507ca1a1c8008593204a4fb421582c50da60f04838460183ee524a173c4ed1dc1034617380d1004117e64e189b502a627ea2e2d0530c2637522ccc4f70b310b361668e9c8b33336c76a455d8b3e4d222a8cb851632188c5dc44ada0c214c2212c199031e1092252c67f091346fc4f1442583a2408a200c56323410b9e1738020873f160c50b4125824a17fa1bbc9110b790d0e01a942686734b7431f8cd91ea90cc62de876f02550b9e14b9118815b159405642c3807a255a132c5530c19091e2b58c2a81d3066407441d1819a12b20cfc3e30ac613ec2ae820b01be05b20a2c3b528a60a5a086c5af08023f5c111819f021904662c08b5c82271b6c4a540e9831e0082059c2eb142602340028023269616cc438840711423082002c08d0046284c39b800501662fdc58580b501d22fdc03e8c450fe20e545dd864d04760e247568e8d27563892074ca1300461cdc059800517ee023458580b5079e2a9403e8c4502a607f43bd87811f9a1eec3b687b50fe203a45b592a317764bfc35180d681d30fdc1128bf701d2309a059c005011a02cc50940e990a203a2059cb0509da16749778bf0800b0bac0118737011a284c00280b30fe23f843d940b38816008c39b8a13011a00145528b0b00fa31141c581530fe21ecc61386991cba3ac441482e717760dcc03f88391b8100160598113023213b42ce8585072a0fdc1a181b7028a16ec0028fe10f210516a1282f90b3a05143c8411995be2b1c34c88c309da1d5a059c73707b6044c1fb8119072202ca08cc26509da0742059c2650b0a1c2c17c80b3023216743c885930d0e15343a5814519f60acc40a40b385f20c142c282a10e161c440fa938f05660ad41588251067215343a5814f0e3e3b947488e2b102a181c05980b72726091c40c87970efa20bc100867b0736197c823426595be28ac0c4c8c309da0622089c6e70226161401388ab1105062683294e6800b161440b88191fa21df46b888f701ee03d44aa8c0129aa51940a0818902aa00120a2c7db0b7504663d9859d10e2101c3fa85bb10da)) (q (ReplayFast.packedGroup 6 0x4b3431183fb0619188e2ce858109c216d440b8fcd11860bac4e546058dbe49920e7c1cf039a053c0b986268b330344046853901a216cc39c8cd0891b03f4270873f0b32188c24686230b02167429c85b90eca20643d888171f9a181492347658b02167429c85b910361d3c3bc881d0ea21eac3b688a1005e2af2311c5810b3a14e42dc88190c4626fc33b881d0ea2490c4de46238efa4dcc4f2448d8b02167429c848d0b7116662708599044a1cfc3b2858105d6188a3b2c59d0a7216042da881b0e9e1de440e87510f561db440b8fcd091a50340178abe891b205c7e688190efa123239fc0d106a116662ce858101a20d4429c86b70b72206440e881b0efa1db43d587510ef21d3c39f92a109c620242cc473f81a20d442c086b709c222841758b36891b4d1c1cd924686a3284c00280b306a1122614f82b7091111c63c8881c81fb1e543de80fc88430bc42a68eed0e72408c966872d018e0a7c15b83c3091103f606882ef01f905d636c8bc681fb16749bc881d0ea213842c088a105e203f435b8b210ece1eca07ec59d26f220643fb88171fa213842c088a1023a2ce44aa8bc51ae2535433b94f900b205d46149023015e123c246847101fa1d9439f842118251e563de80d10f2a13843cb47958b3a1e8c2a185810f2a1604a708af109c2228420a8c0905d62f6a3d1c59d0fce150c3d147e78b022adc27088a1082a2ce41768b2c8f4716042dc88171f9a3f44a6a936f02e61b5c20e84e111420bbc6008ccd15bd1e5e2c086b705de0bc42cc40898dce022235bc3f512590a5e29e81278db2531a068c6b701a208943cb8051024e16743d182971652273c2a180a109da2d8c2de87a58c062c5a3d1c59d0f2e0144093829715662ca43d289ce852f1e5c2a18cdb0b6616f440b8fd109ee0a5ca6a840b013a1f9a3ccc961205e0cea35bc127152d08167fd884d1fa20812249c6b715a109964278bef15a24b1c3d18bcc824f034411280d104ca049c2c0859d0f2e01444d28a3309c64bbc50e83d9092629142cb93a90536390439682551471124e132812700a228cc4d284e30b3a02e424983d117324e2c22e8a3a84cb13842d987970b02167c2dd8265102d1aae30094a082ff138c0bf41278f321fac271881d0ea21db440c87f70f2e16042d9812701a21e5c028881d0eda1eac3a8881b0ef21d3c35587eb09c60b1c4004809858e138c400937326522aaa400d4b5005e2c3a3f5c6ab103a1d443cb80510e3f272427086772486271a355c7970fd5049e05c8677091e049c355846f0e3d180e40d874f103a1d44921864d071a19b430147eb902e16cc132c4f71f9a4dbc36b92a30d263f446b880f329aa05cc13247e79d5206fc6e347d787fa42923dbc9bb017e2722301c60313c51e662ce93788f2f0bbc06847918ea2490a3b7c4e10ecf19dc921475d8b3a1d5e27084928eab47cc81047478cee138439d87b724e91cee2c087fb0fae4a12396d2cd0e160f640f983f707d61f94a50472b8b3a2e8c396417982f20e1446c46e587e642d2165c585261a0b2c43746d389da307419d46b786ae2f32358c7eb101103460688c1901a22a5c06888c310ca1feca7384e718b91a8e1f9841a8d43150c531462581724a62068c5350c4a16cc06887388cb319cc33b8a688c8b19cc33b8b308c4b16cc48a40d18a6a0342166c54314e5034616685b301a10b3627085b30aa60b34811813b1da90b362d98553059a304432d864b1dc50b362d985530b0216742dc88171fa21ef41f9906705e2166402f8d711ab60b320e5c38b0395183617880b280bf3f347e885ad25c653549b7857300bd181633b80b912d916662c0859d11422c8420a8aae8aa30fcc51a45358a8614fc547416b8b2605aa26cc587104d0d76005835c89af057c3224087a1da021a1a1c3cb0edd00ae1c6802a86670ccc1a144c9872e21d2258c7bd0c490fae1fb8604846713fc11940b380a202ca00bc11d002d03c61f580f0895b0f3c479447b81e63f7220dc69906c108862cf885f0f1220649b792a329aa35c42dc86d70d2605cc0798220876b16b425643618a86419a181c14100510b0e52c9373144506960d2822284ab167429a40ad9fae0ed405688ae803311ec00c404984aa01240228956807700ec16142e78b5a4832043d0c1010d0146175805085cb3d0c7d34123913e3a8a028c051002e276c32d938880a316cc39c85ad05ce005c32d812305ca106c139839506c2014418187668837005c2d987390246196c205805104390b962d993c919b613dc30686511dad048e17281231f964c321f2c3f719910b9e17380170b6626c448a42e7813a005c20582e70b660f9439c436184e64bf42d6840508161c2c1eb90d5057a0ac4693879106d218141b087972476158c8d1872a87cb16cc32d85530d6e014486a42e793aa269c17283f30d32150c7e5930d20cd0b964ea89d9031f16043ab41698d323262091c9d713aa139c45040f7a0c2132426940d18aa6166200bc2eb002d00fe7068e85037239aa00bc6a108ea16b407b80d1002e426c6ad84d8802f048c07b82e50cb6005c27f803f03be076477b8eb71d4639a4741827d09ad00fe09180f701a20b943508fcb26f6196c00b934b0962136c0c78169057a00fa0c7d2350f661d545c2412381ee1a8417280172696196c1cb81e31dee1b4477686f91e0d) (ReplayFast.packedGroup 6 0x3b41af8e368597479c138c271093e479c0f985a9251615f43f0944521724a4c27e427183e60fe4177840d29b64e9c13882e88557489c0bec5552435059e3a881398d321aa2083d2011ff102f67af8f9508be381a02bd3f70e7a24e200cc05700321ce202ec6d11df5015e00c8a9b155219cc9ab8019047a0bc44db401980ba015c347801914c219d468180bd020e26cc9d88a270b22479c1ec849f2752341451e80a50816505c7578a71149e0c5c1c18a7b0fae2a12083c67507a2041c51391e7093e02bc51e85a50e4a0bbc538410785de29c41838a4e817b4e0c530401980ae1a3c02e939700ba161c02b868f0ce6340c00c80bd0b22479c1ec849f275202bca6d8d05014e041c09c83d124e2213442a8fcd0f6a49d44d58a350cce13949c594cd0de616a49718ed9004646dc77241399352486c52c4107820e49c442a87510ce604e44d284e5248628c209cd27110aa1ed44268fcd07a202bc339936f0816207c1558eaf1b9a1bd4140938b134d041e33989a909ca3b6409c8a5f1b9a020c81f40bd8ce60d8200cc6731a06341405e859123ce47fc1ec849f015e0bbc53183d124e2213442a8fd11f9a1ed493a8a350cce53546b894cd24aa4a8c36b817301e629d4536869309e60d0496c83f7083a4b6c00c8166817b02f45109271109a3f341778a23254a0b4a05ec6730c3e1c3c24080bd109a215c7e8875328d6041c16587bd1465041e44e811d058e041c0be8a3286c303b4717835f86be02e405b8a2086bf268c05f89a880af0f5c178835f06c228f40fa83fb1e8a53d4079839d084229c434c840b149e120c97e8a990b421b647ee8027051e36bc414836500ae0f1a241ca4f14e22a14956941288430d841128a3c873b0d7c1788361147a0bac5388f450d320e7478184c51dc21a9c203d0bf1ded0d864d982eb282e29c21afc05d0ce6161c17882eb06be0d848f3849f015e269490d8a3486c30174178835f05d60d8434c84070fba203450e80f31e89101e4d189a507a6187ca7a90c7109a16847e68a130296069c4d7439d9dfe04cc781436193561f74511435f85d60174339858705e20d7c8f380af136a486c539435f8596288ca0b89a285971f7416542d38f7a2872165c5a50ce60f4c30f8481218e213442b80bd11463f443a994d51ae20c0ca35405d953a0b2c3478659152a196c02e42cb953a0bc44dc835f148a127c7a28a2f01e60b2c1128a7926a21da43b587bb0efa0e74169435f9372505c1758a78859702bc05b8783145d073e05b93511f8e226a0abc14102ad05f6a6a83031ae1046627689f0820714e42ce83ef0dbe05f42ab934c81fb034407e81cf0232040c04483fb061a313c203856e8207040c08c83fb039e0c3407e85390b3a1ef41af85570b0a4c341658adb09da1b642de88170ffa4dac286435f81fa1ef429c859d0bb2205c40e881b1f9a1db43d587510ef21d3c461835f15fa28349798be886bf03f417589f109da00bc5c1410381a203f408c85b306be023408182ef0a8610821afcaff080e16742a185b9102e3f344618c1b05de0bac50992f317d504660e7835f06c204642414175871a05d2241c53901fa1adc2ec88171f9a230c59a82ef139e13b43d2436186be03f40688b5f0a86120c068808d01fa1ca4a51435f81fa0d7c31186b716b90d7e07e859d01a2101c1af4265a01e0cea0e7cc5b01a203f41b0850b0bb2205c7e691fd039e230c1128c04839f0d8407e80d10a16176440b8fcd039e230c1128c1e839f09941b080fd01a2142c2ec881b0ef2206442788171f9a14e42d988c30676178c249833b039e08945e041cf85d62ff44f88b8300fe0e1c0e745e385e2178a249c3910fa9099606880fd06c2142c2ec88171f9a47f440c884f04ca2bb46298fef11862f5c1758c0484cb03f406883610a16176440c877d102e3f343b2826516061c7c46182eb183d099607e85d91032213c40b8fcd11860cec2ec881909260f541c882f904ca0bac91b8ada8927176440c877d0b3a124c313937705d62ff23b2c5d9102e3f343b288c305de307a3b2c5d91032213c40b8fcd05e2230c19d85e385de2f02285c7bd00450d8607e859d01a20d842ab8583219231e40bd88770a724f743c58fd10d261a648158817183e142c2de843509b613b4269810b24990d861b086b701fa2d721b0c0d101fa178c5af83f5011a0d84394c2ef0d32306a2f1d26b01fa1ca42f186b70bb22d8c40b88191f9a213c4618fef166a0bac5944729a4d6167407e80d106bf2bfc1af8b5e8c0b0fb436e87288233520408c417da3fa05f4302476187aa332239fc9ff016a2f5a38fcbef25c22842313cb030d222b92311c58529022aca2f1c6b715650d7e1fa854326024ddc9a682af189e0d7c61c45d98b3624122ccc12f20450d46068808d06a112361cd9346874b16cc2f142b1856209421d0c29b0fad0c561d28314855b0e84156430d8e16165c3b040fd81fa12342cc870b0b2e1ddc186862301a202342c086b70bb2205c7e6940d248e0e6c1d085d910361d3c3bc881d0ea21eac3b688190f62138c15688008c470c342ec88171f9a206c3a78779103a1d443d5876d09c61604068808d281a034404686b70a720bac01787b2861b034404685390b021adc2cc830d096203442c0808d0a721adc2cc830d0b3a16e440e87510e3d0c362cb870b2612))) (q (q (ReplayFast.packedGroup 6 0x2b41b545998b3a1a6433b929a8adf29cc29c8c208aa3150c5144549a6e62992271c53716090d36385834c895b138c54b4493a9924ef440b4489852212b21efd1fd14010ed61ec908086ab00cc17ec739053106360c693c485070e1c17e42798016001c0da427584f20d5414182751e650d5678f827d1e1d09e67a38f1504f23cba13dc35504f609f41438de284f73ccc13d8e1485030ed41ef8281050638521efcde9050a3d1a1dacf151e3e0a1c6ed4387870e1d6405e438788ae118c2328df286d33b946e681c51cc90d567a38de904fe3cba0e0ce611cb607046d9434b9c0e3cb42288df885fb37c470242cf965e17bc5a342b79ab63752019c2f100650aa60138e610de6398a144c1b70c4509be2d680e90a610976a6281e484b3027c72e425787220be49cd865521fe18d4466415d9e2642fc78b40798dca217a01bc3cf255500ce3de8bf316ce0bbc01b8033072e01e4109919b09fe1694967815d0b262ae41f0870b0cc20f3c12b84f104de0404082812f0842008483b804d066d095e17a82fd0c86302c5c4864d07061b6c7569449004d05761c394710c4d052e326906e80f30e5c1f092cf05f2478c21f80790b26103c3be82f9160e0f3c49880af26e2473a03cc257081e1df42444037806600dc03c82ef167501e65a38b1d0c9a08ec1c4815d072a2d4412c828904ba1e9a01bc2ef00f200dc93b865907ea0b3c1e782a9185e052c60142a982ba480a01bc65900f200cc1ed870b05520a640f992cd2046101401b80c7078e0a7c15b85be80f300cc1ed83f7072a01e493b81f1059e0f3c1aa815d0696300a1aac1f117120d2e1fa85a505221a64952864327ba218c17a81730f7e0d52167cae902ba2b2203cc07905530b3c313815d84760e2432682a880f31c2c0f992cd2046166407f83b9027604dc0ae843d25b60ed403c866906d1095e12b862682bb408c07f81370a9207aa019cbf316ce0bbc019815d06960fd438583df0b261dc42d28c0b29020a4434c855118b10f7e1ef8597056a1dc42d28c51181619dca4082910d3240747ee8c5927ba136c079843d02e620521a5c3f500322a2c53b9277145a0f3c0a5c699052216940f8814b27ba190c431834b242d057617780330e1605742c98493290215ba249ca8115161cd453b43df8ee20e1e1ef8c5082bb196400c803302ba0b3c31383870926095a0aec0490ee200ac6179015173d00ce177803302ba1764a4085930e1615be2d28c230ade31f2330c5a515c215bc58545d98b4a0fd453b82910d324f74399834f82e6218c65187bf21410576019815d07220be41fb840f23d61df4419834f09134dcc639434f960219dc3e08afa84af2b8458082318d3219341a7415d87220be438581f30b2e0fac9669023125219a40ae879b056e04ec09b91690d96179c32a90d516da2612019c2ef053219842c984891542095c2d2809f046200cc60182910d3217647ee466189122a8414c82cf0463027c16a840b04610b3e61d8c030e2a2ba212bc3f507ee07c433082910d324a949ee885f10c605cc0bd87bf188a0b3ca04829904ae0bd4205836c89130bbc81180c709111986a408c268913408c244872c8cb3102c14c40db81b632d2313cb8915921c545d846238a7a1d2a249c1530476124c72e45ef84762c7214ec4750539178e29d883e8bb303cc13745af81e626622b7c699052215467ee80f308ea16b414ec60104df16b42788217219e021c21e826e84c30a741338260892747b4746426f819644f206dc0db08ea13c413744838d06107a1efc3df15e501261f3859724f20122109c6e70426009a089c6990226052a21fc71d2771104e1dd84128843056c0b1802087d3165c7f4927323a24b5a1efcbdd0e2a302a117c33d0e3a4e02116c22d045e1f3a169c5a70e16163c1d682d30f3d09c61fa8550814b479c04d92950c2e1cdc2c783db0e164ea421f868d014a029c2f7866104e10eb62c787370ba90e761e780bf0b4a1c921b2cfcf27410d861fa88b7248d0d7e87684fc86ab523416742ab89ca0aaa1a0c699121906962d781a48227218c3df88610f92044a191d2fd01510b0e1d6829b27510ad61ef937f02ba092c10641cf9ab603cc48f4019856a0c8c00c82eb14ed006615a8019058626dc03e8a811536505c52183fb0b620c347eb8a2d01e6073a191c2b5058626dc03e8a8115361394533867701720b2c52a417d817219dc0be87248597490c3dc80d685871ef415a8a9b058628b416582f114cd0b2e38a82ca85870ad452182b500322a6c91c8a6705860b2e1778a768587169433b922709be2a4a15ac019245e0b0c17592950cfe1cdc04d83db0e160ad453889b3282e28f40fa83fb29ea02a420681a70e420c8c1cc42b5a45e0b2c16187370b1e0ad486b42d38976144a15ac73701364a5416082b5057a4cc432d82d3143e33c44d342d387b61c2c8f0830f21aa0d54201907d07310b2e94a82c30582479a161d2950136185c34686610e6e0b4c16183e914e10b0e169870b0b1e0f6c39b9295087e026c30b868d0bde19843318665059619b491780ed06be390c34c82c30f021d443e08a6e85a71c2c2c783db0e6e4a5421f809b0c2e1a342f786610cc6199416582ef01da0b4c4d98a61144e02d432a8d39149d0b4e385858f07b61cdc94a843f0136185c34685ef0cc2198c33282cb05de) (ReplayFast.packedGroup 6 0x34c0c78b5e81a70f549ad80d324ee12c455b40d3811a284c0118005156e02cc5968715091250745af40cba5e24dca026c04d031e11ea026c21708f6032c1cb80d3009a12bc9358272895f0bc427885b30e72196c7708ef70d4a1a9c78194971dfd0136026839701a64e34139c61502d1041629f8be081a7466c0b0921f018e034c12580e901220792065c0cb042e002423d8273020a505c9864105820a006c7e9427380a216cc7f4917b0aca487c85c94b321da430496787390d9a482a10bc0cb04e611ec29a80d124ee12bc079829d042e48d431144af87e2167c10d827d8f1e2194952427388f614d4082c10500ef281c34c84e700ed04162cf93d11fa2040640b801e819711ec00480cb0c0901361ea83970e160132065c65516ba0e5c1ea85b301961c4439c91e31d6e13c4139865b1dc23a8c77b84e704fa2c52065c39707aa0d145b4804d89e211d48cd8593053a041408080cb004210842578093009a07940f68337077a144a32acb5d22f6176445589d08c0b11ec00486330caa034493b86051c8205a232ac65501a2164c38592770b5a11d414e8601020a032c49886871c8212c455646558522034414e80f30b3a51ca10ac291042a0cea319c9d1031228fa313c0fd1531188e3498c988c2b14fc62e46058b06161455d45d98b0a2ad22d7c0fd148115be2c18b6889bb1a6416843418cea0f441a044b18b0a05a2246c3f10b3e0a74079821b0f1e2194461429d8b5a1c2c2c9829c88f7028c5ff441b91be532208cc4e1023105fe26e82548147106c0048b370146055e178859f178653e42738c1081470024051841b166e055c05985832992205c7e8862d10320e5c1ea847b02fe2b7223dd23705f2301a0bfcc071fd2159c0b081f3072e0f541fb82f9057245ca0abc0090146106c59b8bc30b3e27cc0bf8c1922f62b7497a8ddf25e61dec377947e80b301640ab82008837028c0048b37184a106c29f8c1088374b3c195859f0b72205c7e883f526024d34a6a86d702e610746034187830e1812051c0a317fd0ea623a82cd8b5a1aaa06dc59507ce036a0c9cba32999028e0048193146a028c13883a9144616142498a7501a20b34209d4a30b5e355a1d4d27701a24f642498a748327028c59b80fd24ee167c2a1819307ee0be41c88add0b0a0e6e3ed85b88327150c1cd858503250e6e3b88ad8869b0fdc17c8265872247aa0c9d4e1180d028e051819300a202cc2b7859b056216e440b8fcd299a2cda0c9c1930b3e0d342a1877104ca0fdc17c839123d6205c4b085bd09da27da1a6c9ab14b2028453c42b18b063092132cc0d0f322efa0c9cb3d146a272c1d48b2081472cdc38585b30146064c028854d0ade125c67d83f705f20e441f582b129be430c9ca41938b3e0b3413281930b720cae2c28adc83270fd42cf881710323f447e6877d12ca1cc4a6a86d702e6107456c8bbf25ea27b2051ca73059a028c2de84ed13e5028e59b81f30e16205c7e88965180e0e4420983ea801300240c980a2853f1b741174193a6f6046e7f0849681471ef400480a313d613b4535854329ce207440d876d0f561d443bc874f005e2dfa051c0090145040e566811b15c5028e05180d101fa29c453a89ab0b0213842cd853704aa16d4536881710320e447e6877d0bb2491c2468a2281470f540fa80a31356167427680d91446161497785bb14b2205c40c805101663f343be849324be0e6c5368201040616c417c8391029e02bc91b917314f200d40c940a3814615bc14f8fcb13e615bc00f80b310321df440b8fcd07aa2b742c2810305f20e4491b9247073608041018c25029e02bc2c9868727da45ca081c103180d0a7e4f980a30656007c40c877d069a2b72051c9f30a86014414f83d501462b721a6d2f517850cae195847b092d0a7e2ce92f3178509964d58a2325e62962004c7bd05e602cc00480511fc20222004c00904ca0a7c059834d261a06421a6c29f09da230c45588650b0a1feca738a24853f0144046834d053e3f2c29b86d909da1a6453d85810e550d364d6829f9f9603f2132c00904ca0fcc14f89ad261a106a14fc59d0312296c25b8a2484cb12c4004834d053e09941aed30d0d45099614f835d04c90ea62a186d2869b00241ec85bf011a0d3454185370db2160ca63434d81b203f214fc9ad14b62a0c9c28a2481b316c41ec87d901b2510a124c5df053d08be1c1925082eb465c64240098f7a05d400483fb255e4dec093800480130ea41fd92af26f600141cb81f50b660bcca1287270e725034430874f0a6e1c142d8800902c64f3c124834d0d7e08bc9f08ac50c2a37522f7d2af0b661ce21d4c3fb255e16cc967873882eb1ef41d485ef02ea1e4c51445ef8bde06242a188c310ca1fec2de84e7138117be0ba80fd1f9612c22ecc3fb07aa16c4a21822328a6043c1e194ff0dd645cc9fc417587aa05d42ec80d1014628a22ecc0231452375c2ec89b50fa61674a0688650ff612b42da45d987f61f8a2dfc0a301a111ee1fd839121a64bda0bac0fd08f6099402880230a72503443088650e9e1fec00f81751379099646a8633138a26fc13288c2814716548ac80a3041911ee7e582f287531ef41f9858507521a6483343a986ba3f4a1b5c69908f50d762c288aa824f14dc2c28126832314dc0934109821216c49ae89230752062c0c8824b06ba)) (q (ReplayFast.packedGroup 6 0x4260b4802880f301e411282f280f304249bd825d00f216741198bf102c64bca119cfe104c208cc5ec42618b3a195a03cc225001209740f787bd13e6284c03c89e484bb167456983fb044a2b7414885b106d63f5a10ac023000a0f6c8f140799fc2280403c83de8323185c173418789c22d8a0b0c67709c211c42da400d860a003400480d30b36061c0b0856f09fe4d6c10a85b882c3061c075816127aa48d20c3c305001a00240c3819101d64b3c55a421781f251b20c3c305001a028c1f8819101a613fc07592cf072e138c0c382f907ee085c2bf8929158a1afc36c91eb0c9a21043804217860a034c05183f1030e0fdc17c84ff09c603ac1cb859b0735061e27f84e30926155c0c38aee842b205c7e6940d014506462c28305001a034c0c880a282c30c1400680d302c2028a0bac58502c30fc4249415b83da079429992a6824b160c5fa400d85de003206ac59f01410036075816101aa4b3c7e980d5001a058498680eb0e160f840929301140100a6a6a80291ae103560758161259e03540ad9233020a167c25b41638a6e138c25b8bf082b7003403d822516562ad405a92f50f021db4276812a81ab03ac0b092cf02b6058c075816107c2007c40e8751102e3f3406a800d0e16049403d925f0b3e4bcc56084ed0c9a490c1bb86ad0cda19dc079869327662bb42d68e490876107a0b1cad301d60e5c0b083e1003e20743a880d5001a1c2c09281630cb65134132416380f62dcc276864d24860ddc19886ad0cda03cc05780b70e7e1a4ca47847504c214bc812415b81d600340b0870b07c2049403d82250bb2056c2ce85b925e620745558ab10f561d441c184ed0c9a490c14682a50661056e112941e81ab03ac0b083e101aa0e5c00f83f911be0014206412585f20e4c09240d5801a01ec11285d902b603540b18ab7016a13b419841638b365324979881b15562ac43a7829e82b708945968b0f2992206c3a780d5053e2c9206ac0eb001a16cc0ad80d51a2d05861fc85ef01d5056e1cb83d505f204960d594c4822318946ec8b28801b03ac1cb822501d616cc00681eb03da056c0b18111024a1ce438583e1035605d40cc84ad221a177431c93b721a9049608880eb001a07b40b181eb1ba63adc0928335050e085a088c0eb001a07b40f5825d0e160f840d583e101d605840b1822507f20f1458c832501d208540fc829b02224e9417480ed04c20cb219ac3fd0ec10c965da94391735085617085ad223a0b7c2b5805283570be43428215084105d60da81ab00e605d2006c22501d614cc006825d259e09941fc8351078a196c86a933f066a0c9488e82e1286e24a21a8c0eb0b6607941a885170a36196c99f82e105be0b5c26994c109ed0d4613c81ab2802465c87f8c8484cb1674132425d8b662682006c53301d60ff417c868504ba1c2c1f08215084252248e7895704ae103421f859d001a4cfc132c9db158a4bcc5bb400d87c21c2c17c826705c2412c16b866b001909761fe85b307aa391a10bc3a51ded08560fc83a08357435499f8073036a4434005919e81d703ac18282eb024d03ae10b80eb01fa1f4c10a81ab2992206442788171fa20974316835105f20c1409383fd04c90d465428a5d24e22a3212eca3d148a49c451941ab81fa03442d78a9914ca2a9c2cf894481d70f84385821701a2085418281270b660bbc1a882f90722375c2a68cfb07d6097414d81ab29ba03ac8114351860a049c177821106a112c610884b28907034431385491455085e10b830505de049a130c5dd0bbe120a10bc5b3042e15346eb8eed04c20e4417c82171bae16cc2a68305024e0f5439c8257087e4ecc20f869d2859098610b8dd70b66153477682170422001210bc215060a049c2d985530a6a0d147768739081609842a984750b5a1ce42058cfb0b2615f4300821709620b7c170911d0ad5085e2d690dd0a420b7410b90ce8963154c04e8eab1b923a7473d87f5095f06fc3ce44ad82ea4cfa130c59305f224a436586c9095a0b8413044ad85f20fe41ea836d119a14743708cfb0bf512262d684750de10c9e193881880af4fdc02b873d0c3618221f2c44f1efd0e96039905e869b01cc886421189fe0222092c125232e084214bc3cf0b0a080212ec2f907aa412c651424d89c212b44d942178b261c2c23a84bd291e15f434e869b09f2107c341824c838f071c2944215860a0894093c21701a611ec004821507220fdc1ea85b31c8e13fc14b825d024e375c1a6881726ca28a212ec70b07220be40f982f10b2e0fac81192cd125245a412e86b4824f049c0c7927714790a5e14b94171369085600480d3042e085451f4127824e287214bc9a509da14dca67940c84e70f541f2421781a611ec0049481042d09762f39120842f085c2ec8296842f03f493b8632842b50e454340d38c1a11ec0c7800908f601340698217072e0f541d28beb04ba31e42c1821504e602bc90f8afe84bb2fac1cb83d5259e097457f43a597e20e5c1ea83a504bb0f3c2c2859f03e21a64461864327ba217c17a81730efa21ac12e43a5869e2c1210bc00908f6013410b80d2869f49dc0464217842e189a139c3cf05220fc40f88fef109a215442b87cf0f6a1d4c17a88cf0e5e080210bc2170b0a16cc3a58168842f0fc410b927715aa28ac14887710d32230c578834f27b9085e00283a481a7) (ReplayFast.packedGroup 6 0x1567e88fcd00aa35c40e792a282e30bc400d415d872606aa0aac3d504ad03162b680c4818754b40614151849a0062093c0d10c4d04961ec85be821714cc1c34109806a0ae2082c7d3003103f623d8c0281eb06dc07540e9860a049a069c30501a5028e18280a281cf06dc07e40cb87fa1eb2062c5650329030e1dd80e68007031400180c281770d4c10240a78cb60246326823b257e3c8a00dc09100f22cac05389e50b3e00345e784ed003604945fa80b1999e16ea00dc091014e279400d9023015e13b45bb80b1020a16f2058c81d0eda4bac5f0401b8122029c4f284ed00f22cac2cf800d179e2b4c2c283cb003616ec40b88190efa0804101815102aa02c47e68fd101222f0c1fc80791656029c4f281f1127a0fd46b892a324be03d434a8bd9052617d2053c09100f22cac2cf80a715a649dc5f48233020a16042da881705de3f3492e8bc2814f0244082809100f22cac0068bcf0796161408e859f127a032c2dc815102aa20643be82030b3e16142dc88171fa20422048c00d01d2024403c80bb014e167c08580a107b242045dc817f02b9042e0508c42814f0c945a1409181d213b405d809101d200340249023259a05640c3810b07b202bc483808d0f1a03cc1fa859700f216cc0b883e927521f3405383c1124e52ca0b8d02301c2240c3e68015272616b423a843d02e105763e68e96821703a40c380bb01220034276815d021616f20aed023015e165c40b8fcd021611ac0ae8c32830f02ec006804901d201e42768b43204602bc58c82cb0cda278c93992fb030d03a6048800d13f603a450b831713b503a600680bb009202444fd80e92792064c48187cd13b503a604880e90327139c50340e9812202ec03c89d1001a01242cf89fb01d202347e983d90b6a095440b8a011f9a0e540cd91e3118627cc26189db030f122c95f40e98b3e239205dc0790122061c0c980e90b0a13b44838b0515ee48cc00f8817103a017c3f7843501762b12074c59f09da12dc9c994f1102e207436c87ef160a017c5628af7246603a20c9c0790122061c4e18fd30281061e4e885d9156a4bd43be88190cf505fe621823b177105be2d681c682c311f4a59415d89d207cc1a2865b0c9653341988ed71dc63afc046807b236e181a07fc43d04dd03a621a80bb8106193c23640938c72122a048c0bb001a01e404992770122042c177853f02b9024605d809324ee003402492cd2612408c1f481590496196c048840b018e14cc17781eb01fe4a240748dd51431057662d815d07ea058460b859918c505862cf87e90682303a0aecb53031e2cca049c0bb02ba024c29f8c69062e2e920adc65b0cb9024e0bf815d0176024c1ca82ef0a7e312c39a8c1081270f6c177817f030e167c0b080bb0a6600341fa815b012605bc0c984150b2618520b7c3f723de053c0b7829705fe502a0adc5850b3e056c0f5814f02e6441414b41938a66500c32d927b043a14fc5d24187a46602ea0bfc0bb00f2197a0b0c0bb0a6e09720aec0bb001a042e29f8c328197167c19385b88177032c03c800d0b6602ec93b83d905de316c347873923c60ed4085859f02ba058441e818682c316cc39c883d17662e840bf8baa82bb16cc39c868f001a176c77f410b8b661ce4085815d02c219e44a68b18830f0cec3ab884d260a2e0a0b0cb630b3a061a05dc0cb017600342d9873902c20e540cd83f723c60eac177836d06e202440b1c84303c9058600680cb0b661ce40c981610b3e1b4491a85b91e0e205c3628fcd0d6505862cf923502c5042e5a4875d1681032e0c980bb001a032c93b8049259a408c1dc80af07d2098432d829b0b020f242cf867709c21d1c0b0873b0b6a219440c92a30fee1a4c247846f170a042c94e429ba4ee4afca2f816924ee0bbc5c1426187ea0a6c2cc829e8197064c2cf82610b02032c33b84e102c2489c1778abe84c3064c15283db023a00340a08afd0b2609845778395158a49ec80b4261823a05041bf925f0db621843a787070c9a2b120c9c079032649dc1308b5c832701e42ec82ef02d22cda05dc19305de0d442cf80bb0cee13843ab922718490d460c980bb00f216741778757030f11fc0c38c751679064e05d80790326408c2ce80af04c2160433b84e102c21cec43294cd176909862ce858104c1064e05d858106a2167c065819302c22b1a065c59f0b02032a0c9c59f0b0213840c94351817601e41a88ab7017e19dc270873b10761dbc58d43518b0201e42cd826182c22c620aec26116c502ee0ae927700f20d441b58c7124ee533436c88610e9e02ec5d6436ba4ee2d721a8c00d053749dc61b415d801a057408e807905360c940a0807902ba003414d8b09062e2b1219ac3890476193478c91e91e910c965b4831716310a6e91a8b430b3e058e57385b91032213c7f7811d0535057608e815d028205741528b05158a0e2432681632999057615283db00f2003455a8325072a0bbc5ae8b19166e164c1c4823b0c9a1a6493d815c864b01e45b28b4d03de1b5418ac2ef166d0a9603c800d16862b9c08e8140853f0bbc23d429b82822baa132c3f51aae14149084263862a0a9a130c2631695097629f8c64846713845f441638db21f2a0a0c59f0b0a16e40b48028817719341c487068053205c7e894d510321df42c283cf052e265405d81411fa207c41fa822d0051)))) (q (q (q (ReplayFast.packedGroup 6 0x3d40db870b059a00440468539003e004429c80f5002a205c7e8887709da180c5894017802a004407a89fa802b00442a18001044a0054026801d002213b42de881d002e2cac1d88b18809b007400880e71f962cac1ec801101ce165407a81c7036e028c58c401d802a0044073801d069e0404024c5ad0022039c23a859500be0d1421e860103050076276801c802b004400a814d036e26c200ac14d000200541e683bf0cea0bac4f240158002089400880e70b2a11d41a2814d002a0d3c2d68601036e03d4a508a16802b52044e84011802a004408e800100a2012400884ed0036167400a805107b201342ca80eb0b661ce40588a69038e20f452b40519f960132024c22501a9005600a80510036022c258401580a2013400d80eb14fa006c0758001002213b41cc83f9023a0bac02483e70e16298c03c92cd120652840e480cb0fca005416b8c8480f30044276801b023a01e4046405180a2006c0c3405180020ff402683e70b2e1c2c028915920524c24067838f0a12087c16c87e480a3004408e8051011a13b400d80eb00020bac0248a6312060304065c7cd1461030600d872d051e40a4057801109da240c1e48001002a08ec153840b01961eba00ac01107ea13b400d80eb002a45dc2ae94f1208e0abc07986d70d2605cc0c84051802213b400d80eb00020bac02484ff00a201e603c80a3847616cc6eb854d1d2101e64838a3080a3241c068404d803603ac008811d000201440a8808d009a08944838a36809b00041128011023a0144046801b02a200244839213147a034440c858109260f243d882ac80730894000401b80020bac00d4011829a00041128011000626d2008c011041626d2008d3c92992205c7e68009003653344d2400985d60002001c01b02e202ca000c59d002200e402680030002002419580a310321df494f8078814713b42dd407980062b72026c0010f7a000c4f940398002004406c80e680231674000800300221ef401c8079009a02ca03cc07914b212dc511404d8006000427f811b000629ca01cc0010f7a0fec2d88003001226ac01c8fe113aa088c4f6837b115900e60018203135500460018001002229ca001c0030312000c073800101b21ef41ae4003809a000c01c88ab0b0a28a2026c00100363f84001811d01664dec044400380021ef401c89b507e605c4001801a807300e408e8001011602341fd83f3002203641868105092500e601c87110002053400880d90099022e9bd8124807300042d8808b07f6510c186822328a6043c4dc818b004221a400d400180022cdc0518001007205c407480c1156a2d0c94f88d10ef5028e000803902e228fa000c0390002055c000847b0b3e028c9bb803900022b7409380db1849028e000803902e229ca000c03902e203a405180d30002049c27885830d6e03ec110877d28d61a640b481bd27b900060b880e914fa05c400088b10175034e051803901a605c40748775029a2b9a069c171029a28a2000c12708fe047400040a38072028c2c2817101d2049c0ba84f101a62a8c07d82210efa0d5c62140d3824e05c407480d3091a03ee61f929f03761dea069c12702e22a7c14e80f304fa35c2051c0c1007205c40518b051612123409340a3814628a2060c14d0071028e1d3878f10ca5032001c00301650136028802301ce03a408a4039809a00e459b84ed118621943fd865f0b7901364e880398072028c069820f001a0a84182804d01a6028c075859f2872063c92e869910be21949ee878f02e606146b880fb141a22045008103073e285c0b480c10a6613244e14103801a40043648ca32a56107201cc181007204640c980b30466008c276859f056216ec40c877d0496040c1fa82b107b2165427690470d26157407984750b5a4a741a28601039d092e00d824b08f508ce08c85930e16064c059801b00720604119832b07523082119c0b3003613b423d859f0b7620643be823315ba092e94f84b714b108ce059801b046602320c8c1f30b261c2c23a85ad04a64a742be860108d60afc070819127b508ce2c9870b0751064e48c80388303505c01c40778a6e02ca01cc07713e5000e98684928003160c35b83cd07e2167c0f8925d0d320d04450816910be21844328fcd27ba243427385050a061404427862f030a060413286710cde1a9c3e8871901f611cc3a686c301821d7c3b187490fbe1fcc00184230c620b2412d874500020c2c1848038823308cca0b811900a2064c4838c1a832711ec02885f70326023456f423380a2284c1198119120d08ce9e483f100a2124c509420f91ee13b47e8881724250046008801a84173f2c00d4209828e05b2068c01b1465014606880510035035600d800d1506296c4d680d5146d08167ff80268163160c05842038166006a100c08128b6192c28385e2822b04544d6414da4ee049a08ac6911371030e061854a815b03ac4d64011822a056426b80ad0022074208ac86906520ecc1f18207029a082a056c5b102be056426b81150159073e070820c838f43448f6820e835743448f68208832b1584106418781d629f2045c08b024f0bbc0b88127030e05c4068841b0db2241c29b860b2422136c21a80f3004e20a426941938b02106a0c3c2ef02e2061c0738a3d0b02034452082710925049e06880e714ea063c093418782e2034407383ff0961) (ReplayFast.packedGroup 6 0x2c60358440815b000463340a380020d52050cb430d8a2da2044c07d05ca3d0c7a486f71f7501f635f880f1e863ea437e8f4a80df3ba40378ef280f31b6c500406f8de6009a01cc283021600e405e845b1ec900e6233940e803f0004167401785d6002404680390a8e169c2c8825f0ba6066421e9225002e43bc123840b07b9005e004808d0072151c12f81990b2248ac7e585a726f621a4912843d0cb60d142178783015e136c3cf81f307ee0e5415982c1057607ac1ee836300f6091c34980172132007c325805f04ea01bc362871317fe498c61b406f8bca2da202fcbb90d8a2e4200bc65b0da2005c02f801e802f196c368801700bf192c7c48f6d088a3e9a01cc06f00be00e44348009011a10949669023094a05640668021020e0e5437081eb07ba1a7c035824680df000417e405f80020bf47fc80011f9612948118009011a00e4966815903a2077c0f0865b019213dc9bd88690a324bec8d1869f09a601bc6ea89dd163a2ec45c4869909ca179201cc00105fa00240469023259a05640e88fcb09ee03342cb886903e616b421e80ff0ae6133c86082e71ff1007e095821d0ed2017c58a4017843a275a004c00100124b4c01c40098012007c00b83d907f247fc0ac815f0b2213fc0f985a909de0d1423a82dd222a15f416d908f09f9005e004801f00f247fc0af91e7093e005c2c8807d0356536c34785db01120284911865b0132102c14040a1a2520784045c65b050102265898b71172e0d845c7407d85d6002200bc009003e01e48ff814f093e005c03e83cd0d8a022c1bf924501121554a688b1881172e6c18b82eb17b1022617b837f093224da03ecb69299a21843e4893718ad005e03c86d1093e0bac1ca801716d21b145958335163101e68ff815902be0fe439b9295013649fc17591d110261aea00bc1f123fe05640a791e725760bac1ca8079079a1b14a6683f510be1f0c427907f002e060c34282f506361d1418c82a307122dda03cc0af299a217c3d887c317ea2ee41e4817f0712098a03bc4870d1d007e0008c41003e13fc030c0010425007e0308009072a0bac00f92cd02b20e541ec800909fe07cc03b81830d0a42cc180913b022e030a03bc00100120f6417591e3072a018c8408065047631cc95f83890cee449478a406580022eda031c00117e5007e0008bbd17f239dc36883348013002400f92d317fe018c27f801f24320222031c063003e4b4c00482171685018e00f92d3001227ea024d44f0e31007e0008009003e03f402889f4803f0124000801e809300041f98049142a2d9c62a924701f20d92024c0090092018638883d90e72478a024c001009200044fe8217168d01260248051800201f2024d2cf143500e603e80108053000462040178cea19cc5f440098012005c014402f80ca0382014c0010012007e27f8fe10425005e90c82108013005c59b8017003e00241fa8bc3248e403c38b401f80123f2c1e6801f1831005e00b80290012168492e885f0c522caa014cfcb00120f342d090c716b9005ea0b8016803f1b142c38062802f27444f980170012479c05785a3003e3f2c1e6867d13c9007e1e690c71419005e00080090e2217ac008400d80023202004c009002e00346128009002e00345b4801700120034a0b8a16801b16548ac8159205213fc0f9870b0019005e0008c2300022d9c10b80108013005c0048c25002e00245b49417002e285c004c3050e6e002200bc0012822004200ac00127f900460008a14801b11d42d484ef0afa0d7c9a24009a26224fa001c29900030004004800c800300543de800100062d0a000c01f000600042a08c3280030004008858507ea005c00a40018022161400f86b7002a0474001800105da2f442a18140803f00540b8800314f9006e1758bce802b16740018011002a27ec25b8077179d0056001801500722d0a00ac015002216142ce85b900061adc059801b25e62f3a00dc00300020b1c01489de802b006c008859d0006000405684b705d6296a008c00300222b9a001c0150092007c00a802f0166000c2ce89b1096e1a82024c1710a69007e00f8014800700bc001801500221542017c5370029007e29b8002802b00541778000803b153473040178826049a00ac011002a48d4000859d0b7220643be8017253e519400d8aa30bf24e1c1758a62802f16740088015003628a42658b08802b167400a80170166000c00885850b7220643be929f28ca17e49798a62802f00540018011002e4c34514801f103a206c3b687ab0ea21de43a7802e802f00542ce85b9103a206c3b687ab0ea21de43a78017003a00be0088001058e13b40178ac4803b000c0088a28802f00444e140158b3a006c00a88ff136a4bcc0048a62802b004400d859d002a4c3451488db09da007c40b881d10363f343fe87ef0ef21d3c2ab838b0c42156436c85f104021b0436386970d2a143403086b1086d005600a80110b26270c2ce85b910361d3c40e875107b60044514838b0db213b423c8ac4802b00449c6859d0b7220643be801501ce004400180b30905005600d8011271a16742dc88171f9a00e407394cd147d00460a68039003a005c024801101ea005400e80170b3a039c0508fcb164501262c180110d6e02342ce858309da16ec0248816809b11d485b401d802a004407a8c430022039c23a80170b2a)) (q (ReplayFast.packedGroup 6 0x16dc0178dd48077011401882eb0356014401d8389029a1f341c1818080773a3401d823b2856060201dd42b0231007e0b480db008a00c417581b70076010c0c8809300a23a340a6811906fa007a049c1b7008606440288e8d047606043b8801f844a007a021c10502020e1402880610ee2041c073810302a602d40868e5d0086389201dc16901b6011417780510076024c03f81b7071a02746e0409383f606dc08a8106807705a406d8051036e06ac022803105de0bac01d81070716196c0648eac807700ec07e87cd01fd00ee01d8c850126435201dd2cd007620e410e849106e5039e07a800f0205036e0b482ef0021016e0ae9172808b0bbc022403185de00c4022c40b006b06ac008403185d6050402281ab081200c401a867500c500d6031928723ea19dc006804f02fd00c602281ab05d605048689287081247b48c4805b006242048f4803501ea02d471740359b9a3abc1438eee80634a1c681918923da47a401a8105031e09ec0f2824f05ae00c2022c2eb028247d494382ef01ce046c022867501b60f6c02740e782820bbc09580eb05d647d48c491ed23d24a1c01a827b049e0b5c0738f4f1cea0c447e040e79a06102402d803103ca039a0a0c2ef026b0144008412d9fe6357a08ac15307160962043c47509de16a42f9808709a9043e277858d0e12475a074d47d21e617ca072c53d0c41037e2ee94a881b3163493740a78cea19cc5e0407195a219d4581406d8c8a2ca433a8b62808b252494a81850cee046a001d33d022e000c17782df05d601141fc807100da07dc1de81f5035a4314373406d875e0ef479f80a701b2001c036865b191d0366a3c80de814f07d40fb87c701b101c602282df05de000c0fb83af0ae20ef42bb81f903ea0fe40538f3f0f8e14c4038802112de10ec04e90df191e036604e80e8814f0b7c1778003077a0394862810f0a320b7c1de90c505d60b8c17780030af60ebc2b884cf022a029c06c41158b9a0c82087c5710ad215dc29484c1013a196c64785d101b101b687c94c4808b0b7c00181f7077a07d41fc8045267a0db41b7806d035a039628e80e4808b000c1cc804481b307d40858103232a0402022c00305de0b7c175804503ea07dc3e380f301b103a66748c8919ca12bc66940d983e607d404e8ce91912334c0df89a7149a287c5188a4709d603a2022c09d0089029e0c88ce8808b0e6406c4003808a0e5c053840b0005029e0538cf3008a196c67f85710ad20b7c2058ce50ba6076c2a381e303c2334c4cf8c891986009c13f87a0814f01142b885690982102c2ea4045875e0fe41778045081a029c2e680e58cb633a467d86ff19fd029e09a82eb05de011426d81f303ea03cc27b8117014e039408180eb01ea0414074c0b50f1903960f985691a320364336827726464b7a053c1170af607dc1d78569077a07e41e28337239e415425a8681037501160fc81f7022e00841d781f3077a0b7c17588bd008a09dc9918f0b007a421419b80e501d234642428115014e0502072c1f3264642147858571075a196c3478f0d043a2eb2022c1170ad2011417588bd021e03a491580e5088202cc2ee85e7210a1a347868bac821f036464783c528024672022c1f903ee00840228043191a22f407280e981d203ac2758cf681cb15a4839931103c9037e6469197191d036664691e9191d00ee01d9182801f003c24f80cd8f7a004202dc40b0349003e007849f00b60e8c39c405b893e06aa007c7bd011a00240878c471212016c09683d901b216c4492800f040d016e08787bd011a00241fd83d900b606c406f81950445016e3de808d00123f2c00c8225021e127c02d8727188e24240668189030e4f3407540cd87b203340a1800f04020652066c49f019a53fa02dc3fb22fe0f641fd810f01ca1ef4046800903e6459c02d806d22b205242b382b2825b043c3de808d00120fec1ec81b10fb243f443e822281cb0834072856128a5043e1fd917f0f7a0234004819d034621743de808d001206740d181830032127c315810f29fe07440968192834b3abc6e681c31cc9064e2a681b30722064a087c1a30c561ef40468009033a060c00c849f021e0f0c0c940e5840e08340e98242801f0feca21800f0445033607280cd07f6037c0d292cd023a0234004801900a2064e2a6828903261fb2100c3fb28aa0742093c051024d00b61e9861f0af21204426802d1fa208b410c83030435077e32d80c91ded073e2c580fa83930be41fb83910dc20dbc13382f28003000416a4033800200ca00cc0010031071e00085ea837700044a140c9800203220d5c0010479064e0008e76832300041a4418f8002299a0c4c0011405061e00089f4830b00045074181800230ba0bfc00118e505d60008b6682e3000455041698002308a0acc00118d5055e0008b5882a300045a3414d80022f4a0a0c001187504ae00089fc824f0004540412580022a2a08dc00113cd04660008bdc822b00045f6410b80022952083c001172904160008b7a8207000458e410180022e7a07fc00115ad03f60008ae881f7000458340f580022b22075c00113b903a60008ba881cf00044db40db8002286a06ac00118dd034e0008c6081a3000450440cf80022f92065c3cf12bd030e0fa80a929ea0b4c7a2406f840a01ba060cdd3037239a205ec429264902ce3a0804b1055) (ReplayFast.packedGroup 6 0x7ac1b6813d29d501260168103000a4aec024830500c31b4420b8f06809300146198273020500b60ef8005800a00b439b8033005500b6634802d26f6142c0028c4b00ba2bdc1e9858b00c20fbc024806f17c248841cb83d50d7e53d40c583fb065e3d142d5937b03ea0d149e7865b06ce051403e80ab078e172448e406f80ba2bdc923885f109e3fba030c05d15ee4dec0028c4b00c20564a278fee805b00b439c80050206169c2a3877318b900b603780050059018603080ce805b017457b83d3189600b43ee9291139a21341778fcd250501be0028c4b01aa2d6c08185470db610e4013936f01e6217c3be806f14160bbc877897080df017457b937302662f9a002c00500de1cdc90c80bb012e03445ad8be705e20bac5059417182d0346016805d15ee2c9c17887dd139900b602e8af707ea1f7401640bb80ba2bdc4ba8c6316a602ec2af8c30812f0a84083805d15ee1c3c07d871505de305a037c00500ba2bdc0698061019e01bc38780d480df017457b8061019e0f3c00280d3006600440be801e800b02b402e8af70b1a1cdc27792192456001408e82ef00de304c4bf8b5701d631b2037d2150db2491c013885f105201bc5ad8097242101be02e889915ed00162c684ef2456486439b805d15ee001436c8027024a406c03780d1139a4e145938b150c9a0bac59988290701034602e814880df163402e8b5b14164844a0b80f3182e4d8c175901f01d1017602e859524ee01bc06880f500124aec11a802281eb0344037805d068a292c2a780438b4e0fdc1ec87d923fe16540f984ef08ea045430092d90086060c1c890d281a3003c5aa8c4b07da017403781030b4e1dcc2a3853323fe053c2d28179151d01be007805d24ee034407a815680bb02b4037816d02ee017462e927127ce27e48f88bca80bb21340bb816d00de003c07c816102d2273459f91f10d8a1a3c02e41699f9a05dc03780f902c24a940b4868f23e20bac4f7417798ba01bc0bb91f1140d05de0b685911fd2006403791e7015e003c0b0817710aa213c3da8181139a2c9c1e8927505de2cca0c0c771081e312a0bbd27117c105b607c8c6882d31b4420b8efa80df479c07c816100de1b4420b8efb05821a3a037c16101f2003c8f380af02d23174037811d0b223fa400c8bab0cb6046404e807f1b9501be037927105d62f82037c4e5023a479c057800f0b2207cc4268855109e1fe43a884d9248611bc2ad8fcd068a47ec6258b150cb616a49b794cd25c6103c36b80230a2a01ba0b4c16916a6505c6074169855630420b0c16101f31cdc07c4161820e47c400781610ce628145a9941705d6303a0b0c00f14162d6c099d41705d6305a07cd28b02c2164400791e701f20bac34781071dfd03e60578169242a03e45058b5b06b6318a07cc6991e0604cc86b8eff098a19cc72b8a0501f22d4a0b4cc17181e19cc17982c11dfd058694591310149041e08386730cea2f7a0afc22516b503a6277810f227a03a49b1415d82be3ef40ae8fc482bf057c37686f91f65057e7df86ef1f5505763798fb082975204509814b05d620120a8d22f006505360a791ff0941052ea408be28293148c57b411182221edc4e74141816e2bf405a8be880a3014400c4001800205c2085c10b159d04ae8dd94aa824f102ca5c40fb81da1a3c07d8e2e823707ec250946b1869040e34581018db23132030c2f100c200aa07ec6d11de5018600f8699003e0bc4008941705d60e5403080fd1d6242fca6540fd81fa040408d815081fb3f8407e406182064dec0308fe102070bc400880f502050406178813481fb4dec030402b805605d400880f5a82e007a05dcca7017503ae2c58341020100a62a381e680030004014402b80560182073c0e701ea03ac07e8dfa824b178420c411b8712040a037c6d100dd046632592b2822b163423a8358821b0434a748bb2821b19d43398b7482170a8407d89e1016a2bd2083cc630cee2f9a07dc0b713c103365038af718ba1f74634402b801e00aa05cce331f5e373a015c0fb01720334083937b05d6007c0d5840b25fa1c9c04f80290056049411f810a8057054c0158e5c8173033405c80b500c502e603180b9020e00a406683cf02a607f43c0876d100e02b205cd37b02e102de05b80b915a5041e3de8134820b1a0c2f6402d87a608a401641018d324a949ee920f0c22217a016c5a5005903fe7448e1b037239ca07ec0f5089a383a07ac0e701d6118c2258dfc81d7119c23283e481cf0d2c796846908a63dda027c04f067218fc4b340db9cfe036c6e640e1887a153a06dc1b91cc903263738093804e019636c82fa80b714548954051838201440dc81c51cf501466e481bd1b75013e19c804f08b6110c6fe404f9be6113c7ac4045a4b210bc7ef804e808713ec0b6403b8b4e151c3cf40318a3a0252016c1ef0ce600b2017c2eb17ea0bac018864d0da200bc32d8f4880630e245e7402f8d8a2f3a00fc01f038e036a00fc16901b6007c03281ab0e161024022803105de0bac1fc803b0086024c028805b259a0024811808d0336130c245802f02be07cc02880c9208205da064c009011a066c859837301c20084170816080b701140d584090e1600c4175865b0712016c0a680fd0c9a02d410e90d5297e38b2049c0430712049a028c1f7117e41040c64043808a052a017d02305be))) (q (q (ReplayFast.packedGroup 6 0x15456d8ad3027b49c442a875100c5015617782f1014e357c42a875100aa018c5e0405585de0bc40538d5f109a3f3492a800d09e6102c09e8055180904f605f8480825b2c4459a8aaf0c9a0184096413385e21ef4177813316422b4c291800c82671ef403b840b05de19d40998b11155e19347f788550ea21aa4349813082670bbc099858b15b904ce33a800d05e200cc48d871a8263196c00684f505de0bc49b181310a4e11d46ad80a11ba901de006848700ee1c4417782f10d1e029c77f40778266003417782f100ee4a545e492950f7a2cf45c5864d027a30a42d3888f0cb6307c33b8fb6827b4a545c5864d0a661b64a6688610e9e196c11787071f6e30341c48677090e09cc5fe407782a200341788076826748c40064113a92e44f2050d19122be34bc81c407f963204f44e880a1147e0e3403f864d0cb602746f3840b1c3502860ba8b19027a19340508b2b022604cc5a1823b062e2da42c7809b252a1c8c95d92fb24022d3440886db1e4104ce1ea83970641044e326813d13a205d439b8b69062e19d45a192d3156a040409640a19632193409e89d102ea0f5c099873716d20bac59b8113169a0fdc1ca80a105f205549698ab507a64e2c5ae84ef08ea0d14080812b1b020acc81c40a1966e1a6458c864d1686028436883891e9242fc7a8413396320bac0518133166d04f658c815116d20bc4595813d062e2d0a09ecb1902ea04f45b482ef0e6e2cdc1398132827b04f455a82f116562c641838314827b05d41788b2b24ee479c5ae80af0cee05445b483d124e221543da9275062904ce0898b4c823b0f3c95440fd8c7a520a031c06101521aba006c2f1001a007a019c3d307a22b4a006c7bd00660034031817507a208a41a0817f24ee073a051c3d723c5006e1cb81dd014647fc0eb94f5072a047401d813301fa2b9c5a18c2d1886044c92a8bff10be213c7f7801a81fb196c09980ab03ba398c051811d026602ac1bc81d7072a53d401d839700f603f405086c50626315c36d936f10c21ea414640fd8146196c08e8133015600ec1cb80fc8267075c051811d00760e5c0ee91ff29ea0e541bc805f015204f42d2924915822e340998ba0827b2aac5898b1f02673fec36288530e9e1c0c36d8b9a823b078c051811d081625ca08ec65b0146078c2878023133e046e07880a90db23ea2088c401245901f6076807c8217042c7668ee3019a3afa085c10b01ca041475c410b9d96033c75e40a3821600441cb80a28217102c0d5402b823a00aa002c45f0009041e2308004820b1174002408381060012081c54500090406275800481f7116c00240f988b2001207ac465000903c629d800481d7115400240e788a60012072c4510009035e227800481ab113400240d388960012068c4490009033e2238004819b111400240cb88860012062c469000902ee2338004815b118c00240ab8ca20012054c64b0009025e14a82c2812b15ec062405987a60162048c457000902060408004810b121c052407d8d1e04440368e2e80df07b40d9801880a3079c028403980720012030c4df0009017600286491d8d015e36c8a12809f0214002404981ce0012018c04f000900b602b8005815a01242d5802d000a017457b80610062153c3b98c5d28de1ef4503403180c200b402e8af700623174a379373140e0bc45f04031809202b497e8c4b29ea16ac018877280c302b402480c318d101260378049012202b404d92950c2e163c39b8061000a01740a6809f25f605ac3298a0709ea49b41544049815a01bc024809b252a01848e8404980de02b439b934b01220124030802d00ba2bdc62e858906ae01f44fc4091815a01bc39b8061005a001402e8af7029a07fc0658c5d26962f82037c049005a017457b806f0ffe31a2037c061005a001402e811b15ed01860028a8f16aa018403e805d15ee1dc4625855f18d101865aa800500c22a3c016805d15ee281c0378c5d26e62f841759417182101be056809b0d924a5439b934b020a1dc4a408c4b03923192030cb5500ba2bdc63480610abe312a030c0050ee22a3a016c0ad00c200b40618b54805b0184056877b1f9a3f44016806f1ae24a8c079869305d64d8c49f402d80c200b43bd8fd100fa01bc4fc84ab17f501f691780ac80df1df4002806f03020062037c80b015901860308049005a1df45aa81811865018605685ab00ba01843b987bd0199018605694f5000a153c97e851d012a312a024c005151d00b6024877f0e9e1f143bc80ad000a017457b802d00c2026c35f807d0152312c080806f06fe0d0c1138a9080fb02b43bf8779009200b4030809b0d7e1d3c3bd8fcd000a0c8c037807d299a2a4203ec049015a1dfc3bc802d00c200143a7809b0d7e0c8c037805d15ee0f2c3e2877b1fa2054c1c58877063a08e432d922f174e02440a5406f947603945ab4061815a001402e8af7152a31b429e81cb02e605eca7a8b5a80931e1442c87810f6a1dec7e680ad00ba2bdc02487371ff6018462592fd16b64a9460b82eb112a0bbc085810717ce035c5d54061800a2a541c5805d15ee0f2c7e882f701e2501c0af8c1680930c14002805d013e02b40a68e68805b1e1442c805d1ff62bda002c02d000a012401d85470bae01bc6258061072e056c80c809480c30124016803b000a0182037c3f7072a478c0cd91ef0756) (ReplayFast.packedGroup 6 0x3547b240d981b23dd40678f9481b3032c07c8f7e80030364000415382a600020e3d163000100a601480008227044c000405380a60002088c1110001071628780008087010c00040e981d200020e1c8b9000107064338000822b045400040c381860002087c10f000100ee01d8000810f021c00041bfa45a0002059c0b3000106f61d680008377200c00041b3905600020d6c79f000106ae2938000834b17cc00041a3890e00020cec32f0001066e8ff80008137026c0004195aa0600020c9d363000106469aa8000831f4aec000418da52a00020c5d1e70001062649f8000830f3f9c0004185908e00020c0d073000105fe821800082fb169c000417b8b8600020bcc5c1000105de2a3800082eb16a400041718b5600020b6c737000105ae277800082d3175c00041678ba600020b2c5d1000105862e7800082bf1734000415b8b9600020acc5c70001055e2c7800082a31634000414d81ea3e9209fca4b0001021606a80eb1c1501a600084ef0b52433c1718526806b475c000402b841215f200ad0d7000100367cc800722b50006006802b00020052010c65b027d007e0428034802b005400f401783ee0082008c0110a8e00cc0cd801707264fc40f580692579005e0088547149600cc0cd839503d647bca7792bd0b22005c1ec9468802300cc008801f26f60052055c0ab00bd001606280051edd031e0638e12826b146401840bfa2020792052ca0d07a64a4442a87510ce6018a02bc38b0299009e3738057004d007650889c5017e27a200bd2d3002d00067f087bd026a003c04f800125fa0074144817080d301a4651409780224b4c00c800f13a2029450b877114022834339859103e602a41a284dd07d6025c4f940a58c1e02920a4c14902a1053e0a78eba82a305447b04155a36e153a0a9c5cb0e8505467bc80d11c11053e6e380d11d91053608186c50ea9052e6e180d71d7101860308101141905260a480cb01ae37d20a4cf5b01f637fa045c12f0116370c07c8dca811702ec04541459b7203546da413f8152372a045cebf01f6022a09ec38d009e073209dc30f00bd04e609c813b01ca03ac708413b9bfe03147c040538b4e44740298786827338547d280e71f0d04de09b8f67018a3daa09bc107000a3e92037c06f0e8200e2099c6e7004e0c3c03241138b5600c402493b502264f92098c0eb1b8d01c6569867700e104be0458dc6825b3eac05d8f9a823b04747b48f9b01f6384a08ec11d1ec603d46fb411d81220014706411985c648ea089d053085a1d0430e8db081e703cc0898ebf01963b32089c0f901aa3ae207bc0831b950036006801081e73b2475d80cf1dad031e70d81051bed02be7098e1b01ca380a053cf270111023601384770dee1bd4771400980120232045ced7020e3aea036c06d0115028672680eb1ca5022e6e18dcb019e371201bd143006d01de085804b0d7901b60368ebf01a23b32036c0eb020e3ae202ace2701d638b201bc84906e500ce01b80a100aa01dc183803700ee193401980a10cea01b43de805501161374559408b806e028433a808a81430bc40368be9006700dc3398033011700341ec91e5026e01dc0a882f100da1a3c94584050816031c0454033806e19cc03b864d00aa0bc4019929102ce215203bc15105e201b408680370f7a0154006807701420f441489275015e479c0538aab023a2c5a053c3d1068208a42c58ac281431ebc3da8fcd10aa49c49528b1680ef0bc45bb406d85e201b45bb82f1006e49dc01980550cea0fcc34c852b01521aa201bc0a702e601544be803680db00340508486806f00dc23f81510f7a003458f80a100ed00de01b80550d32519c053403781ee03cc0a887bd00aa0bc40368b3116c6193401b87b1106a04e2079c1510f7a01541788b1f021a046426e40a782a21ef402a82f1027603cc0538b1f16fa2ecc086839c814f04bc006813305de044c27990bf01e604ec0fd840b014e04b400c40a785e200340f581e50a8e1d04053412f82660bbc08990c1217e0bc4205909b23ba0872089c13d0cb602ac77840a1801a163427a840b02a20bbc17881310142044a079c00d0b1a13d409e81510f7a015417782f1025e2c7c5be85a502ca03cc23a9363010e457c08990c1086504be006858d09ea04cc205815105de0bc40978113026104be00684f50266102c17782f1014304bc09b847526c617cc05090bf056d04ee0068133081605443de805505de0bc407b84f50b1a49dc5658ad315760a442d2864d28e61374079866d08ea4d8c2f98931014242fc6ad88c681ef05445dc81510f7a015417880f715a62aec1188b0281ef04cc006840b080a102417781f323ca1644063812f026e04ec6428d5b0b5203da09ec69900a904ce02a8699001a0544099805505e22df49458acb0e2a121c5d941339e0619341778406825b0e3432d80ab009e379a063c0c7001a47fc0f982ef05e20ed48c68249066503be70b8f9f01ae3e22053c0310c7a133422080ef027d01de2438b6280ab003403b873705de30943de807f001a01dc204805523ca04ec09b812f05de0bc493b80a70e6e1a3c205812d16de1934168869309a6356c32d827a825b003402a928f00ee10248f2813b025e0bbc1789277014e164409e8b830c9a0c5c1688bfd0d264b4c15a80e109a501563de807705de0bc409980a7025a)) (q (ReplayFast.packedGroup 6 0x572014c13f0cb600b40ba801102ce102c0f68431236a0322008c65b005200ec0088435007900ee033918e805301bc1cb802904d20e5401d8177081606fc2b18053027600ec0378397024d00a6037803b016a00a490e841100de0e5c01d805f016a00a4037839502ee00b488e8397061e102c20191ed038604449468108816b01bc0bb802d072e00ec29286d108160572037c0b700de054405a81be80df05dc0f681eb033202dc21081f9068a4ed40378004816f05dc0f581ed0076019c368874101f200b205ac177027e05dc0f681eb033210840fc834500df4ed4037802d02b612f200ec01d019e02dc05a8b02819f007405b8bee8197161c50b40598b160f4c2d181f10db20fd465394cd2422217c432877d0c5e1e3c02c821881930494044408380720dd479d405b80b6020a05cc65b034a06ac02d8ed7026240f2047c0cb029d021632d80f280b7033c06b80bb1d99002e0a88137094e4964068800b000e016a041cec902623b5a032c0fd00c901ce6fb80bb1edd013e98c8024809700cc04e4047811e12ec06e4045a18206aa018c0a51385003e007803120d2011428d80d4801f01140bb8033001e013c04189b4801f011400781a702ee00cc0b98047009602044ed404b8d26011428d817703560062023c04727ba28c2023c08127ba271a022c54f006b0114018800f006641a40ed8047042a3f8407e8035237643544ed804b036500d621681250db200d2023c345001e065c01884a9238605d40234045801e153c0c7803100ca06ac0224047808e127482b931d0bc20d1a022c54f03b600c40329069237609149da804480cb3fc482786892622064c84e8151098d012e08c8120808b435402f80b8806b02147d08e1901ae3e2a007c03120d2019428d80cd008a00c401a80650a3605dc0228033006241a486e840b009605f48dd8073037a003c06440d189361862064c6d1213202e605480ee801f1b4400780c921aa017c11580b914910326069808101062942039c1f5009646ec9da833d04a210ac0de83fb07aa4cd2032c045006201940d8803480cb01140188065006b10bc92c803480cb00c40ed80c900e600cc834800708ea46ec344842d0bba4e748868dd500ca02140308fa0819300c4834815702a21a24217842d048a001c0d882790bc217740ed81130dd244342e280d080e70114018807303620c7a039c031068a076c06490692376324c6ea8073221a17a42ee909d20ae15f40b88278808b00cc0189069237612a4023911323861d6c24e90570bc2177484e94b7068a0394022911102e205ec9ce81af038e076c0ea833d01a20d346ea40d180be01940684045a0ae41a48dd81f5077a0ebc98e81af008a325403981db1baa036a072d057237605dc28983bd075e4c6498e8045067e01cc1cc884b01b7017c68540318066428c018904f213a146c424883126720d1408a80da802b452400a40db80c204ba06acdc7019f372c06a8dc4819b036c06780cd01ae386a06dcfa31efa03ac70640cd81aa033a065c14b019603ec6e24001819a039400080db02910396066800101ca37fc70480d51c29039607280bb01ae3e1a072cf9d01d63de2066c0011b9a196c09c815f1f6e03ac7c7402582b205e43a0804b0946125482b80cd0bc200940a3817709f903760ac81790afa42742f0842c804b012c0a3882d287d0006000865b1b9a041c77740019a060094072815301ba05ac01a8001008e0604899814c830305ac000847502a2145409b40dd804a03740a9cd971ac6184c21340dd804a340c0a984b903020914344819520c63e9402880dd1f690606012865b1ed5054e760868901ca009421d8153296e1d0408290631cde06e47434153a0c605360a68f9c81cb00946fa8e1501b7184c2168613086600d2012c0251bea036c70880ad1c12039470e814582d60912028c16b10621d0402840e581b61be470840db81ca146c0a2874101b604120a2c0e50a223284681811481cb328468181370d11009605d80e502a600943448d030289009601280bb0a36060407f8ed883031d0406d415381ca009405d80c51f2e05ac3a08368804b031405d81531f2e46ec78e828523763c748bc8e3d098205ac0598e59048a39b401282371f59054e05d8d03020a03fc6c2815302df144408a41539a0604140a2c0ff1b0a04de01a8115008e415c2f085dd0c6e13f2082c01902ee1a2207fc15f03450396323813701763d840af8f7081b305640bc904f0972427406640d3828a36da042c0851c0202ec7bd40d19f2202147dd40cf9f1a02ec70140c7818e033c70180d31c19033e07a80e71ef9031e7cd8e1301ae3e12002c0c7000a3eac0838f6880f73b4c03d80cf01d637da066c1530afa023c0b3407b9c3603447b7403f80f600fc05d80fe8123055c0c0408d8122036203bc5ff1855019e0bb813e807b05dc0854011807a03940bb806700d60044066810a807b05dc00d8105007a07a403b85250cb6023203bc65b003605dc03b410580660262072c1050066039400d8ea6820b0a2c01980e51d9a1bfc1458177006603940208f7f1fbe1bec7c140e580824602066c52d0c6a05ba048c091015a0392048c0cd01a602447ac40cd819a3d7a00bc17d0392005c02640cd819a3dda072c0d901ca04147aa41c982a207e480140f98a4a0222053c641014d036606c8f5d1eae) (ReplayFast.packedGroup 6 0x14000801902d6196c05480031dad001600280210002012a001c101000500160408003800e030c002803302ea000c00381bd035a0f6c04d816d02ae0d1400081f30336062c04b9309003e05548ed92fb0056002c01480950a61001e0198003000200645068a17019602a405280571386025c4fd400580fe001c019816d0006000400c8a0d000a05cca6a897d0f121e2c3be877926e62794175800913a9001e0198007000628344e289bb02da0634336800d1066018a006cfd129aa05cc0024007806600c4001c003027e002c09f83450152001c0b6815f001e007401980010cb6027400683d505f20e4420e812b0269003601980010bf20032007c15f0cb6003a006c03300024264368809f1ce1001e019800104e600140d081a90306027c2fc865b1ce5000e00d80130002005c00381ab034a01dc00680030029001e00980010cb60d140548011000e33fc016400781521444003802302063ea200bd0dd004a10f42908345002d009601990dd034a392c1a2802e804700cc4da401b806607d46238027068a054423a8513027d0056019817508ea05ac09f8015247651e40d99345099a006a00ac175006605ac23a815109a2021c96c851101c2008c98f80e3002d000e0ba8033006a11d40a8860100020b7400181150a2a13e40d5832d004a10ac071949f002900d60ba847502a218040b581f30306045c96c401782a2005a017c151091100b60a8804c805300040cf40078a3e001a012c16b228d008e0b5913c803b0004021401b82d602e200ac16b011d004e0198026802300cc03c400d82fa15d4386885b0a6100160198001013a0014000800d00220904002800d02b2000429983450c8e004c03d8ca902a9004e08381ba8023013c00880ff003100460608e82801b00140068647019a374c0008647068a041c05d8f631b16004c0008010802705bc2a7400d801a196c70d400d9dc2196c07d800100e60034008c0190e8200fa006c0050002153c6ce80cd068a05ba002c005018e0474006801100263e8c07a8e1a802703140568e0c8023031c08e800d025a384a006c00d02fa05840a89062801b064400640058cb600140098fab0022384c07580511f09004e32d8013002a02bc06280e71f19005602880048027196c0028011828a0572005c0010a9d0026081813c800f4da400986b88003004401480010066002c0048007003a0764623801d0cb6511c07980b10c7a0052003c0090016196c02e8007001600a400d81d90002004442484bf098200dc09184968037196c0038029002200240368849267e002c019800105e6028c9a080928013196c014801b001207d4623916702d6011a004c02900364c540c68007001600ec01786d1006600b48bc91bb001200d41d783d7004a079406c8023021e011a01ac02900364c540c68007001600ec01786d1006600b48bc91bb0002004420691e3076e00940f28d1b01b2008a017c3d50255008e6e9802328a20154050811f213100b600d816b231d006e014800b036e068c00d400b800e00a4008815f02f60d14016802f001600d40ec80b8806b0044014800702f60d14016802f0016000401a8045212500d60088029000e057c0bd8345005a00bc00580bf00b5002e8dd806522162124858800b284604ca017c02d005205ec0af80330002004400e81d9188e00bc058847502fe18f49a2402f8052057c042402d802200cc014815f000e06dc030801b003a02140af8ea9227e0dd42fe8ed6803b196c045401ba0c6463c082805a800f00cc0008011072a006c32d800705e600740c682bd026500761cb86d10066102c00d801d01563c1a00ec6d10cb6007402f80f72131007632d8fbc800f196c6ad826d04d61774003905700d90026008803300110006008800105de0022000c3f9000205b417592af03460622000c00102d60072011cef31d9e03ac6e9401d8002068c01981510cb600a400882eb081601a401a80e901be43a400e80b102c6110200ec15107f200a400883d5072e4abc17593b902f611d448e400185de0bac030868f01da000476c8e2902822522000c0ed0d1e00440118029036e057c112807d005a00040388059003a38da016c02907f2057c95781e30cb646241fc92af0d1e3bfc2ed810d18f600ba014c033027e018401c813f02d2102404880110052006c01e8187030a44fc0168f3a807b00e40088029003600f417181c1216244fc041403d807a00a40199446807b04fc01c8169080a0044014803300360ca4020865b00c2020c0464039838a00e201dc3ab28e900e632d813f007200cc00880230076046c01e868f01e250b201ec02900660baca2383fb033900ee01c80290066004400480bd0076042c1ba806b2a6a212405887f122ce00a400d80330022026495e81e904f20fdc8a9836f05d20eac16282f28077463c0144039805212fc32d8038805b00ec347863b0052426c008801b007a0fe416d86e7024a1b8c8ee8129005a340a01ec011105100ee00882eb105100e68c7810a805b0874086402982ea06b4008865b00522124016816502ce1304205916703da07ac0a1883100ea520c0da85e90bba23343678088805b00440ba81ad027e196c344803902b600b40f580a7290500b632d8175035a00441cb899f0da20572014c011027e196c024802d0052056c2548245085a02cc0f68395273a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30073 : (runProg 6 (evenMask 217) (s30073,get4 s30073 0) p30073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h56 h60 h63 h64 h80 h84 h88 h96 h100 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z694 u16 16),(R (R Z4842 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z5515,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6854,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,(R (R Z4021 u42 42) u106 106),Z159,Z159⟩,⟨Z1003,Z4986,Z1003,Z1003⟩,⟨Z1936,(R (R Z5845 u42 42) u106 106),Z1936,Z1936⟩,⟨Z2770,(R (R Z7305 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4227 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z5160,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2193,(R (R Z6328 u16 16) u80 80),Z2193,Z2193⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7484 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z525,(R Z4568 u100 100),Z525,Z525⟩,⟨Z1421,(R (R Z5330 u84 84) u100 100),Z1421,Z1421⟩,⟨(R u45 Z2331 45),Z6606,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7777,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u80 80),Z4906,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1725,(R (R Z5566 u42 42) u106 106),Z1725,Z1725⟩,⟨(R u113 Z2558 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4064,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,(R (R Z5037 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1962,Z6012,Z1962,Z1962⟩,⟨(R u56 Z2841 56),(R (R Z7421 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z357,(R Z4278 u84 84),Z357,Z357⟩,⟨Z1336,Z5208,Z1336,Z1336⟩,⟨Z2230,Z6386,Z2230,Z2230⟩,⟨Z3202,Z7555,Z3202,Z3202⟩⟩,⟨⟨Z554,Z4676,Z554,Z554⟩,⟨(R u29 Z1474 29),(R Z5361 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6676,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3503,Z7806,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z904,Z4931,Z904,Z904⟩,⟨(R Z1815 u100 100),(R (R Z5633 u42 42) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2615 113),(R Z7030 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z4123,Z270,Z270⟩,⟨(R u88 Z1137 88),(R Z5076 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2010 103),(R (R Z6173 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2950 60),(R (R Z7448 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4343 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨Z2260,Z6504,Z2260,Z2260⟩,⟨Z3320,Z7712,Z3320,Z3320⟩⟩,⟨⟨Z574,(R Z4758 u100 100),Z574,Z574⟩,⟨(R u93 Z1496 93),Z5422,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2466,(R (R Z6782 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3563,(R Z7847 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z960,Z4957,Z960,Z960⟩,⟨Z1834,(R Z5756 u100 100),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z4182,Z291,Z291⟩,⟨(R u88 Z1181 88),Z5110,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u56 Z2044 56),(R (R Z6294 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3045,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z497,(R Z4432 u100 100),Z497,Z497⟩,⟨Z1400,Z5280,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,Z7743,Z3372,Z3372⟩⟩,⟨⟨Z607,(R Z4803 u100 100),Z607,Z607⟩,⟨(R u93 Z1533 93),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z4863 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5526,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2530 49),Z6858,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z4030,Z164,Z164⟩,⟨(R Z1011 u24 24),Z4996,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1945,(R (R Z5970 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2781 u120 120),(R Z7387 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u103 Z335 103),Z4236,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,(R (R Z5176 u42 42) u106 106),Z1316,Z1316⟩,⟨Z2210,(R (R Z6336 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z536,Z4600,Z536,Z536⟩,⟨(R u60 Z1428 60),(R Z5335 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2338 45),Z6624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z7784,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u42 42),Z5575,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2579 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4083 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1117 u24 24),Z5049,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1968,(R Z6026 u64 64),Z1968,Z1968⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7436 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4296 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1344,Z5213,Z1344,Z1344⟩,⟨Z2237,Z6412,Z2237,Z2237⟩,⟨Z3208,(R Z7565 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z558,Z4736,Z558,Z558⟩,⟨(R u93 Z1484 93),(R (R Z5377 u84 84) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6708 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3510,Z7821,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z4939 u84 84),Z926,Z926⟩,⟨Z1822,(R Z5663 u100 100),Z1822,Z1822⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7062,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z276,Z4130,Z276,Z276⟩,⟨Z1160,(R Z5083 u84 84),Z1160,Z1160⟩,⟨(R u103 Z2019 103),Z6208,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2979,(R (R Z7453 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4372,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5245,Z1370,Z1370⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6516,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3327,Z7720,Z3327,Z3327⟩⟩,⟨⟨Z585,Z4769,Z585,Z585⟩,⟨(R u29 Z1505 29),Z5429,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R (R Z6786 u16 16) u80 80),Z2473,Z2473⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,Z4964,Z982,Z982⟩,⟨Z1838,(R (R (R Z5772 u42 42) u100 100) u106 106),Z1838,Z1838⟩,⟨(R u113 Z2720 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,(R Z4192 u84 84),Z295,Z295⟩,⟨Z1200,Z5122,Z1200,Z1200⟩,⟨Z2048,(R (R Z6306 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z3049 u124 124),(R (R Z7471 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4478,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,(R (R Z5296 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,(R Z7753 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z614 u80 80),Z4811,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,(R (R Z5474 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6834,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,Z4874,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5544 u42 42) u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6864,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z172,Z4050,Z172,Z172⟩,⟨(R u29 Z1044 29),(R Z5015 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,Z5980,Z1949,Z1949⟩,⟨(R Z2786 u120 120),(R (R Z7404 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4256 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,(R Z5194 u84 84),Z1323,Z1323⟩,⟨Z2217,(R (R Z6342 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3158,(R Z7500 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z543,Z4616,Z543,Z543⟩,⟨(R u96 Z1440 96),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2359 109),Z6636,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,Z7794,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5608 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2600,(R (R Z6942 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z249,(R (R Z4093 u42 42) u106 106),Z249,Z249⟩,⟨(R u88 Z1122 88),Z5061,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1973,Z6062,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4316,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1349,Z5220,Z1349,Z1349⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7587 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z562,(R Z4741 u100 100),Z562,Z562⟩,⟨(R u93 Z1488 93),(R Z5385 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3528,(R Z7831 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z932 u84 84),(R (R (R Z4945 u42 42) u84 84) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1826,Z5675,Z1826,Z1826⟩,⟨(R u60 Z2648 60),(R (R Z7075 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z283,Z4144,Z283,Z283⟩,⟨(R Z1171 u24 24),Z5093,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2025 103),(R Z6232 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z465,(R (R Z4395 u42 42) u106 106),Z465,Z465⟩,⟨Z1382,Z5253,Z1382,Z1382⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6532 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3335,Z7727,Z3335,Z3335⟩⟩,⟨⟨Z593,(R (R Z4777 u42 42) u106 106),Z593,Z593⟩,⟨(R u29 Z1509 29),Z5437,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2483 u80 80),(R (R Z6791 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z4970,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1880 45),(R (R Z5796 u42 42) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2745 56),Z7280,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z299,Z4198,Z299,Z299⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5132,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u103 Z2060 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u60 Z3056 60),(R (R Z7475 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4506,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1409,(R Z5314 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z7762 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4817,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6841,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4889,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5552 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4056,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1077 93),Z5023,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1954,Z6000,Z1954,Z1954⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4266 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1330,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1330,Z1330⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R (R Z3181 u61 61) u64 64),Z7519,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4656 u42 42) u106 106),Z547,Z547⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5353 u84 84) u100 100),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,⟨Z3495,Z7801,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z61,Z3830,Z61,Z61⟩,⟨Z883,Z4925,Z883,Z883⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6968,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4104,Z263,Z263⟩,⟨(R u88 Z1132 88),Z5068,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u103 Z2004 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z392,(R Z4332 u100 100),Z392,Z392⟩,⟨Z1355,Z5229,Z1355,Z1355⟩,⟨Z2249,Z6440,Z2249,Z2249⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7632 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4749,Z567,Z567⟩,⟨(R u93 Z1492 93),(R (R (R Z5401 u42 42) u84 84) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6758,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3534,(R Z7839 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z941,Z4952,Z941,Z941⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7153,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z287,Z4156,Z287,Z287⟩,⟨(R u88 Z1177 88),Z5103,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2029 103),Z6256,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7463 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z486,Z4402,Z486,Z486⟩,⟨Z1391,(R Z5272 u100 100),Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6540,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7735,Z3351,Z3351⟩⟩,⟨⟨Z600,(R Z4790 u84 84),Z600,Z600⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z5447 u42 42) u106 106),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R Z2487 u80 80),Z6800,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,⟨Z993,Z4977,Z993,Z993⟩,⟨(R u109 Z1906 109),Z5805,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z7299 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z308,(R Z4215 u100 100),Z308,Z308⟩,⟨(R u93 Z1281 93),(R Z5151 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3066 60),(R (R Z7479 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z518,(R Z4556 u100 100),Z518,Z518⟩,⟨Z1413,(R Z5321 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6592,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z7771,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4828 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5501,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2521 113),Z6848,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z695 u16 16),Z4844,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5516,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2526 49),(R Z6855 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,(R (R Z4022 u42 42) u106 106),Z160,Z160⟩,⟨Z1004,Z4989,Z1004,Z1004⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨Z2777,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z331,(R (R Z4228 u42 42) u106 106),Z331,Z331⟩,⟨Z1304,Z5163,Z1304,Z1304⟩,⟨Z2198,(R (R Z6330 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z529,(R Z4583 u100 100),Z529,Z529⟩,⟨(R u60 Z1422 60),(R Z5331 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2332 45),Z6608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3456,Z7779,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨(R Z773 u80 80),Z4907,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1733 u42 42),(R (R Z5567 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2575,(R (R Z6933 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4065,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5040 u42 42) u106 106),Z1102,Z1102⟩,⟨Z1963,Z6016,Z1963,Z1963⟩,⟨(R u56 Z2843 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,(R Z4280 u84 84),Z360,Z360⟩,⟨Z1337,Z5209,Z1337,Z1337⟩,⟨Z2232,Z6388,Z2232,Z2232⟩,⟨Z3205,(R Z7556 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z555,Z4733,Z555,Z555⟩,⟨(R u29 Z1475 29),(R (R Z5373 u84 84) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),Z6680,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R Z7807 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z906,Z4932,Z906,Z906⟩,⟨Z1819,(R (R Z5636 u42 42) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z7033 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z271,Z4124,Z271,Z271⟩,⟨Z1140,(R Z5079 u84 84),Z1140,Z1140⟩,⟨(R u103 Z2011 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2953,(R (R Z7450 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5240 u42 42) u106 106),Z1360,Z1360⟩,⟨(R u60 Z2261 60),Z6508,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3321,Z7715,Z3321,Z3321⟩⟩,⟨⟨Z579,(R (R Z4761 u42 42) u106 106),Z579,Z579⟩,⟨(R u93 Z1497 93),(R (R Z5424 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2467,(R (R Z6783 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3564,(R Z7851 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,(R (R Z4959 u42 42) u106 106),Z962,Z962⟩,⟨Z1835,(R Z5759 u100 100),Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z4183,Z292,Z292⟩,⟨(R u88 Z1184 88),Z5113,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2045,(R (R Z6296 u16 16) u80 80),Z2045,Z2045⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7468 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z499,(R (R Z4443 u42 42) u106 106),Z499,Z499⟩,⟨Z1401,Z5283,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z6552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3380,(R Z7747 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z611,Z4804,Z611,Z611⟩,⟨(R u93 Z1534 93),(R Z5467 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6813,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R Z4866 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5527,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2531 49),Z6861,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z165,Z4032,Z165,Z165⟩,⟨(R Z1014 u24 24),Z4997,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1946,(R (R Z5972 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2782 u120 120),(R (R Z7398 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4247,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1317,Z5178,Z1317,Z1317⟩,⟨Z2211,(R (R Z6338 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7490,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z539,Z4603,Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5338 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2339 45),(R Z6626 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3463,Z7785,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4915,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1757,Z5579,Z1757,Z1757⟩,⟨(R u49 Z2587 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1118 u24 24),(R Z5057 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1969,(R Z6028 u64 64),Z1969,Z1969⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4306 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1345,(R (R Z5215 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2238,Z6416,Z2238,Z2238⟩,⟨Z3209,(R Z7566 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z559,Z4737,Z559,Z559⟩,⟨(R u93 Z1485 93),(R (R Z5380 u84 84) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z6712 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3512,(R Z7822 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R Z4940 u84 84),Z927,Z927⟩,⟨Z1823,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1823,Z1823⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7071 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z277,Z4134,Z277,Z277⟩,⟨Z1161,(R Z5086 u84 84),Z1161,Z1161⟩,⟨(R u103 Z2021 103),Z6212,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2990,(R (R Z7454 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨(R (R Z2290 u100 100) u106 106),Z6518,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3328,Z7721,Z3328,Z3328⟩⟩,⟨⟨(R Z588 u16 16),Z4770,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5433 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R (R Z6787 u16 16) u80 80),Z2475,Z2475⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3976,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4966,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1840,(R Z5774 u100 100),Z1840,Z1840⟩,⟨Z2731,(R Z7271 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z296,Z4194,Z296,Z296⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5125,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨(R u56 Z2049 56),(R (R Z6308 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4487 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1406,Z5298,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6572,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3393,Z7754,Z3393,Z3393⟩⟩,⟨⟨(R Z616 u80 80),Z4813,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6838 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z742,(R (R Z4883 u42 42) u106 106),Z742,Z742⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6868 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,Z4051,Z178,Z178⟩,⟨Z1065,(R Z5016 u100 100),Z1065,Z1065⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨Z2787,(R (R Z7405 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z343,(R Z4258 u84 84),Z343,Z343⟩,⟨Z1327,(R Z5195 u84 84),Z1327,Z1327⟩,⟨Z2219,(R (R Z6344 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3176,Z7516,Z3176,Z3176⟩⟩,⟨⟨Z544,(R (R Z4651 u42 42) u106 106),Z544,Z544⟩,⟨Z1442,(R Z5346 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2363 109),Z6644,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7795 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5610 u42 42) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2602 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z258,(R (R Z4095 u42 42) u106 106),Z258,Z258⟩,⟨(R u88 Z1124 88),Z5064,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨Z1350,(R Z5225 u100 100),Z1350,Z1350⟩,⟨Z2242,Z6432,Z2242,Z2242⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7618,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z563,Z4742,Z563,Z563⟩,⟨(R u93 Z1489 93),(R Z5388 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6749 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3530,(R Z7832 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z933 u84 84),(R Z4946 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1827,Z5678,Z1827,Z1827⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7076 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z284,(R Z4151 u100 100),Z284,Z284⟩,⟨(R Z1172 u24 24),(R (R Z5095 u42 42) u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2026 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R (R Z4396 u42 42) u106 106),Z471,Z471⟩,⟨Z1383,(R Z5268 u100 100),Z1383,Z1383⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z6534,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3337,Z7730,Z3337,Z3337⟩⟩,⟨⟨Z594,Z4779,Z594,Z594⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z988,(R (R Z4972 u42 42) u106 106),Z988,Z988⟩,⟨(R Z1894 u39 39),(R (R Z5797 u42 42) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2748 56),(R Z7282 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z300,Z4200,Z300,Z300⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),Z5133,(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨(R u103 Z2065 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u60 Z3060 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨Z1410,(R Z5315 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R Z7767 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4819 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5489 u42 42) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4896,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4058 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1082 93),Z5024,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,Z6004,Z1956,Z1956⟩,⟨(R u103 Z2829 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z347,(R Z4268 u84 84),Z347,Z347⟩,⟨Z1332,(R Z5202 u84 84),Z1332,Z1332⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7521 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4666 u42 42) u106 106),Z548,Z548⟩,⟨(R u29 Z1468 29),(R (R (R Z5356 u42 42) u84 84) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6668,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,(R Z7802 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R Z4927 u100 100),Z894,Z894⟩,⟨(R u103 Z1808 103),Z5620,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z6989,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z4115,Z264,Z264⟩,⟨(R u88 Z1133 88),Z5071,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2007 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4334,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨(R u60 Z2250 60),(R Z6448 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨Z568,Z4751,Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z5403 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6764 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3536,Z7840,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z943,Z4953,Z943,Z943⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R Z7173 u16 16) u80 80),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z288,(R (R Z4161 u42 42) u106 106),Z288,Z288⟩,⟨(R u88 Z1178 88),Z5106,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2030,Z6268,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7464 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z488,Z4415,Z488,Z488⟩,⟨Z1394,(R Z5275 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z6542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,Z7736,Z3352,Z3352⟩⟩,⟨⟨Z601,(R (R (R Z4792 u42 42) u84 84) u106 106),Z601,Z601⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5448,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2505 49),Z6801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩⟩,⟨⟨⟨Z141,(R Z4011 u100 100),Z141,Z141⟩,⟨Z997,Z4982,Z997,Z997⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5809,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2759,(R (R Z7300 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨Z314,(R Z4216 u100 100),Z314,Z314⟩,⟨(R u93 Z1286 93),(R Z5152 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3067 60),(R (R Z7480 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z519,(R (R (R Z4563 u42 42) u100 100) u106 106),Z519,Z519⟩,⟨Z1415,(R Z5322 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z6596,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z7774,Z3451,Z3451⟩⟩,⟨⟨Z671,(R (R Z4831 u42 42) u106 106),Z671,Z671⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5511 u100 100),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨Z2522,Z6849,Z2522,Z2522⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,(R Z4859 u100 100),Z715,Z715⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5523,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u49 Z2528 49),Z6856,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z161,(R (R Z4023 u42 42) u106 106),Z161,Z161⟩,⟨Z1005,Z4993,Z1005,Z1005⟩,⟨Z1940,Z5960,Z1940,Z1940⟩,⟨Z2778,(R Z7376 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z333 103),Z4232,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1307,(R (R Z5172 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2199,(R (R Z6332 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z530,(R Z4584 u100 100),Z530,Z530⟩,⟨(R u60 Z1423 60),(R (R (R Z5333 u42 42) u84 84) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2333 45),Z6612,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R Z7781 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4908,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1735,(R (R Z5570 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2576 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4068,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨Z1966,Z6020,Z1966,Z1966⟩,⟨(R u56 Z2846 56),(R (R Z7434 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z366,(R Z4290 u84 84),Z366,Z366⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨Z2235,(R Z6400 u64 64),Z2235,Z2235⟩,⟨Z3206,(R Z7560 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z556,Z4734,Z556,Z556⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5375 u42 42) u84 84) u100 100) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6688 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,Z7818,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z4935,Z907,Z907⟩,⟨Z1820,Z5638,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7034,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z273,(R Z4126 u84 84),Z273,Z273⟩,⟨Z1146,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6184,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u60 Z2959 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨(R u60 Z2262 60),Z6510,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,Z7716,Z3323,Z3323⟩⟩,⟨⟨Z580,Z4766,Z580,Z580⟩,⟨(R u93 Z1498 93),Z5425,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2469,(R (R Z6784 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3566,(R Z7852 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,Z4960,Z979,Z979⟩,⟨Z1836,(R (R (R Z5768 u42 42) u100 100) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z4184,Z293,Z293⟩,⟨Z1186,Z5118,Z1186,Z1186⟩,⟨(R u56 Z2046 56),(R (R Z6298 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7469 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z502,(R (R Z4444 u42 42) u106 106),Z502,Z502⟩,⟨Z1402,(R (R Z5292 u42 42) u106 106),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3384,Z7748,Z3384,Z3384⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4806 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5468 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R (R Z4869 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5530,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u49 Z2532 49),(R Z6862 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z166,Z4043,Z166,Z166⟩,⟨(R Z1015 u24 24),Z5000,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨(R Z2783 u120 120),(R (R Z7400 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z340,Z4248,Z340,Z340⟩,⟨Z1321,Z5185,Z1321,Z1321⟩,⟨Z2212,(R (R Z6340 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7495,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z541,Z4614,Z541,Z541⟩,⟨(R u60 Z1433 60),(R Z5340 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2357 109),Z6630,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3464,(R Z7786 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4916,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5591 u42 42) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4086,Z244,Z244⟩,⟨(R Z1119 u24 24),Z5058,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1971,(R (R Z6042 u16 16) u80 80),Z1971,Z1971⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z380,(R Z4308 u84 84),Z380,Z380⟩,⟨Z1347,Z5216,Z1347,Z1347⟩,⟨Z2239,Z6424,Z2239,Z2239⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7582,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z560,Z4738,Z560,Z560⟩,⟨(R u93 Z1486 93),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6716 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3524,Z7824,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),(R (R Z4942 u84 84) u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,(R Z5666 u100 100),Z1824,Z1824⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7073 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z281,Z4136,Z281,Z281⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6216,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z455,(R Z4384 u100 100),Z455,Z455⟩,⟨Z1380,(R (R Z5251 u42 42) u106 106),Z1380,Z1380⟩,⟨(R (R Z2291 u106 106) u124 124),Z6520,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3329,(R Z7722 u64 64),Z3329,Z3329⟩⟩,⟨⟨(R Z590 u16 16),(R Z4774 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2478,(R (R Z6788 u16 16) u80 80),Z2478,Z2478⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3979,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z4967,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1843,(R Z5777 u100 100),Z1843,Z1843⟩,⟨Z2734,Z7273,Z2734,Z2734⟩⟩,⟨⟨Z297,Z4195,Z297,Z297⟩,⟨(R u88 Z1230 88),Z5129,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u56 Z2050 56),(R (R Z6309 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3054 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4492,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1407,Z5305,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7756,Z3395,Z3395⟩⟩,⟨⟨(R Z617 u80 80),Z4814,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z5476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),(R (R Z4884 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4052,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),(R Z5019 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z5992,Z1951,Z1951⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7409 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4260 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1328,(R (R Z5198 u84 84) u100 100),Z1328,Z1328⟩,⟨Z2220,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2220,Z2220⟩,⟨(R (R Z3179 u61 61) u64 64),Z7517,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4652 u42 42) u106 106),Z545,Z545⟩,⟨(R u96 Z1445 96),(R Z5347 u84 84),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2364 109),Z6648,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,Z7797,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4923,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5615 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,(R (R Z4096 u42 42) u106 106),Z261,Z261⟩,⟨(R u88 Z1125 88),(R (R Z5066 u42 42) u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4322,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1353,Z5226,Z1353,Z1353⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7622 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z564,(R (R Z4744 u42 42) u106 106),Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),Z6755,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3531,Z7834,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R Z4947 u84 84),Z934,Z934⟩,⟨Z1828,(R (R Z5688 u42 42) u106 106),Z1828,Z1828⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7080 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z285,(R Z4152 u100 100),Z285,Z285⟩,⟨(R Z1173 u24 24),Z5096,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2027 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7461 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z476,Z4397,Z476,Z476⟩,⟨Z1388,(R (R (R Z5270 u42 42) u100 100) u106 106),Z1388,Z1388⟩,⟨(R u45 Z2297 45),Z6536,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7733,Z3339,Z3339⟩⟩,⟨⟨Z595,(R Z4785 u84 84),Z595,Z595⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5441,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R Z2485 u80 80),Z6793,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z991,Z4973,Z991,Z991⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5800 u42 42) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2749 56),(R Z7286 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z302,Z4203,Z302,Z302⟩,⟨Z1254,(R Z5148 u100 100),Z1254,Z1254⟩,⟨Z2071,(R (R Z6316 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u60 Z3061 60),(R (R Z7477 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z513,(R Z4553 u100 100),Z513,Z513⟩,⟨Z1411,(R Z5318 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,Z7769,Z3424,Z3424⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4821,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5492 u42 42) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z6843,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,Z4904,Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4061,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u93 Z1083 93),Z5027,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u103 Z2832 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,(R (R Z4274 u84 84) u100 100),Z353,Z353⟩,⟨Z1333,(R Z5203 u84 84),Z1333,Z1333⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨Z3195,Z7547,Z3195,Z3195⟩⟩,⟨⟨Z550,(R (R Z4667 u42 42) u106 106),Z550,Z550⟩,⟨(R u29 Z1470 29),(R Z5357 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6670 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z4928,Z895,Z895⟩,⟨(R u103 Z1809 103),Z5623,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z7017,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z265,Z4116,Z265,Z265⟩,⟨(R u88 Z1134 88),(R Z5073 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2008 103),Z6148,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2939 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4341 u42 42) u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1357,Z5233,Z1357,Z1357⟩,⟨(R u60 Z2252 60),Z6496,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3318,Z7706,Z3318,Z3318⟩⟩,⟨⟨Z569,(R Z4752 u84 84),Z569,Z569⟩,⟨(R u93 Z1494 93),(R Z5410 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3538,(R Z7841 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z954,Z4954,Z954,Z954⟩,⟨Z1832,(R (R (R Z5754 u42 42) u100 100) u106 106),Z1832,Z1832⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R Z7191 u16 16) u80 80),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z289,(R (R Z4163 u42 42) u106 106),Z289,Z289⟩,⟨(R u88 Z1179 88),(R (R Z5108 u42 42) u106 106),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2041,Z6284,Z2041,Z2041⟩,⟨(R u60 Z3009 60),(R (R Z7465 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z491,Z4416,Z491,Z491⟩,⟨Z1395,(R (R Z5278 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z6544,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3357,Z7741,Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z4794 u84 84),Z605,Z605⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨Z152,(R Z4012 u100 100),Z152,Z152⟩,⟨Z998,(R (R Z4984 u42 42) u106 106),Z998,Z998⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5838 u42 42) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,(R (R Z7301 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z323 u39 39),Z4219,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z5158 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),(R (R Z6324 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3068 60),(R (R Z7481 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z522,(R (R (R Z4564 u42 42) u100 100) u106 106),Z522,Z522⟩,⟨Z1416,(R Z5325 u84 84),Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R Z6600 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,(R Z7775 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z692 u16 16),Z4833,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z5512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R (R (R Z4861 u42 42) u100 100) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5525 u42 42) u106 106),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2529 49),Z6857,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z162,(R (R Z4024 u42 42) u106 106),Z162,Z162⟩,⟨Z1009,(R (R Z4995 u42 42) u106 106),Z1009,Z1009⟩,⟨Z1943,Z5968,Z1943,Z1943⟩,⟨Z2780,Z7383,Z2780,Z2780⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨Z1309,(R (R Z5173 u42 42) u106 106),Z1309,Z1309⟩,⟨Z2209,(R (R Z6334 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4595 u42 42) u106 106),Z531,Z531⟩,⟨Z1427,(R Z5334 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2337 45),Z6620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7782,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4912,Z776,Z776⟩,⟨(R Z1736 u42 42),Z5572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2578 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1116 u24 24),Z5045,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,Z6024,Z1967,Z1967⟩,⟨(R u56 Z2852 56),(R (R Z7435 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4292 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1343,(R Z5212 u100 100),Z1343,Z1343⟩,⟨Z2236,Z6406,Z2236,Z2236⟩,⟨Z3207,(R Z7563 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z557,(R Z4735 u84 84),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5376 u84 84) u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6704,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3508,Z7820,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z4937 u84 84),Z908,Z908⟩,⟨Z1821,Z5645,Z1821,Z1821⟩,⟨Z2628,Z7057,Z2628,Z2628⟩⟩,⟨⟨Z275,(R Z4128 u84 84),Z275,Z275⟩,⟨Z1148,(R Z5082 u84 84),Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z6200,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2961 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2275,Z6512,Z2275,Z2275⟩,⟨Z3325,Z7718,Z3325,Z3325⟩⟩,⟨⟨Z581,(R Z4768 u84 84),Z581,Z581⟩,⟨(R u93 Z1499 93),Z5426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2472,(R (R Z6785 u16 16) u80 80),Z2472,Z2472⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,Z4961,Z980,Z980⟩,⟨Z1837,(R (R (R Z5769 u42 42) u100 100) u106 106),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,(R Z4190 u84 84),Z294,Z294⟩,⟨Z1193,(R (R Z5120 u42 42) u106 106),Z1193,Z1193⟩,⟨(R u56 Z2047 56),(R (R Z6300 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7470 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z506,Z4452,Z506,Z506⟩,⟨Z1403,(R (R Z5293 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,Z7749,Z3385,Z3385⟩⟩,⟨⟨(R Z613 u80 80),Z4808,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5471 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,Z4871,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5542 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6863,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z167,Z4044,Z167,Z167⟩,⟨Z1042,(R (R (R Z5014 u42 42) u100 100) u106 106),Z1042,Z1042⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R (R Z7403 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4254 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,(R Z5193 u84 84),Z1322,Z1322⟩,⟨Z2215,(R (R Z6341 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z542,Z4615,Z542,Z542⟩,⟨(R Z1434 u32 32),(R Z5343 u84 84),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2358 109),Z6632,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,(R Z7790 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4919,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5593,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R Z1121 u24 24),Z5059,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1972,(R (R Z6044 u16 16) u80 80),Z1972,Z1972⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u88 Z382 88),Z4314,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1348,Z5217,Z1348,Z1348⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7583,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,Z4739,Z561,Z561⟩,⟨(R u93 Z1487 93),(R Z5384 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6732,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3527,Z7830,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R Z931 u84 84),(R Z4943 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R u56 Z2647 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z282,Z4142,Z282,Z282⟩,⟨(R Z1170 u24 24),(R Z5092 u100 100),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2024 103),Z6224,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2994 u124 124),(R (R Z7458 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,Z4386,Z459,Z459⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z6524,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨Z3333,(R Z7726 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z591 u16 16),Z4775,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2482,(R (R Z6790 u16 16) u80 80),Z2482,Z2482⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3980,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u84 84),(R Z4969 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1871,(R Z5781 u100 100),Z1871,Z1871⟩,⟨(R u56 Z2736 56),Z7278,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z298,Z4196,Z298,Z298⟩,⟨(R u96 (R u88 Z1235 88) 96),(R (R Z5131 u42 42) u106 106),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R u103 Z2058 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3055 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4496,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1408,(R Z5313 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6576,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R Z7758 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4816 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5479,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R (R Z4887 u42 42) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5549 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4055,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1076 93),(R (R Z5022 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1953,Z5996,Z1953,Z1953⟩,⟨(R u63 (R u56 Z2792 56) 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4262 u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,(R Z5199 u84 84),Z1329,Z1329⟩,⟨Z2222,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2222,Z2222⟩,⟨(R (R Z3180 u61 61) u64 64),Z7518,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4655 u42 42) u106 106),Z546,Z546⟩,⟨(R u96 Z1451 96),(R Z5350 u84 84),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2365 109),Z6656,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5618 u42 42) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z4100,Z262,Z262⟩,⟨Z1131,Z5067,Z1131,Z1131⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4324,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1354,(R (R Z5228 u42 42) u106 106),Z1354,Z1354⟩,⟨(R u60 Z2248 60),Z6436,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u96 Z3306 96),(R Z7631 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨(R u93 Z1491 93),(R (R (R Z5398 u42 42) u84 84) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2457 u16 16),Z6756,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3533,(R Z7836 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R Z4950 u84 84),Z936,Z936⟩,⟨Z1829,(R (R Z5691 u42 42) u106 106),Z1829,Z1829⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z286,Z4155,Z286,Z286⟩,⟨(R u88 Z1175 88),Z5097,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2028 103),Z6244,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2999,(R (R Z7462 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u42 42),Z4400,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1389,(R Z5271 u100 100),Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z6538,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,Z7734,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4789 u84 84) u100 100),Z599,Z599⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5445,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R Z2486 u80 80),Z6795,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,Z4974,Z992,Z992⟩,⟨(R u109 Z1905 109),Z5802,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z305,Z4208,Z305,Z305⟩,⟨(R u29 Z1255 29),(R (R (R Z5150 u42 42) u100 100) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u60 Z3062 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z515,(R Z4555 u100 100),Z515,Z515⟩,⟨Z1412,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6588,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4824,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5494,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2519 113),(R Z6847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z771 u80 80),(R Z4905 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4062,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1091,(R (R Z5036 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1961,Z6008,Z1961,Z1961⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z354,(R (R Z4276 u84 84) u100 100),Z354,Z354⟩,⟨Z1335,(R Z5206 u84 84),Z1335,Z1335⟩,⟨Z2229,Z6384,Z2229,Z2229⟩,⟨Z3196,Z7552,Z3196,Z3196⟩⟩,⟨⟨Z551,(R (R Z4668 u42 42) u106 106),Z551,Z551⟩,⟨(R u29 Z1471 29),(R Z5358 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),(R Z6672 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3500,Z7805,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,(R (R Z4930 u42 42) u106 106),Z896,Z896⟩,⟨(R u103 Z1810 103),(R (R Z5632 u42 42) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),(R Z7026 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z4122,Z267,Z267⟩,⟨(R u88 Z1135 88),(R Z5074 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2009 103),Z6152,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R (R Z7447 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4342 u42 42) u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,(R Z5237 u100 100),Z1358,Z1358⟩,⟨(R u60 Z2259 60),Z6500,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,Z7710,Z3319,Z3319⟩⟩,⟨⟨Z573,Z4753,Z573,Z573⟩,⟨(R u93 Z1495 93),Z5419,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3540,(R Z7842 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z959,(R Z4956 u100 100),Z959,Z959⟩,⟨Z1833,(R Z5755 u100 100),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,(R (R Z4164 u42 42) u106 106),Z290,Z290⟩,⟨(R u88 Z1180 88),Z5109,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u56 Z2042 56),(R (R Z6293 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 Z3018 63),(R (R Z7466 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z496,Z4424,Z496,Z496⟩,⟨Z1396,Z5279,Z1396,Z1396⟩,⟨(R (R u45 Z2312 45) u61 61),Z6546,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,Z7742,Z3359,Z3359⟩⟩,⟨⟨Z606,Z4800,Z606,Z606⟩,⟨(R u93 Z1532 93),(R Z5464 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,⟨Z999,Z4985,Z999,Z999⟩,⟨Z1924,(R (R Z5841 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2769,(R (R Z7302 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z328,Z4220,Z328,Z328⟩,⟨(R u93 Z1292 93),Z5159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z6326 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z524,(R Z4565 u100 100),Z524,Z524⟩,⟨(R u60 Z1417 60),(R Z5327 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,Z6604,Z2329,Z2329⟩,⟨Z3454,Z7776,Z3454,Z3454⟩⟩,⟨⟨(R Z693 u16 16),Z4840,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30073 ok30073)
