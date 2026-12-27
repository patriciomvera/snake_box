import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 15570763940) (lf 9371765728147973521432) (lf 15570763940) (lf 15570763940)) (node (lf 127557845983430) (lf 972862741059141644) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104127639725) (lf 1153003977911222292) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270329483268) (lf 11678277678) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446929) (lf 123157516910646) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 1130531060825522212) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 828753594659766310) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 963875884313002048) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 918839882200645662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 140750777180230) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 1153055659521900632) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221203) (lf 7084333429808762830864) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 9371954895824997842998) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 1098960780235292680) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 12214255646) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 891797947900542990) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 9002902902068126203924) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750407) (lf 14362001475) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130522264866586662) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908754148) (lf 1107994367903711280) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 47832447049751) (lf 139646433132611) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1080987063388209182) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1099005862830047336) (lf 16980353229) (lf 16980353229)) (lf 141304358953199)) (node (node (lf 1297089473536000016) (lf 8855355968876922372112) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 4362575929) (lf 1080981565829988436) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 1098979471933243400) (lf 7047274535) (lf 7047274535)) (lf 3391789))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 11543412780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783495310) (lf 1044920335634071572) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114734831) (lf 1098960780235505686) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973577) (lf 131948912074782) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 138003205521456) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323383) (lf 140753998102576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1253401) (lf 9297843639466133225488) (lf 1253401) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 8855355984270085161004) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 1130537662861443182) (lf 794719) (lf 794719)) (lf 141304224555201)) (node (node (lf 11611185285) (lf 112160387203096) (lf 11611185285) (lf 11611185285)) (node (lf 13758963845) (lf 91269867290632) (lf 13758963845) (lf 13758963845)) (node (lf 15503777959) (lf 140753326931976) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 139649654702126) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1071941933532561430) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 828752495148138532) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731948684) (lf 819750794189783086) (lf 9731948684) (lf 9731948684)) (node (lf 65424633159703) (lf 95663149137950) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1044936279022436408) (lf 761883) (lf 761883)) (node (lf 7047159865) (lf 1153056756886061112) (lf 7047159865) (lf 7047159865))) (node (node (lf 3825410057) (lf 810727101253795856) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 8265006135112823734324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1044913185854963720) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 11745419399) (lf 1134990677302820888) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 134150821412872) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 1153040261258608652) (lf 15906726059) (lf 15906726059)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8265042148516679974936) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 1130533258238197772) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 828743699055116308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 12215148598) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333661712) (lf 109964048269376) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215052822) (lf 1130534359360454692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 9003074048749571244070) (lf 16577880243) (lf 16577880243))) (node (node (lf 83572884127876) (lf 1080973869248479299) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 112155823800350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1130531064315183192) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 9076897090125446414440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2080563215) (lf 9297969740255699828752) (lf 2080563215) (lf 2080563215)) (node (lf 4228309023) (lf 1135012667535818816) (lf 4228309023) (lf 4228309023)) (node (lf 1908965) (lf 140748494503944) (lf 1908965) (lf 1908965)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 688158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 1071941932995690510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929839) (lf 9076843000750429503508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96216999387275) (lf 16107462768) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412517) (lf 117661435084876) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1108004263508508720) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100615582834835) (lf 1135039055815114819) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 6641611587432091074604) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523620447) (lf 140754334580840) (lf 8523620447) (lf 8523620447)) (lf 9445881521099734106302)) (node (node (lf 1351843) (lf 8855401004873196158992) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 9372026971011221946454) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 1062958370958917640) (lf 7986798663) (lf 7986798663)) (lf 3457327))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 7584096333) (lf 1130534358286712852) (lf 7584096333) (lf 7584096333)) (node (lf 140203773485231) (lf 9076689879462610255894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 139279) (lf 810742501865848876) (lf 139279) (lf 139279)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 138004547862576) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280234678) (lf 9076770962947600744504) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 48929945346069) (lf 98965710602256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 141302345474265) (lf 140754334629998) (lf 141302345474265) (lf 141302345474265)) (lf 1157564759124213952)) (node (node (lf 15369281669) (lf 131951596797976) (lf 15369281669) (lf 15369281669)) (node (lf 13691846788) (lf 101165472088072) (lf 13691846788) (lf 13691846788)) (node (lf 132506789404873) (lf 9076473701182937939980) (lf 132506789404873) (lf 132506789404873)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 900799095143686160) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 112162266251316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133055269986450) (lf 140747555692566) (lf 133055269986450) (lf 133055269986450)) (node (lf 7584161841) (lf 1062939679261065252) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187982) (lf 819754099167117364) (lf 1187982) (lf 1187982)) (node (lf 93696104703966975552176150) (lf 900818886352863262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 1130538758749208632) (lf 680011) (lf 680011)) (node (lf 1693418338057388088) (lf 9003056051943247773766) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715094462613) (lf 918813493921300496) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 1008905279020630068) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 738671705165299720) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 100617059360903) (lf 7084324427007554584600) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 17181138952) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 738668407435853838) (lf 1941613) (lf 1941613)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 9298077831044803428376) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 1130537656284774412) (lf 1663115) (lf 1663115)) (node (lf 139104127590605) (lf 1062930883168043028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 12885450816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 123158187999296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881991) (lf 1130538757407031332) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852679221) (lf 972878680487821360) (lf 7852679221) (lf 7852679221))) (node (node (lf 98966248267908) (lf 112155823800387) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339772813337) (lf 117653516222494) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 1130534362850115672) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 9076897092324469669996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509813785) (lf 9371765723749927010320) (lf 6509813785) (lf 6509813785)) (node (lf 8523341855) (lf 1008916274136907848) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 127550328537096) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 130304812884133) (lf 16912449566) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845511) (lf 1130538755930636302) (lf 16040845511) (lf 16040845511)) (node (lf 69826438291503) (lf 1153055654958497812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745239183) (lf 17046986878) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603545) (lf 1130537658029604902) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523800679) (lf 1071986461069115440) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 83572547584016) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 1130537662727225452) (lf 8523603999) (lf 8523603999)) (lf 141304359002353)) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 85221546491912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1044953867785797640) (lf 16577798375) (lf 16577798375)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510157841) (lf 747682760361295894) (lf 6510157841) (lf 6510157841)) (node (lf 16040911023) (lf 9076843001849941131286) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 918828892922937388) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 864785690750451742) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 138005084799024) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986913369) (lf 9003056044246666379320) (lf 7986913369) (lf 7986913369))) (node (node (lf 48929945346057) (lf 112159850332176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 9371765740242601426990) (lf 1564827) (lf 1564827)) (node (lf 140752589668572) (lf 140754334695542) (lf 140752589668572) (lf 140752589668572)) (lf 3162371)) (node (node (lf 8412526040113556504708) (lf 783709901133430808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 118757658394632) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 891789696731316236) (lf 16175145189) (lf 16175145189)) (lf 3350935))) (node (node (node (lf 11476787339) (lf 810737553325326360) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 131953475846196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 90170355744804) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 140748494602276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3422740499) (lf 1080962877555081268) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1080962874132037662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1130531063107223622) (lf 1827037) (lf 1827037)) (node (lf 1007723) (lf 9076861042636729712710) (lf 1007723) (lf 1007723))) (node (node (lf 101165338640532) (lf 6641602564839673528336) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 972858889278226440) (lf 1990891) (lf 1990891)) (lf 3522827)) (node (node (lf 15637733541) (lf 9297933715856727310360) (lf 15637733541) (lf 15637733541)) (node (lf 7047159881) (lf 698140415009931276) (lf 7047159881) (lf 7047159881)) (node (lf 62129722466349) (lf 1107963581577953294) (lf 62129722466349) (lf 62129722466349)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8265105198911463276568) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315496973) (lf 698140415144149006) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368016167116) (lf 7969822183543728963604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891648401540) (lf 13690830915) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 137999849750566) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 1107986671322202160) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447000599) (lf 117653516222531) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 139646433132574) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 1062977065811017832) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 1153056760509939822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4362280977) (lf 9371810759746200797200) (lf 4362280977) (lf 4362280977)) (node (lf 12819292335) (lf 9372026963314640552008) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 135247849455624) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 100067101294636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528134) (lf 747682760227078164) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 747680004737122326) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 105564055535646) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 16912449620) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 101165472088112) (lf 5973401625) (lf 5973401625)) (node (lf 69826975031351) (lf 1099009158747635760) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386017198226) (lf 7084234350616960499728) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499763) (lf 8855301941074556616748) (lf 499763) (lf 499763)) (node (lf 1827031) (lf 1130538762238869612) (lf 1827031) (lf 1827031)) (lf 141304358904001)) (node (node (lf 10773348927599370608674) (lf 98966247473176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 85222217662472) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1099005860212703240) (lf 16040911047) (lf 16040911047)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 117659421818926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513271052548505616) (lf 891797948437413910) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 7584211053) (lf 9076870023447705403414) (lf 7584211053) (lf 7584211053))) (node (node (lf 3288473609) (lf 1135001675037114412) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 1008900880973791262) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 17180876848) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986683961) (lf 9076861034940148318264) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972893717) (lf 131951059927056) (lf 5972893717) (lf 5972893717)) (node (lf 2056371) (lf 9371846805035894243374) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 1062926485121237000) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 10846928735012479320070) (lf 83568521101336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 129752774836232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939)) (lf 3473729))) (node (node (node (lf 42334217674763) (lf 1143997876692082712) (lf 42334217674763) (lf 42334217674763)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 9076843009546522525732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 1008906383028650038) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 100061195714590) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 1130534361642156102) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1153049062452035672) (lf 2056427) (lf 2056427))) (node (node (lf 118759605084310) (lf 7527046280379342618640) (lf 118759605084310) (lf 118759605084310)) (node (lf 16980091061) (lf 1008906378532257846) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 140747420631048) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 127555698213028) (lf 9297942723055982067736) (lf 127555698213028) (lf 127555698213028)) (node (lf 14564270279) (lf 85221546786828) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091627) (lf 7969669061156398088212) (lf 139104396091627) (lf 139104396091627)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 864774696976515096) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1044920335097200652) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 738671705970737172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743115) (lf 11677491246) (lf 95117487743115) (lf 95117487743115)) (node (lf 11215908654132681342992) (lf 131953610063926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1062939682415673380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1098969576328527910) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 963875879145463872) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1080969471201902622) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 140750776918086) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1153056759033544792) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 221195) (lf 7379481334988652527632) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 9372026953419035902006) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 1107967979624251400) (lf 7852564517) (lf 7852564517)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 12885426206) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 972862741193359374) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007367613317292) (lf 9002983966861419020308) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81604190059559036492267526) (lf 15033172003) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 138551887888456) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 1044926383417786406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 140750776483888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832446984199) (lf 1080981565829988419) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416639157) (lf 1135030259721961502) (lf 12416639157) (lf 12416639157)) (node (lf 138553499295948) (lf 1108013062084804712) (lf 138553499295948) (lf 138553499295948)) (lf 141304358887615)) (node (node (lf 303139) (lf 9298077826646756917264) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 1135030259721961556) (lf 4362575921) (lf 4362575921)) (node (lf 7986864231) (lf 140749836845064) (lf 7986864231) (lf 7986864231)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 117659287601196) (lf 1433647) (lf 1433647)) (node (lf 6510190665) (lf 1130531059751780372) (lf 6510190665) (lf 6510190665)) (node (lf 140203907735727) (lf 1107967979624464406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175854089) (lf 138546787147806) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288921) (lf 127553751547952) (lf 6510288921) (lf 6510288921)) (node (lf 140204310192311) (lf 1153030368606601272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1677910037) (lf 9663922192) (lf 1677910037) (lf 1677910037)) (node (lf 1564861) (lf 8855446056262632734764) (lf 1564861) (lf 1564861)) (node (lf 6510321753) (lf 1108016360619688046) (lf 6510321753) (lf 6510321753)) (lf 141303419248833)) (node (node (lf 15369347237) (lf 10201235480) (lf 15369347237) (lf 15369347237)) (node (lf 15369576581) (lf 137999849668616) (lf 15369576581) (lf 15369576581)) (node (lf 1908841) (lf 140753998102536) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 9740205143286557491204) (lf 9664225296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 1130534358420930582) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 891802890870849572) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731948684) (lf 900815593925050414) (lf 9731948684) (lf 9731948684)) (node (lf 93694038668630720082395158) (lf 963865983540641822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 1062950677531951160) (lf 778323) (lf 778323)) (node (lf 1693418338862825560) (lf 8560262136579375169606) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5972893705) (lf 819734300642754576) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1098956382188716040) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 15503581351) (lf 1143997876691779608) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789254) (lf 138005084798984) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943819) (lf 9076861010750892507148) (lf 16040943819) (lf 16040943819)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9298059816646293913624) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1071941932861472780) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 891794094777827348) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787525) (lf 12214362166) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1098968479434702884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 9076861025044543668262) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966248267922) (lf 1135017065582231619) (lf 98966248267922) (lf 98966248267922)) (node (lf 9076653868811560468630) (lf 1008918473160097822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 1062968269717995608) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 1153055660595642472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572064459407374) (lf 7084369458605781860368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 9371954901322555981888) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 1098969576328445960) (lf 15638241445) (lf 15638241445)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 14362001438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681671) (lf 1130534357884059662) (lf 16040681671) (lf 16040681671)) (node (lf 62129856897071) (lf 1153049057888632852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9731956875) (lf 16107044931) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 123158993305676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1071947981182058534) (lf 1777753) (lf 1777753)) (node (lf 138554908639412) (lf 1062977062656868400) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118207768879251) (lf 1144046257687216240) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 8264925065921484406828) (lf 12416639129) (lf 12416639129)) (node (lf 6510338079) (lf 1071986464089030764) (lf 6510338079) (lf 6510338079)) (lf 9445881521099733975230)) (node (node (lf 1368227) (lf 8855446040869469945872) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 9298240000213807661152) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 1098987168514752520) (lf 7986798631) (lf 7986798631)) (lf 3178801))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 139649520484396) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510190609) (lf 1130538756333289492) (lf 6510190609) (lf 6510190609)) (node (lf 16040943791) (lf 1153030366324899862) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288473615) (lf 810742495423397932) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 138554572243056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 130852286480432) (lf 123709622509721) (lf 123709622509721)) (node (lf 1112522164304265398) (lf 1153040264211398712) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910025) (lf 100065222246416) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 7379517380278345973806) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 1130538762775740532) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 9482770506746634698944)) (node (node (lf 99517413499013) (lf 138548666662936) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358017413252) (lf 138001057775624) (lf 125358017413252) (lf 125358017413252)) (node (lf 16175145191) (lf 738667307924226060) (lf 16175145191) (lf 16175145191)) (lf 3440955))) (node (node (node (lf 80396297311661228071944203) (lf 10939990040) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1071961176664260774) (lf 12080283700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610133) (lf 140754333909014) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577312605488510992432) (lf 1071946878650023972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187980) (lf 864790095440904244) (lf 1187980) (lf 1187980)) (node (lf 93696104730989123407757334) (lf 918833285130780702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 140749837656120) (lf 1007699) (lf 1007699)) (node (lf 1693417238545760312) (lf 9076843028238220197958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307280507029) (lf 79170474590224) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 81367081844744) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 127005875364007) (lf 7527046284777389129752) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 17181925384) (lf 4899528713) (lf 4899528713)) (node (lf 62129722712141) (lf 828740400520232974) (lf 62129722712141) (lf 62129722712141)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 963853888913047576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 1107970729880502284) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1071938082557001748) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 13423108168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 140748495478820) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566549) (lf 1062950674377408560) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 963882476215304259) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 123151745450014) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1130537661385048152) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 1153055660864077932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362330129) (lf 7527136352371890192400) (lf 4362330129) (lf 4362330129)) (node (lf 12953575607) (lf 1135017065582329928) (lf 12953575607) (lf 12953575607)) (node (lf 2007269) (lf 129749620228104) (lf 2007269) (lf 2007269)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 17046683678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 698140415546802196) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541573222) (lf 738672805482364950) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11745222795) (lf 17046683715) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 14362001492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 1130538757541249062) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 1099008059235991600) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782145171) (lf 684626310210977808) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 9371756731943835041836) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 1108015258624950299) (lf 15101321431) (lf 15101321431)) (lf 141304359002337)) (node (node (lf 29140078338053) (lf 10200793112) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 137998104625160) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1062968266563715080) (lf 15638257863) (lf 15638257863)) (lf 3195187))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 109962840309806) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583899665) (lf 1130494776001740822) (lf 7583899665) (lf 7583899665)) (node (lf 17114718383) (lf 1153049058022850582) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 94568939421740) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 918828887084204062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687640) (lf 135250333057072) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986913337) (lf 9076843020541638803512) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092846103) (lf 9664364560) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 7896107279136445759534) (lf 2056383) (lf 2056383)) (node (lf 140752589668568) (lf 76969035268104) (lf 140752589668568) (lf 140752589668568)) (lf 3187075)) (node (node (lf 1368103) (lf 819738698689265688) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 138003205521416) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241481) (lf 972854491231944716) (lf 15638241481) (lf 15638241481)) (lf 3375425))) (node (node (node (lf 13624270987) (lf 819744752580083736) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623764) (lf 137999715532836) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419347177) (lf 8707755005684329529380) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 1135006073083625524) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1135006070465789982) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 1062958374113345606) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 8707908156658962727000) (lf 2072827) (lf 2072827))) (node (node (lf 118757524684948) (lf 6715389541134645952528) (lf 118757524684948) (lf 118757524684948)) (node (lf 12953559213) (lf 8855337975369133785142) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1044916484389896200) (lf 1925283) (lf 1925283)) (lf 3195149)) (node (node (lf 15637880999) (lf 6641611576436974796824) (lf 15637880999) (lf 15637880999)) (node (lf 5973286921) (lf 738675560435449868) (lf 5973286921) (lf 5973286921)) (node (lf 68726792233005) (lf 9076861011850404134926) (lf 68726792233005) (lf 68726792233005)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 11543085086) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601153036) (lf 747682759824424974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167084) (lf 8707691946493453205524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 1335380) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 13422461000) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 891803996086911014) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 140749836845104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327059) (lf 131948912214083) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 1008923970718318622) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 1130533264412213352) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 1153056760912593012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509764625) (lf 7896107262643771342864) (lf 6509764625) (lf 6509764625)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 17180262408) (lf 7449944167) (lf 7449944167)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 105564659515436) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122059348295822) (lf 1130494775867523092) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735783) (lf 9076545764274534137878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9346855575561) (lf 112155286855710) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 17046683732) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288981) (lf 108862053597232) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421719) (lf 140753461166128) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026202252887867526) (lf 7379382255796850196496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 8855337969871575646252) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 140753326931995) (lf 17114587351) (lf 17114587351)) (lf 141304358772929)) (node (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 137998775795720) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1108013059601661960) (lf 16040911015) (lf 16040911015)) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122169894) (lf 123156980039726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271053890715664) (lf 1044920335768289302) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 62129856946225) (lf 9076897045045469675542) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 139273) (lf 1144008874291871788) (lf 139273) (lf 139273)) (node (lf 65424767508519) (lf 1080958476085461022) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 17181925424) (lf 778333) (lf 778333)) (node (lf 7852597337) (lf 1153051259327840312) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 9298167915131978907694) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 78068546912264) (lf 827459) (lf 827459)) (lf 3326211)) (node (node (lf 10847144907794593103878) (lf 963853888912605208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 138004547862536) (lf 14430052551) (lf 14430052551)) (node (lf 109412288176133265261412394) (lf 8560181039900245147660) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506497))) (node (node (node (lf 42334217707533) (lf 1335326) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 112162400469046) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254343) (lf 972867689868099620) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541484) (lf 9076861023945032040484) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1008906378532012062) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1130537660177088582) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 9003074076237361938520) (lf 2072701) (lf 2072701))) (node (node (lf 118759605084308) (lf 8264916043329066860560) (lf 118759605084308) (lf 118759605084308)) (node (lf 16980091053) (lf 8265105215404137693238) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 82466593488904) (lf 7315726437) (lf 7315726437)) (lf 3162391)) (node (node (lf 15570616484) (lf 9297969744653746339864) (lf 15570616484) (lf 15570616484)) (node (lf 15638012103) (lf 828747552983023628) (lf 15638012103) (lf 15638012103)) (node (lf 132507057873101) (lf 8707538824106122330132) (lf 132507057873101) (lf 132507057873101)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 8855301930079440338968) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 1130531059214909452) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 9002749779680795328532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112709673787531) (lf 12080930868) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124826914795126800) (lf 138550679928886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103366625961301253300994070) (lf 1130533259848810532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 1107976775717486630) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 109956800512067) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 1135012667535654942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 140754334302278) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 8781713156148537688168) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269907) (lf 7084360451406527102992) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 900825484228100160) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 140747554865160) (lf 15906709733) (lf 15906709733)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 90671650296583557193433100) (lf 13422362654) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906480269) (lf 1044920335231418382) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 8707908119275567382548) (lf 1957999) (lf 1957999))) (node (node (lf 9961376916589078724614) (lf 15033720928) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 139651399532616) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 1130531060959739942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754100) (lf 1062968266563715120) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 84022336846697872777953286) (lf 1135024762163740739) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 1144037459110920222) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1130538761970434152) (lf 1826911) (lf 1826911)) (lf 140204310388927)) (node (node (lf 319523) (lf 1134986279256752144) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 1135039055815114836) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 972886377069330440) (lf 7449927751) (lf 7449927751)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349415) (lf 123156845821996) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583932489) (lf 1062934734143586324) (lf 7583932489) (lf 7583932489)) (node (lf 16175194287) (lf 140747555078166) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 139646432993310) (lf 1140973577) (lf 1140973577)) (node (lf 134702859460773) (lf 131956428636256) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 138004279394352) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280365782) (lf 8560262128882793775160) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 794713) (lf 1130538762373087342) (lf 794713) (lf 794713)) (lf 1157564759124345056)) (node (node (lf 12148056197) (lf 117657945423896) (lf 12148056197) (lf 12148056197)) (node (lf 15369609349) (lf 10402267144) (lf 15369609349) (lf 15369609349)) (node (lf 7584161865) (lf 639588116121894924) (lf 7584161865) (lf 7584161865)) (lf 3522871))) (node (node (node (lf 9740205143287027277830) (lf 774708755769425936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 1130537656955863062) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695729) (lf 972867685371478052) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731948684) (lf 1080959579020197934) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855654) (lf 1008901980485435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007711) (lf 1098979474550980664) (lf 1007711) (lf 1007711)) (node (lf 1693418338862825528) (lf 1153040265150922822) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5973155865) (lf 864770297587548176) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 900818887158333492) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1107963581577674760) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 12282290311) (lf 6420241640352802766872) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 135250333057032) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1153051256375050252) (lf 16040943787) (lf 16040943787)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 9371846792941266337816) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130534357749841932) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 972858889278455828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 12885426211) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 12885590080) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 1130537657895387172) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 9076897053841562697766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 1144024267454660680) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1080976068271767582) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1130533263338471512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 1153056760107286632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080579601) (lf 7379517363785671557136) (lf 2080579601) (lf 2080579601)) (node (lf 4228243487) (lf 9298239982621621616704) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 101158828245000) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 15033171998) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 1098963530759962638) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 9076861015148939018260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387271) (lf 16912769148) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864357) (lf 131955086458956) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 1130534359494672422) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1071984262045827120) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 1144046255204073539) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 8855220876281263800364) (lf 12953526453) (lf 12953526453)) (node (lf 8523604055) (lf 1130534364192292972) (lf 8523604055) (lf 8523604055)) (lf 9445881521099197104318)) (node (node (lf 1400995) (lf 9371954874934276915216) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 9372026976508780085344) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 1107994367903711240) (lf 6912794663) (lf 6912794663)) (lf 3211569))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 61027123601455) (lf 98967723868206) (lf 61027123601455) (lf 61027123601455)) (node (lf 7583932433) (lf 738675561106538518) (lf 7583932433) (lf 7583932433)) (node (lf 17114718439) (lf 9076770944255903072278) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140957193) (lf 819749701120606252) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441666201) (lf 138004682096688) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050110474928310) (lf 8707908139066776682552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5972893719) (lf 105562780467216) (lf 5972893719) (lf 5972893719)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 123709958095064) (lf 140754334679156) (lf 123709958095064) (lf 123709958095064)) (lf 1157564758318907584)) (node (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302459524) (lf 108862053597192) (lf 15302459524) (lf 15302459524)) (node (lf 15638257865) (lf 7305649320498383061004) (lf 15638257865) (lf 15638257865)) (lf 3473723))) (node (node (node (lf 9597722763) (lf 10201096216) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 117659824472116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262711230546) (lf 747687708499165220) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 132507192107241) (lf 1098968476816900132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 98966985932852) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 98961684070430) (lf 101717107957927) (lf 101717107957927)) (node (lf 614427) (lf 140754334187576) (lf 614427) (lf 614427)) (node (lf 1024123) (lf 1153049061244076102) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007063) (lf 1134986279256309776) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 828743699054886920) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 8486322024707295297670) (lf 774702704428941336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 698136016963354636) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 972855590743572494) (lf 68727060930637) (lf 68727060930637)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1008889885857841176) (lf 1417261) (lf 1417261)) (node (lf 7315497035) (lf 1130538755796418572) (lf 7315497035) (lf 7315497035)) (node (lf 130307497500845) (lf 1098959680723877908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 13422362691) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 140754334023716) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 1071957873766367280) (lf 8389566517) (lf 8389566517))) (node (node (lf 30238650343447) (lf 1135019264605519939) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543159) (lf 131948912214046) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 140751984877656) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 1153056760375722092) (lf 2089087) (lf 2089087))) (node (node (lf 6509813777) (lf 8265006115321614434320) (lf 6509813777) (lf 6509813777)) (node (lf 12953575599) (lf 1144024264971288648) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 130849266073608) (lf 16443547813) (lf 16443547813)) (lf 3211559))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 130304812884109) (lf 95669054717996) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 1130485979774369812) (lf 16040648847) (lf 16040648847)) (node (lf 13503521126143666995246) (lf 9076536757075279380502) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 98966985670686) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 15033172052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348761) (lf 140748629696550) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 1108015258624950320) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 6346364587667236257808) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 864792845495992472) (lf 8264961094718503436332) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843423) (lf 1108015261108060268) (lf 1843423) (lf 1843423)) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 94568200896536) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922744) (lf 85221680726024) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 140751984590856) (lf 15638257831) (lf 15638257831)) (lf 3375413))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 7584096273) (lf 85222217875478) (lf 7584096273) (lf 7584096273)) (node (lf 9372026984762366017710) (lf 9076861016248450646038) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139277) (lf 1008900885470511148) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 94563637493790) (lf 1499191) (lf 1499191)) (node (lf 119311374549144) (lf 138005219033136) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986815065) (lf 1153049060304551992) (lf 7986815065) (lf 7986815065))) (node (node (lf 1677893641) (lf 117657408552976) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 8855337970971087274030) (lf 1466539) (lf 1466539)) (node (lf 140752589652184) (lf 891789696731021320) (lf 140752589652184) (lf 140752589652184)) (lf 3195139)) (node (node (lf 30239724199943) (lf 864774695634059288) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736542807803314182) (lf 127553751547912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145161) (lf 1062926485121531916) (lf 16175145161) (lf 16175145161)) (lf 3408193))) (node (node (node (lf 7453250302387237781643) (lf 83568521404440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 139650057355316) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262509879316) (lf 828752501791981604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837160) (lf 8707836070477622345764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 864791188308672542) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1130533262130511942) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 9003056061838852423768) (lf 2089211) (lf 2089211))) (node (node (lf 972878684850667668) (lf 7084324422609508073488) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980123837) (lf 9298059833138968330294) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1062930883167813640) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 15637880997) (lf 7084333434206809341976) (lf 15637880997) (lf 15637880997)) (node (lf 7047028745) (lf 1130493675819008012) (lf 7047028745) (lf 7047028745)) (node (lf 110016824881924623630630956) (lf 675621311187435540) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 11677319198) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 85221681004558) (lf 15906480331) (lf 15906480331)) (node (lf 8855504637150434525356) (lf 9002839851673342902292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 25840603766799) (lf 688195) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 117661166649416) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 1130512369261789222) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 1044943972181000240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 138549404860500) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825639449) (lf 1080981565829988382) (lf 3825639449) (lf 3825639449)) (node (lf 15101305037) (lf 1071984265065775208) (lf 15101305037) (lf 15101305037)) (lf 14093884496544365527102)) (node (node (lf 6510092313) (lf 8855337954478412857360) (lf 6510092313) (lf 6510092313)) (node (lf 17114325167) (lf 8855446073854818779212) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 972878680487821320) (lf 7986815079) (lf 7986815079)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674252) (lf 109962706092076) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130855441318030) (lf 85222083657748) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 828744798566744086) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175854093) (lf 5637693470) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 138001997414448) (lf 5973385289) (lf 5973385289)) (node (lf 140204310421687) (lf 1108019656671526960) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386017198214) (lf 684626313834856464) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516147) (lf 9371846803936382615596) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 140753327054956) (lf 2089183) (lf 2089183)) (lf 141304224686305)) (node (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 90170355646472) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 140753058463752) (lf 16577781959) (lf 16577781959)) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 91277957943850287122169870) (lf 131953073193006) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890682896) (lf 1130531059885998102) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 7584211049) (lf 1153056754604359702) (lf 7584211049) (lf 7584211049))) (node (node (lf 3288473609) (lf 810743601377476654) (lf 3288473609) (lf 3288473609)) (node (lf 65424767508503) (lf 1135001672419213342) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 1130512370469748792) (lf 761939) (lf 761939)) (node (lf 7852597305) (lf 9076897063737167347768) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945329673) (lf 139647641436176) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 8264961099116549947444) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 828740400519954440) (lf 827427) (lf 827427)) (lf 3449251)) (node (node (lf 10847144912192639614982) (lf 1008889885857398808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512007) (lf 130852286480392) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3522881))) (node (node (node (lf 42334217674757) (lf 548894) (lf 42334217674757) (lf 42334217674757)) (node (lf 62126769446957) (lf 12214501430) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 1130522264732368932) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541480) (lf 1153051257985663012) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 1144014371850010678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1080963973643681822) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 1107994370387132486) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 9076861052532334362712) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 8855211853688846254096) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 972859988789870600) (lf 7852597349) (lf 7852597349)) (lf 3211543)) (node (node (lf 127555698213028) (lf 7527091320773662916632) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906183) (lf 891797947766325260) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 9002686729286012026900) (lf 132507057873069) (lf 132507057873069)) (lf 3359063))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 7181033515) (lf 900803493995544600) (lf 7181033515) (lf 7181033515)) (node (lf 5167996939) (lf 1062934733606715404) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 1153011674492731412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835723) (lf 12080144436) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333678096) (lf 139650191573046) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151126) (lf 1071946881670430756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 140748628820006) (lf 16577880275) (lf 16577880275))) (node (node (lf 810731505810817156) (lf 963880277192015939) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 1144019866924613662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 1044953871208480856) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 9076861061328427384936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269899) (lf 810727103401459728) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1080969471202066496) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 90163174998024) (lf 16443580645) (lf 16443580645)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 13690830878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 1062934733740933134) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574827) (lf 9003056024455457079316) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961448974183116652550) (lf 15033172035) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 13690896460) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 1062940781927301158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 1098997064119550000) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84023517546404981246148614) (lf 1144031961552699459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526455) (lf 1135039055815114782) (lf 12953526455) (lf 12953526455)) (node (lf 6510338135) (lf 140753058881640) (lf 6510338135) (lf 6510338135)) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 1143993478645710864) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 9371954913417183887446) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 1044943972181000200) (lf 7449927719) (lf 7449927719)) (lf 3408175))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060971) (lf 131952938975276) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167980561) (lf 1071941933398343700) (lf 5167980561) (lf 5167980561)) (node (lf 17114718443) (lf 9076626829067826954262) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288473615) (lf 783720904101576748) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 129752774836272) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1144050111280365750) (lf 9002983986652628320312) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 31337759301653) (lf 95667175669776) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 141302345490649) (lf 140753461534830) (lf 141302345490649) (lf 141302345490649)) (lf 1157564759124345024)) (node (node (lf 15369412773) (lf 123155503644696) (lf 15369412773) (lf 15369412773)) (node (lf 15302492360) (lf 16844718088) (lf 15302492360) (lf 15302492360)) (node (lf 13282160193960349040712) (lf 8707538819708075819020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359035))) (node (node (node (lf 9740205143287027277828) (lf 864780748316999696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1130538756467507222) (lf 16309182611) (lf 16309182611)) (node (lf 7584194609) (lf 1044925280483147812) (lf 7584194609) (lf 7584194609))) (node (node (lf 9731948684) (lf 1144009973803499566) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407855638) (lf 864790088797028382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 1130537659237564472) (lf 778267) (lf 778267)) (node (lf 1693418338862694456) (lf 8707908146763358076998) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48932092846089) (lf 900799095143383056) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 9298059832039456702516) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 675621309442588680) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 15503646887) (lf 6641602569237720039448) (lf 15503646887) (lf 15503646887)) (node (lf 5973286983) (lf 138005219033096) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 9076473702282449567758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 918817892505059352) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 1098963530625744908) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 1044916484390125588) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 12886237248) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 117660629778496) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1107975678689460260) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 1153055656166457382) (lf 2007157) (lf 2007157))) (node (node (lf 98966046916740) (lf 1144024264971190339) (lf 98966046916740) (lf 98966046916740)) (node (lf 35737953558581) (lf 1135019264605519902) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1071975468972752984) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 9076870070726705397868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362330137) (lf 8264961079325340647440) (lf 4362330137) (lf 4362330137)) (node (lf 8523341871) (lf 918844280784126024) (lf 8523341871) (lf 8523341871)) (node (lf 1941733) (lf 118753161773064) (lf 1941733) (lf 1941733)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 16107044894) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681615) (lf 1107970730014720014) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 1153051256911921172) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 138552156323916) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 1098969578946330662) (lf 5973401685) (lf 5973401685)) (node (lf 8523800691) (lf 140753058463792) (lf 8523800691) (lf 8523800691))) (node (node (lf 118207768879239) (lf 1144052852273938499) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 8264952087519248678956) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 1099008061853302892) (lf 6376054815) (lf 6376054815)) (lf 9408965512754617893054)) (node (node (lf 1466531) (lf 9298239956233342550032) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 129752774959212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 140750776483848) (lf 16040927463) (lf 16040927463)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 7584096329) (lf 1130493676490096662) (lf 7584096329) (lf 7584096329)) (node (lf 140203773452463) (lf 8707908120375079010326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175837705) (lf 900814494413422636) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622395033) (lf 134150821412912) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986913385) (lf 8781695115361749106744) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301641) (lf 109960827043856) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 8855256906177794457646) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 140753998102555) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157563658807279808)) (node (node (lf 125905692565637) (lf 774702701744472088) (lf 125905692565637) (lf 125905692565637)) (node (lf 15302492292) (lf 138001997414408) (lf 15302492292) (lf 15302492292)) (node (lf 132506789388489) (lf 7969732107153134878732) (lf 132506789388489) (lf 132506789388489)) (lf 3522875))) (node (node (node (lf 11476770955) (lf 774708756306296856) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 123157382692916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544200349672429731860) (lf 1130494776941264932) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141303419363565) (lf 1107975676205858852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1008905279020367902) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608356753915930) (lf 1044943975603830854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 9003074066341757288518) (lf 1040507) (lf 1040507))) (node (node (lf 119309428007061) (lf 1143993478645268496) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107757) (lf 9371954894725486215220) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 891794094777597960) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 12416508069) (lf 8855211858086892765208) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 698139315498287116) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 1098956382188994574) (lf 68727060930605) (lf 68727060930605)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 1134990677303263256) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167996941) (lf 140747891376140) (lf 5167996941) (lf 5167996941)) (node (lf 139104127393965) (lf 140747420860436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891447050372) (lf 13691543628) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 139650862661696) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 91269867372582) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1098979471933243440) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836387863) (lf 1144026463994478659) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 138546787287070) (lf 3825655833) (lf 3825655833)) (node (lf 6241820749) (lf 140754334449752) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 9076897093423981297774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6510092319) (lf 9298023783451228373008) (lf 6510092319) (lf 6510092319)) (node (lf 17114341567) (lf 9298167929425630068808) (lf 17114341567) (lf 17114341567)) (node (lf 1876133) (lf 134148203610120) (lf 1876133) (lf 1876133)) (lf 3227943))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 846771849111306380) (lf 98967589650476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 738675560972320788) (lf 16040845455) (lf 16040845455)) (node (lf 140203907735787) (lf 1153011674626949142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783705509597364358) (lf 105557411520542) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 16107044948) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401673) (lf 140754334040102) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 140753326932016) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 6715299469142098378768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1108015258960576620) (lf 17114603743) (lf 17114603743)) (lf 141304358904033)) (node (node (lf 10773132750418740527108) (lf 95667712540696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441906360) (lf 85222083428360) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 1062977062656868360) (lf 16577847527) (lf 16577847527)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 11677630510) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256455483408) (lf 137998776008726) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 1974385) (lf 1153051257046138902) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1080958479508570156) (lf 3288473613) (lf 3288473613)) (node (lf 31339772796951) (lf 963864884028997662) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008925627905540248) (lf 17181138992) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986815033) (lf 8781713129760258621496) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410069) (lf 123154966773776) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 9298059828740921819182) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1044912086343319560) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 56628540203047) (lf 918817891967811608) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 138004279394312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1107962482066325516) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440961))) (node (node (node (lf 1155085) (lf 1134996726496591896) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 105565330604086) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262711230484) (lf 891802896575283236) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1153054011731837160) (lf 8707908128071660404772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 900819985864613942) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 918834384642424862) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1071965573368102982) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 9076843038133824847960) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667668) (lf 7379472327789397770256) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058221) (lf 9371846809433940754486) (lf 12685058221) (lf 12685058221)) (node (lf 1089999768121016482) (lf 1098959680723648520) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3162383)) (node (node (lf 12349391012) (lf 8264925054926368129048) (lf 12349391012) (lf 12349391012)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016382146554406048989228) (lf 7305586274501646270484) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424597)))) (node (node (node (node (lf 729663413244969092) (lf 3228009) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416805) (lf 12080021534) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 137998239137806) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368015970476) (lf 9076626827968315326484) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750411) (lf 14362632278) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 972868789379727398) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 1062958370958917680) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832446984211) (lf 138546787287107) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543129) (lf 1144031961552699422) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 1130534363923857512) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 6510092305) (lf 8265060158517142978576) (lf 6510092305) (lf 6510092305)) (node (lf 1581121) (lf 9298167931624653324364) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1062950674377408520) (lf 7047274567) (lf 7047274567)) (lf 3375405))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 972862741596012564) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192058031) (lf 972859988790083606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140973581) (lf 117653516083230) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 131955757547606) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385241) (lf 118757658394672) (lf 5973385241) (lf 5973385241)) (node (lf 140204310323415) (lf 140753863868464) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 8855121781696298680336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 1099009161364930670) (lf 1843297) (lf 1843297)) (lf 141304224686273)) (node (node (lf 12148121765) (lf 109961363914776) (lf 12148121765) (lf 12148121765)) (node (lf 15369609417) (lf 137999715434504) (lf 15369609417) (lf 15369609417)) (node (lf 16577781927) (lf 1108015258624950280) (lf 16577781927) (lf 16577781927)) (lf 3408183))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473472743178256) (lf 1062934734277804054) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 62129856913457) (lf 747687701318516772) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 401425) (lf 819750800632234030) (lf 401425) (lf 401425)) (node (lf 30239992635415) (lf 864786790262095902) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 972878684984377400) (lf 761931) (lf 761931)) (node (lf 7852466233) (lf 1153055657374416952) (lf 7852466233) (lf 7852466233))) (node (node (lf 48932092846101) (lf 783705503086919696) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 864790090139303988) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 972855590743293960) (lf 843843) (lf 843843)) (lf 3482023)) (node (node (lf 12282355879) (lf 1080947480969068568) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 138004682096648) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 8707836057283482812428) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 81000834017446539126980612) (lf 11544059948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 117659958689846) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426915254295) (lf 1044925283906158628) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663525096) (lf 1153055656032239652) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 105558753960000) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1144014369366392862) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 9076897081329353392216) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253979) (lf 9297933711458680799248) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 9298167919530025418806) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 1062931982679457800) (lf 7047258149) (lf 7047258149)) (lf 3277079)) (node (node (lf 15570763942) (lf 8264961083723387158552) (lf 15570763942) (lf 15570763942)) (node (lf 15638143177) (lf 1130512367516958732) (lf 15638143177) (lf 15638143177)) (node (lf 139104127639757) (lf 9076473705580984451092) (lf 139104127639757) (lf 139104127639757)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p32543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108c20f850ca11316248444f958b620ff47ca50938b4a0f52848c51f1f71423e02083d48b5301042d4508d8aae3f92845c16300c9205642188150ac1019e16086a680cb01940008066a1130fec2eb508782d204ea842c07701d5420e2d68fe4a103418c30c507f8d061c1c350507d816203a283dc43501d141e60d285ab05c2077283bc03520e541d60d285ad03b941ce1ff83cc9fe306940a782d91fe20192838c24903b541be3e887e71dfd41b61dc847d07a516a61dc85a908f60f5a830d0610f3941ae407879aa027404c249c5710ca9123e249848f0a1941a67e3881aa0cf092c0ed50658c36418e2b886a0a0c31f443f383d4a0bf1a0c2c98576a0bb13641ed84d2800b00f4093800500c5416e0a58062a0b30b84826476d8b5212041eb4309901e1db2183c307069a0c227dac1a31f6941360d2904ca0af0e5c79250558f2e1de641a8778a0a7125c1f15051801e002c09a504f801604da826c5a100920772825c1270f320b4e417877e859f0b4c1a282cea09314e41ed84a2a08f14cc2a650458a6a15427bcc53d0c821c9a355c39d1ef104f627b84f107361caa09cc13d002a04e2352c4090875188e35585670d49187e31185650c3d410e28f873d0aa14106376851b00f63eb42f98229207f21343d1c8330f452e2634a8699171101ce220843900e602da81ec20504b940ee2cb81d0a07301b404850378c4a10e281ac399060140ce2ba801ea06303cc09b502f8ac6159432a4f3184ba1bbc79848238fa2208a816c753103506ee0d18029044606ea815c06d016d40a629c850ca04f1bd437987488d9b1a0c35346c98d9215b436650258b1e408e21283cea04306ac0f6c5bf03d9407e28e8fb8a03b0e547be501b89e213d421c4f9f8a3a0f3a2aacfa11f3d154e2aa84f10aa5406642f87cf86821f7c3e7501785ce405642c87c1907a1f02500c6b70d662802809c5b70e421b1a808c593079d3e7e4e3818d1459066e7cf819f033626f2806d00d201f06640c989b2a01b26f40c68a22a01701b40495009830e024a6e2c0c901aa037c6e25007835a082c00f4fe580823f92802cf270666041a801c3950759400605780e89fff01040138fe48fc31d943a9c7530fc20f5277fc5ad07ab0ee41ea4ec99dfe1b7436d8ec89dff3b743708efe9ffb140421d4ffb877201341eb4ff981923582762c6d30da23b127fbc03502113fd60d585bb0aed3fce0d2814b05c201747f8c1dd1fdf3cdc3b24fed81f2123c2344fd387d63f4a21bc4370a1926267f689890d26261a7f6c6950d3226927f5c0610f1b1e3442187668f5f20d43d74fe98b8e076c79b881a8fdf203c3f74fdf90821eaa7e9cfd31fbe01827f3cfc70fd53f961dc83d51fc701847f0c7e11fbf21043b2485390a621543f94fdd87ea0fa45e74fdb841209a27ecc46d1faf212c3fbc83d0fed3f562bb86f70d0e14327e9c3b9034a1e4c3f081dd0d6e0f5a7e8c3ff0bad3f3e01a83cc9f9b0e041d34fcb909620ee373875d8eba20ea7e4c5150df93f1e42087e09f8b28740c889b69f87068c0dd4fc1951228940c789be8dff1bb437f46fd8dda1bf27dfc0511f7530ce6198bb902862eda619c155029630ca7dec5af0bad3eee02c843a9f6f1bdc7db4fb98a6a15327dbc6850a193ed6155857f005606f27d9c20900e202da04cc0f30211025604a800d01313ec637a853b0d861caa7d7c6ef0d661c5a7d6c36f0be61c0a388c6f5072e14dc39d872b0b6e0dd428f87111f5717740884fa98a6e1bd439d8fa7872e1cb27d2cf6f0f093e8e4e4818d145d3e860cd819513653e7e4e3819915210ede290871082231bcc38787110d0616342bb410b8216003c08843b5876e0d0c1da4757806a0f223aac0090eae1d527c9c4a11f253e761ce872e9f3716241e34f998afe06ea7cbc39b0e513e5624a83e29f270bfc7c14f918b7a1a0c17c86ca9f1f0a4c1814f8d803204da09dc0f302751cbe37a872e9f1706a401b801e9f13082411b482d908220b2614cc2b185214327c3c597006e0f2a7c2c8430f193e0e34186ca80eb061c03a4805905e20127c0c1ab03d93dfe07b81349efb08241374f7b86663d7a7bcc6f50a7a194c3964f77835617040f64775906a1dd27bac375076520ae41a882a8f771a0c35047618ec21eea7b9c6f30e211ff642a87fc8f4321243d04f718ffa215442248039022200a7b7c75d10013db640188110f851ca637a87289ed71a541b687009ed3177430d47b590a621543da4f67841209aa7b2c5b10bad18561048615038608e27b1c5630d8d20c62db86c68ebf1d7c4184f619e5621127afc37307593d7619983ac9e4b0cbc7924f5b86720b9a7acc1ad035e0d827abc20904793d56206850c9ea70d1c1354f518de60dec30b87128ec71d8c3de82e69e9f0dfc79e4f4d9e7e0e9a7a5c1bf06ee08da3dbc8490f6d3d26257846108e13d1e23084869e8b17bc1144f4386d22a8a7a0c6ed06361a541d386ff1e7f211c3ea4f3d851a0b9a79dc32b02f13ce62c983cc9e6f21043c94f3590be0e9c3eec7610fb9204e3a988130ac13cc6798871c9e670974798c85b0f5320cc3d447a590aa1e92797c0f3003d211e42488468f0321543c04f2d90ba1e1e40887869e5721544294f29868a0c0a793c32d1e4b0dc41d64f2386ee08e2790c85310aa1f4a78fc5e706b6143278ec40f0871) (ReplayFast.packedGroup 6 0x462e2d29189804603447f2440b8816179a8c3c29306094616829817aa307058c77e5181806243928bfc0db00c145f62d3803f018a45ee12b917980c245de7f781daa2eb36fc0a2815d1caa414c77e5173a1861d928b8cdbf03e6414c76c81671df945be1fd83caa2d71694020802301a245ac1ea516d87d636fa8b5cfe100bd45a633483e90b8d459e3f68458a2cb0e4c7935163874a0a228b0c029043a3f0a8afd1151e29457602482d903b9456e14983990609456627884a6a2af04ac07e51559f0a20742e35153809a16b483351238cd2448c2e351518cae175a88ac5af2229453e33485c6a29b0dcc1d6834f0479452e29c90a6a29314e425151478dc23bf28a2c6db1e2144f617a913d1eed450e1f283f51e8a3c1a8a0c7bf05cd3eb62d6804d04963eb288bc59f07d20f543f18fc70fda206c88b513f84ce16ec7c0513d83be04e2092c0ef028e049286ec04b21b9178619483ac845f08bc2f0912ea277104c30c513987260eba108c2110aed13ee27d8503087d448689083d4a26f1404285843aa26b093c31a513387a210f2898c56b0c3144be0378212a25b0e5c1d94fe79dfe3f9c22b512b87360d82894c423079d449e2c783cea1c31a1c8705125823a1d52834c3d50cba41a2891c81b1f8e3bfa890cfe708b1447e34190e0a23b3cdc0ee511788b2171c2099116a23716241e5511989fa15427e8c2491fa1445e2bc83caa22b19c42eb51138b6242d2888c4fd0a9943e62c790f2a1cb16241e6440d881a01d286dcc7718f2143226bc53509ad011602290daa19b16840ed509b8b720f8a835cfe708b9415683590749f5f011c7d74fad9f5a3bfa73bc6690cce39da820c4fb0a0610ea7f9c411003d3fa63a183b49fa714742a84fd1814e41540ed4faf9dfe16b41248fad8fce1e740ed4f998a6a1a927b5c5850bad3d3e2e083e29e8b16cc1f14f1f813e1d52762cfb90a6a43e242ac5ab1fa5212601e8ff2908716847f448418af6433241ec5b721c920d61b7904090671be478f482786de3d12412c03b21b5206601f9070902f013484d476d87721db2408c6cf1d89203e0d18f98901b1bb47d647118e223ea2405c52d1f5d20262c48fd08e0b1bb438241b9834606e20dbc1a3036d06f60d181bc8ff30c3c7a7418b82fe062a0ecc1a503b10f5e1dc83d683b706940ed47198dde1c6238fc6ef0e3d1c6e377871a8e2f1bbc38b47df8dda3daa380c6ed0e010f661dc83d88e071bb4381471d8dde1c72035c7df00d51f163ef87c48f9320443e447d190221fe23adc7d10eb51dbe3e8876e8eb3203c3ac47e5901e1f92403c833100d1fa641987e88f7320f43dc47b390921eca3a8c8490ea1176e42a85da8f9721543e547bd90aa1ef23f6c8350fd90a4642182908ee7210c3b94009908200222edc8250bb5201e41385da8ac320642b047cd902e1582277c80b09dd1f2e40384ee8f93203427747b3901213ba1a0c7cb06811dc63e683408ea31f241a042918f660a42035c77100d500263a880088eb31d64004475b8eb60022832c7070b1a4192887c5710c35424e0239092a0eb013483a45a987da16a281dc1a9207506ee2c081ba9ef31bd47bc4eff809a3bfa1dbc6f3076d44361ca8f5e9f4f1bd47d340fd830a03f2346c6f70d19084e0d682128e4f1bd4393472b8dea1caa396c6f50e5907460d481d08bcf1be42f3470f8de61c3a386c6f30e191c2e379870a853f06bc14f47138de61c4a867c53d219d43162de90c49f630e6c7d84f7780b23dda7a8c5211ea1442e1aa834f060544264ae86b512953e462ac8634848312847c8423b84760d1c120510789ea10fa882c6450cf1440e11a8360a20301a405350ff8162039a87ec5dd0c3143ee27890f989ea10ea84bc58f212d1e763e8879ca1ef103421450f585da0d82879c409085143862db90e09fd30694125865f1fd141862cf9060a05b167c8165069a0d2171a878c503095143be20484388feb21243fa50dd87724372876c5bf05ee3e0a875cfb70a1a43a607c8468a1cf03d428650e589261b120eec1a503b9438e2cf87e0a1c31c8436250df817601820f6c05503560bfc0f6507f8b1a41fa865c59f07a91dfe01e90df0efe432a86fc02502ba018a059c0b3003d437623e83d6a0cf06948334801890613bc400883d1015436e2d09070a1b31a0c033c59300cd435e01a8098a1ab036403048238ede208c2e350d390461dba868c6b51419433e3298f9ca19b19942e350cb81de052409350c99fde0172829c05720a5431e219850ca18b015c25083e29053210c41444418812143221ec43d09fa1102861c0a70eef21043bb50c182aa0172825c041028a03bc82550bf8f260a12854c16d2151412e1708481209641d2143c1a5050d41de2c49076a17b00c41e650bb8e6e20be29b85508f8f21543e383408eff1dfc417876aa11316cc84450b9872e1ce41d95071834a41c285bc0d900c942d634186c4a1671614858c5dd0cda18721e9c3b907a542be1cb8f26a0df013483a906f0f3942b61b982369fbf140c27e84a2850f076c14387939fbe1e4a3bdc8410ef542ae28184a2a12f00c484b50a989320be409c50a7881210fa852c4790d91428e0778126a0a716cc1fe9052a1431624018909f87f60f3284ec56f003d426e1dc82e10eda41d4835d06b0fc942662c2803107f6425e21283caa12b)) (q (ReplayFast.packedGroup 6 0x37cc75a80c3007634e469a86690fd63bf41fc8f4f133a10ac05380e508463c3e01883c88fd7156c6df87eb00c219a43b487ed0ece3e1437086db1db23c440f78e7b2252378c018859321251fae6df8021004e39ec0f7859722d91a166df8eb51be6030c3348684800b36fc6f98eb5018600ec32b8f0f000a3bc4342cdbf0076208c73d859f07de3ffc2099120800b451c6f18031000a1a1477e83f907911a1600291471bc600c436d90111e2100168a38de30ab6104c20f8423000a0efc1fc8efd00d634e469a84310c7214347fa86852289001602c865700d636fc69c8d351e9e10c43228479014e11642868f771dfa1fac3f8849d05aa1dec3b78e5502a200128a3c55b0cae3ad46df802300c2451c3b4841322cd451e6df802300c21d9c7c291291cf607bc7c38ed907f2451a894c57f22c13ffe2cb8037079d3c561c98f249e1f01ac78386711e29208e2cf83ef004e15fc31945598bca084a2a0c0f508d1091e2b885650d4d01ae7878fff1e0e15041238e7b00d615fc2cd855880d7208c72a854100d6378c6df88210612437c6f9804f230636fc0358de30a8220841849128a2ab15fc2cd865f22aa458286fc0230076437a123cf0f1ffe3c1c8b88246a31303cc15e810c848f091c77e9193061220842a0806b1bc63c3c7ff8f070b3636fc2e38579006e462489a8ef0848f464c3b28f371e1e36fc1238e8b007e419c75a42479ffe3c1c3708246a327208c72a854100d6378c6df91930072460e01f80cd00823a2c0328ef12306465e24b83f91e9d464e2a08dbf00d6378c894c02320b7033403048238a8236fc0358de3004600f482d88231cf636fc01e854100d6378c7878fff1e0e166c8c486351de215e401b912922db3b6489ec6e11dfa44d61fc83cca253208c73d8dbf1e1e00f43b28f3703de3ad48338e8a9fa30f5477848239b7e00f42a0806b1bc63c3c7ff8f070afe18d6011859b01a21974319c82300c115762cb80370799156e1fa8dbe8a8336fc7ff83f51e0d029e248848d0a1901ae7ff8f071b7e0fd47878fff1e0e166c6df806b1cf615fc0538eb50cbe171c4108309216d029e7ff8f0700d639ec2bf8f0f0b3615040538309104215668b885c68a8305048b68ef11b7e00f401f8e551d16058c0b08efd1db2125c89e40a7814e03b66df919d00c101ae0538dbf00d637cc01d80ed00c209360618eb481db01ac6f98f0f1ffe3c1c2cd8765061220b44108eb50cbe171c2ac913480d701ac8b68ef11fa238b475a8f0f1ffe3c1c32e8dbf01ba19e44ce83db135203b41fc8efc81db037432e815d00ca1da43f684b308b901ae017916d1de206a4029806d003e026c7e88e2d014e01dc7878fff1e0e166c6df8d391a6a02e475a865d02aa019418488210b8e15e4035803d1caa03e4894406b9e1e3ffc783865d0b3636fc716815500ca0c2441085c70aba156c2ac87690fda1d94416876701da34cc0358754848f07bc76c406b8c6a116422e8633049a091c20385410e3601ac42f4fd1805e06a4053916d1de23c3c7ff8f070b3636fc7e88df300da014c00f80f31caa00f48ce8061061220848cb865d0b8e15f48c98f10a32f36fc017916d1de206a47e88df300a601b400f80f31caa00f4053919d00c21da43f68fff1e0e3c3c32e84590826402a7e8c02f014e3ad46df803b1e1e3ffc783859b0cbe093c06180610ed20c243d78821050a171c10a857d20760b1c78840a7a2da3bc46df8d391a6a00040108003004e009473d8e2d232e46748cf8df31e1e3ffc783865d0b3636fc75a8679049e3f444ce80a71d160fe43bc81ef1dfa1da476c816700c9467e2cb806d00a63e2c07a9129a252431a8cec0db1b7d465e7ff8f07004236fc0138e7b004a38b48c98f110afa02e48b68ef11e1e166c32e85c7103e1fb422c845d08263e1c1fc85451df9464e2cb82c7079e02340e8516d806245b28b8c65f1d6945b66df80411e1e3ffc783859b0cba41a406d83d50af21f8c3f6909388b2104c1e750698b3641a27ffcdbf1d6a03648498ef122da3c3c8498ef11d6a3ffc7d68e8a9fff3c3c8498ef10b4a36fc0f88fff1cf5450e01a8f38a1273ad47878dbf0cc2424c01e803f1caa3a2c82991711dfa0fcc8cb8064a1273ad478790930cc2014c2d98dbf232638b4012917500ba1d943b48f370ef61ebc8338e8b233a0f948a183f308f23bf482985891caa03bc09382d5079a3e0401880370486378c73d821d050946767878eb51b7e464c716802522ea01743309196a33707c473d519983e63b628cbc7690fda0fec22c84131f35464e6df90c3232600840138e7b0b16427a861d0c31b7d464e75a8f0f0cc236fc03087690fda00d422c8413232316248b750c7885a431a833c5a720cd424e75a8f0f1b7e37cc8498ed923263cdc8c881f31d1546563f68768a327424c76c90a11b7e3ad4061803b0eca018402e8dbf22da3bc48ba8e2d218741dc1f98efca14336fc01381f51cf5424e6df8eb501863c3c8498003004a38b483b8efd02ce42843b283f300c942866df80c3049e00ec86150939b7e3ad40618f0f0076463c3b28fc7212642847785093a2da424a8c8c5a710314636156918ca2e7161c2eb50a1a2e642846f151739b7e3ad40618f0f049e00ec011806922e6463e6df805d02ce056c77e90771c5945ee2d38023017645ea8c6c5830379) (ReplayFast.packedGroup 6 0x3cbe42b88470fbd3c7e1688f1986aa08e2788c3970e760eca783c5190d261c0277ec6b51e313bc62f98aca9db33d843804eb58dce3a2e3ae88589cf71fdc2364e55872a0eca716c461090537ce35c871a9bc70e2c6dfc6b50e3534e614687c69a6f0ccc1da4d338eba212a4c6c80310b924ee3498efa8fc30e440c5871b02261ab4182425183be09a2076c39306520ec2035c04f1e5d000e3f080ed1b7e000c01080271cf6162c1e64003927601ac00184351de236fc1f5825122fd24ee03580030fc210d47788dbf07d6094407687670eca3e147e38eff07aa3a2c2ab81f103e63ad473d8ed922c2009c8c681bd1bc63c441558e2d005a3ce23f0c25101da000c6df83e507f60ffc7788efd0fc21d9c3b28f851f8e3bfc1ea83d31d16155c23e81ab00a207c40f98e551d6a39ec76c9161004e06f46f182ab00da00c47978e2c8fc30f941288dbf22fe03b41ff8efd07ca36fc8508ed902ce42dc75a4475809e03cc7c544378f961fcc23a4255a2c2033c7f5425180d6000c1288dbe81db000c0358dbf01da0946020825081db000c03582511e0e167c6df83ef01da00840128e2d0046378c1ea82551cf636fc78383ef0fce1dbc21b82bd1d6a042c6df8141216d10de12a8e7b000601ac69c8d3503fe014403681a9003e03d47ff8423083e10da076cdbf1e0e0fbc2cf87e101d915662ac83608ee3014489f442b8afe009c3b387651f0a3cdc40781bd219a0dac102842a84ab36fc78387711de20fbc2cf802704a9206601380cf1fd644a23b8c003086a01aa218c0cd00c910ae2d0803f219a0774146838704ba1ea43b8440d8b4215fc8a7425581b63f92128c4351de1030e01780ea817715c435340058312258a001c0c3000a3a2c6df8df3007634cc69b80bb08563bf483b8f07000639ec0138251081a156a128c57f004e168401d87670eca3e1479b880f037a209486681dd051a0dac1288255014b1f1c3cf82288007001474580c3006a10ac77e90771e0e16846df8df30076165c7ff9135079a104c77883e51dfe03143f187e71fca3f9c3bc876f000602940c880648857030c6f98dbf08623c1c06290c3085510c66df8df307ee0304215c42b211636fa215c0051d1636fc6f987651e6e10ac78388251d6910ae3b28fc7018600d40028e8b0b12430c77f909f1de102ee061803508563c1c2188f391e2202ec36d8efc817710ac78380c3006a10c479c8f110afa36fc6f980bb004600ec1e685971cf620643b3855a903336fc0118f85231a06f476c82a102de042a218c3e5000a3a2c6df8df308563c1c2d090df0eca3cdc40c8eb4885737cc6df80bb0046030c0028e8b20ee3bf42158ef10b5a0fb47f2442b8186162401a909e818700147458dbf1be600ec0358d391a6a38b401280c31db2056c49d80b900ba049472a898d0b5a16847788f0700ae16241fd909b086210ac24e850d01ca26760188423079526366f98dbf007600147458e2d004a030c76c815b127602e47b6493b9c5a36fc0618ed902b6001474580251be600ec062805d0eca3cdc4ce8df31b7e00ec0028e8b1c5a00940618ed902b6031402e81251caa16b42d08ef11e0e414c77e83f3127504963b2877b1e6e1d9c0d2915d05b203bc2af81d91e3e049249dcfb51e0e36fc7168025000a3a2c0618ed91be600ec0ad80c500ba1d947e38eff1de20fec49d91851db23a2c72a830705b226327dacdbf1c5a00940028e8b01863b646f9803b02b6031402e87651f8e1d9c7c283f51f6a3bfc73d8ef10b2e00dc89e4f6d80ba1d9479b899da0e23ad2126c2ab036d030e716824d1e0e030c75a493585ce17967b68486818700147458dbf004a37cc01d80c3008a1e6c184855b87ea0182126cdbf004a00147458df3007609348ba8ef10b5a3ad406190710f360c241f58060849b36fc0128df30076156c126805c8ab700147458dbf03ea39ec0128df300761d9479b8eb5018641c414185ad1e223bc42c3806b07f6457a206c0c11b7d00162ad8f07000a4662141c583055e0174130c78d03790016130855b1e0e00146df8df31d6a01ac2dd82831cf6179472a814f081a0a84155810b1c5917966df81610ab63c1c6df8eb5050639ec6f980c304c2001403585bb081a0a841558e2d01e61fac6f1823b043a039449a42838ab607c478342618ab63c1c0028df31d6a01ac2dd814104c239540f98ed9233636fc2c480c30076009c20682ab231e38b43b29077006a3f1c77e83cd07ca0fec8368ef084c305042ad8f07000a36fc6f98eb5018601ac2dd803b00aa07cc76c82611f0207c41218e7b004e01743b487af081a0a841558e2d01e60e94141821d133910366df8027018600ec02e87671f0a463478885870eca3f1c0de85570bae36fc01d840c84c336fc75a855b1e0e05040028df3018601ac2dd8261233636fc01d802700ba1d9c3b28f851f8e06f42ab85790bae10361fd83e51fa1098617d82fd1b7e3ad42ad8f0703e63b640a080051be6030c03585bb007634e469a840d06c209840f88e7b004e0ab402e8f110ece1d948b98f851f8e0f942f2855707aa0fec77845e59b7e009c03585e51f86458410a912f1bc510361a382a10252156c78381f31db201540d5858903e239ec1558e2d006a1fac00f840d079d26766f187eb805a043a342c7ff0905156e03586851de201642ad80051b7e))) (q (q (ReplayFast.packedGroup 6 0x463a8cdc37b2335467e28e854ca30b02248d14f43841202c4329839d04dd2e3e8cf833b1f822e3c5c98f4315361a4c8da4f438d1e0e0c25584cb153a2a6c29784610d321a4c5338aa306ee147c3878733154a1acc38d88591ede121c0908a79052645b25c7c33b17263f041c1919f234a299c1bb8b8f0956132c54e8a9b08c23d0c1d183a5230a47345505185a3362a8c28c870110961d7437386ad0d6e1acc53c8aa50a6e1cdc09e85509e870ddc8c2919b15463d0c28c8701109621443fb87dd08e20e9c07f831514f2463e14981bf059146161bb9185062a29e4149918ea35b18b438e51a38106007a5c7c33b233e3f045c98193129e469453391ad171e0e0c8d151cd837e09e410081f714a616d410485d70b0a08e28c2d1851d2d468e29a8fb909e6143c28f8aa31e861c0442288511e561f741d391cd23622a9438d8de30d5a1acc8d18a78a39b47345504b8f870614c455291b11f722a8428f8b8f239b09e48e5d07d14a546b60c991ad129d47260558074a38f06fc0fb51ad91260c5453c829302f605e40828103025a46b400f80831e9546968d28a9aa38b154c2a685370e8d46960c9894f06762e4c7e0919f238a12ac2658a9d08c246941bd8aa30a32471a8d2c31b126a29e41c1831b09962a74230836523662a6428b91c92336469455091cb0fae294c13c83a6926b0a3449a51cb84120e640ef81f703fe09ac0e18fbca34b132c54e846109561fdc3ae8471234a1b9c07f85c30d5a1adc359817103fe29e455282fd0a6e1ccc39551c98a2e12ac55191c79fb2424a8e2c2a10326253c19d8fc1233e05ec0bc80f30fd603aa8e1c58f079947063e4884ea37f3d3438051ad869e401c09681e50601467e19d8b9306763f048cf91ad051a0cc453351bd8a62378a8dcc4ab09962a7454d86b70d2634ce28c86e71a661c028d6c331235944f61d38f3f0e052e3e2a98aa115463d0c3a383a70a6e1f542a688470a3a44f45c751ada35a467c18691b914ce46cc54c91bb926a0e248dd8aa12362154c552873d0a621ad4551871b0a363cba8ddc93506ca0e248488aa30d2a146c3ef85ed22c221147a080ff0f7a09e40b98a5302260b9c35686b5219e2a9249ac3890956132c54e8a9b0a5e048435b8461126946e68d691b78326253a8dad091154546ce04680eaa3631cdc2a951af8a6e1ccc2a751ad86762a228d5c28d22c30db48b04785871214bc09086b703160b9c3e08784a337147c8cd51a98a6236fa8d3c6b50e363a2c37251a589561bac34c8a9aa3472a7409884a6a3431914135519f86763f041958a78a33b1f7441f519b8e7a3f9a8ccc73d0aa53d6e359871a97272a240cb8a9e86770dcc7ad8b930675464e0bf86ed0a2a0db43e388450fbd463e8b69185837e08040fb85b522e50cee19d8aa4a2c30acc3dc8f5d90961c025c9c3971eb92d9e54f8195129d0cee1b98b9306762d9c1d68393069e0d3432b8715076a1d14298839114f21ad438d88590f8245fc5338313051a458417291838b86074c0ff517f837e45b48bac707047145861b98b93075a0e4c53c853107221ad438d88590eba1f041a68f5b0dd21b94255868f22da458453350138b6e404a8b6c1bf0595458614682e7172f044c0bc4b9386663d6a5bac3731ca92d9e7ad8d3716ea0cec7ad8b6706520cbc53c916715452dd639f8aa096cf14c41c88373075a0e4c8b0916d172e2dd45b386b506261c6c42c8b930eba12ec8b8c6990dcd45b68b08373075a0e4c53c91678a62378c42b8847153e14543ef8a66a2c30dcc1d6839314f22a8c2988de310ae211c54d8373075a0d3c34985190dfa17a48afc1bf04712d4e1998fe886773d6c69b8f5b06661d0c550910d0a620e4419d871d0e3618b435686b30d6a14d45a98b4b22bb04c426584a7229f13cc7dc433ba29e18b419d514fa21a294a19dc74106762a8a8a2d11108510cee8a280eb10b61ea442b884707220dcc19d894f013a09ec12e8203047a17a4845514590ae211c1b983ad0726451454c808d0a3a21743c385310722253c53c809d0316048454e914789963ee2845c7030a322a6a19dc33b2116253a8a2c51b0bda1bf489ec69315354486199910ca1a3014400f508b84f6027412e4b658d261a545b24b8f8dfe1c042f68519171d3d6e7ad89be9fcf18347b94a0d8d2628348688eb51bc53f266f1869310ae211c7e44f5b828206447f390711f823d6c8458a9ea1870c5c35a8de30d2612fc75a508ba1161d0c1d983931fd214c41c88a79022a42843e18787031642a604d80e8a1430c341968a670d6a3cf284fc08d04793d6e7ad808d15422a7c845851d072214c484f80e701361c7442b885d108e1e1c0c58117022a2a7453c853322ca154454d8a670e822a8c849c5190fbd3d6e54c9093153e2a8429883912142427c29883910e3a215c42c885d108e1f043c390a9076a0eb43a08393154629e428d85ed022a0c5c35a8f5b0e0542a61c8830d21521d04551851b0bda1f7c3818a670672459453c81150d6a0b9a854c30d0a620e441d98e550726294c53c81150d6a062c17582491c8a3b048548fb8a143143c28f8a9b154617b484f871d10ae211c34986fca13f18943168a5301624072849ca9f21173c445525071831a253a632cbe302963192836c74320893f9e1b98fc09fa340fc1134fb58f52096a7b6c3751ca9) (ReplayFast.packedGroup 6 0x2d545448a3d0706100c13e865721222a6c2658a9d08c214bc255851f06ce1c543598f5b0e360c6c18a885710b2299c53c87a11ede1d741498379090e044c0b88105208a3e7469c82cb036242141154d398d1e34e42e186e29f3b17a479c87129a731a7483282c7000607f40f386c494a71acc8f5484f873a1cb2201ca89070641b42018aa50a62213c4228f2b0e361ab43598a9d0a664572427ca89154628f41b38d3888072a245518a3d06ce34e455186ed15120e0c422884b109e1e043fb8a530636299c1498a9b0a321a4c201817b02f203fc0988f491539100e1cd853702fe12ac2658a9d0a5e11843e48471080603fc0b88113025a48f40c5809b0875294e42887dd10961d7429b8a89154628f41b38fa9074e132c13e827315362a745508a5323da190c3568f9ca0db2a245518a3d06ce0e0c53c831520da46f455291b91f5141b65448aa306ce41b27d4ca89154628f41b391b1154209f47d44935866224d27d4c3a71f521f528b3c51f23453d6e29783831eb5411e28f91e8926b0cac4498935144936fe2f78f4097371a542f991f91e82211442587c70f7247d249ac30d16aa03a404d8a8914ce29e4146893523761e1454c8a9d16cf14748234b55a36e2a22449ca250676224c5b38b5497331d0c2a94b958a3e472a5b9c28d062602743c24b598a2a1f7a5aacb5514792d5e3b880e896ab0ccc5aa8b571542481c1da873916b20dc45334b598bc22a7c90a8aa3154a29e42959220906b081413a883496ab2d545abcd370e862a825aaca9f172a0ccc5aa8b5916ae0df41d64b59a4522e625abd2230666481c85c85e117362d646df8b7696ab0e4454f8b95244614ac1b5817f16ae2d5410285e1141a2dca5abd2230666481c2f08b569b7f0814146919296af0e44295836b02fe29e46df8a0d10ae216410287b70f821d749068b56a0e3119407e4b958a560a84199834506860dd45508aa31a6e145439c8aa50722459c3ef8a79108a3cac38d86ad0d6648ca5b3ca25172a41c45b351838a720f8435250719126460c5528a2511260cec51e9071246a0dbc1948531072234e44228f2b0e3648e435686b3153a04c491dc1df060d48d655183750e8203b2838ca7920e20cec51e836f144a14c4910d06d1bc5486e29883910d72486a5cac893144a0cec5ca8a3ca3071cec69b508b86e20cbc1d84b959a6e48d48c1873b0e8248ec42b884721162e6c1b78f071729422e3a08857108e48842f7836f211548869118b5704ee488291ed0c51e9e0c0a8f2d1e5109548ee91a83332006460c39d9239954a294c91bc62d245d48d68c1834506860d8c1ba837106660ed439d8aa30bde299c5528695072214c437f88451e561c6c6f186ad0d6629e4919ca9d246304c4182522f872214c438e522b851a0b8a910c53107220814316871d10b61ea4854825ca307460c51e837506c62a8c910884d0f4617bc07580e900ee02c48fd8a52a30728f48c185f10bde17a454c8aa30a421c4c204842901163ce28c1c33320062a7c2958a53071a09dc102922b0c5a1c7442d87a90ebe096c8c1866aa45b170c0ff522b954a48a61cb83aca44f0e5c39a83b0a44b0ca480152238666400a910c5ef0e06145454f521586de2a8a8e9c3951e4902ee3a0870f1ee6163405d861ca3971d047b944938ada124a850c51b0e05029610280a4941b1bbc35a828d20321c6a503c68708d126fe25d8a0691272834512833b1126485451e89bf20e3480c55149bf86de26fc836c8571f53211c69ccf07153526fe298839120e21c7431691ca9127289490a8a0d0cae0cec4df8a3d11262a941cb87110e7614dc551872b06de17bc35690450a1e1474381861f1536212c25f86930eba3c4c3738623061a0dc41d84b6586e23952506ca25067648545508a0d0e86154c0bf8a3d11262a943888fa9242242e485d8aa30c862a641b183710a1e1bb452985f314ce2d9426a838d040a1c147d888451a7229e2506ca250a621c5419d92150e86154c7f484ab061a41b4287851f24420c8453c90a11416283450350a1861a0e4408a8a3d15461ad41b791d321414886533810b0c4626fc5518a9b0d2a487e0808e30a0db28948369214a43b1b9c745871aa437048438f8f2d031520be39d882ea4330e4c8e652178f8e1e7c1135215937e064454f5071a0e226fa1a0c7c10681484e28e9044a423147485d520f8c5a1c62906c28d07161a5418986b505621b9417281b10b86074c0fc520b868e0d0c1a281df04d61c841815209851a0c4c15852078e7e0ed2902c32f0769480e3a092018a3e41128ffc4bf0dcd47f61ba8735225936fe2948dbea3f7081413b8228a3f317cc28d8704901b146c40651f7865607da8fac33f042e0ac28f9c645016210fa8f8c33102f547be0898170a3db12bc34986e6a3d711842578486a3d31cf48224f5b874e1f4c7958f5aa3cf14dc39751e58fee11c28f1c113090d472620891c883d307a481a51e18eb21f328efc6bd0d8217f630485fd0aed47762968f5aa3b70e1438d45e1872617828ecc3930765475e19683b4a3ab02c413451d38f7e1f043de884710b220dc38187190dd217a431285c30ced474634a91aa86770cec51251cf931a121a8e6c327075946d60df829505912e3e2948de286770cec5c78a88a34b118425786b308e2214c38d51a38a6e1ccc2a8518f86ee)) (q (ReplayFast.packedGroup 6 0x614084407f878601fc66180070daa334c36d878a878701fc66183c307ea2f121fbc185092e04da1e1c07f19860f0c3c983f7004232fc5fc8007178a168c366905a8f2715fc01b8c708d9b1d9c7c2879319a6008401b803518e230f40de82a1055e1b346674793861220842ce85c70cae1b3c6678cd70e0e0d6c1a490650c46072c11b478b999e41fc66b45a3830a010401f803d1976325c62a8497027e0bfc17a8cd30dae32e21fbc58f000d0f660c2818720650f0e03f8187030a007c0ddc1a9035607ea03fc185030e06ec03f801e839301040b3806280ff01fc65f81bb000e1614839407f97f206a46388029035606ec0e4800700fe0f9490a8cbb178a01041e180d10eca018203fc58500fd0f0e0d58c97009a16b40c28f371f8e43741eb8c5508f204fc16a9074839306140c3909c8377001c2c28bf906b60d2401b8035046e06ec1ff81c900ff01fc2eb41c9987a2f142cc85b50b6616c464b8cbb19a600fc8258c55039211e40fb816d20a20b5483a879b0fca0f620e4c18506a20d5c09b813f02da0c0a0ddc035187a2f1465f815d03762f142c283e507820fec65d916b2162332a0ddcbc5197e033e1f9822a80ff19cc66b40078392033c6638bf9078600dc6388223178a00840dd878f0f221dd418483f71986106406883f500fe001c03043f787fe142c27c84291f350f0e5e28cbf07e62f1401a8c3d197e057401b8c71102606ea067c3f70392301c0108037006a468c6418bd9188a033c1e185a30f26342c4f58c5f16523464407878b1e6e2ccc218805d07de00fc6799197194d2cce0c2814102b6414409b8ce305aa125c17a8cf320ea329a594c02113d6317c8298cf3008243024f5c03d028a01723c9c15d07e610c22d1c7671f0a3f0c2bc850b09f210a41e343c397b2033c01b8c83006a311401083c30b461d9c3b28f851f8e3f0c0db91290b060a8468c8d2f07f60ffc6798d0b0b521a9c3418d348b470f94032806102ba010468583f919e502f603480bd00fd0fde1a4835b047a0fdc5d882210a1613e4214841901ae168a1fbc185030e3e2c3c980dd13d62ff41fb834906b608f48d188ca93d71e4c0e4802101ba18cc60183eb008201847f287670aae16b47c28bf703e2468c7e18bf28c670104332857b07de167c31948cb886a03944a2482b87ea10d467748138f220c2421847938a1613e421480cf04420d241ad823d0c6310642d1c0eb12f10fde1fb82430392168c318868181ae2ec2318cbdd1762196c11082850f5a3e140dd85f7806e2ef22d1c35b06a20fdc13582430392008491891a30b4616047e1878f0f5e037433382848b4700848d18bf3190e033c32d82850f5a1ec43b98309006a30dc2d1805d000e106403f45a3830a05040ad814518ea313417a813487ef0d241ad823d2462468c906865b07ee17dc5de80cf0b461e4c63645a3a46217dc1fb8bbd019e0d241ad823d0392483432d91a3004218c47c085a303e631d434087690f5e458a340c0cf0042142c28084f90a0e1a040308431008200f40b390db189a414c63d4681819e468c010850b0a0213e428383e50d020174020803d21b631347a78131085210644f5468182b61a022d1c021177a033c1008c7f05ea313401e85a300ba0514340c035186d168e2bd865b0bb21d9c41485a28c6316642e085b518ee31fc020857b07de18ca2fbc58107ee0d241ad823d2462483432d85d9234606ec3c7882b0b4710642fb43f786920d6c11e81c9246248348d184f90a02142c283883300422fcc5d885811f861e2c79b83f717ee00fc83343f78bb2196c5f9858100423f0c7c2881d0f161dec1fb8c030b6a07cc7c08bfb17e6068c008834906ae00d42c48bef059215dc155868111962ca440985a30c62304c35e8b3287ef166c2e383e507de0fdc5fe8c01006a465c7a78f7717de2fc423c82d5214700f40a290a2a443093c05e8284a41b468c605850b09f210a420c8a3e8f27092c2d3803f050a1e4c0ed51a3a41a468c603520d843a08846414c299852093c1248caa9853142c28084f90a0e306c1258c2883930d241ad823d0a1613e40e48cc717f248c42148c71044648a20e4d22106920d6c11e920d0a1613e421481c9044248a620c92288ea70f943a941c9830a061c333923117e6087c00f85750ad215bc2b988d703920f2a918c185030e3e2a914c185030e234400f522186920d6c11e8185030e007c60381a91906087443f521587f607ea906c185030e06ac00f51f98b3e3f928d1c21f17e5067e0cf91a28c0f077c19581fe839317540fd81a9003e07242bb45fb8bf6181c2bb45e38df2178c286506d858e41b28f4c20f04dd472e30285f90aed46ee34e869f0aed46e62b685630d4d46de4a691a3832a288a7e0c1df04d9224e05783e1087908ae449822b1f812e4e28c869b0e0a3f5c5c95193814e10ea8b8cfef03b92e4e23084b108e108ae4498a2504562e4a6dfc36704fa0e0c6df515d8a7a1caa49ac36704e624d23e8c5130fa211da836c59503a109c6274846e84db09c41a7826c9f5302c4322826e9f3b014c1f14935840a08a219dc189090d08ae49a8893144a0cec1154f5b8e6e213e321884e9a731b0c9184b5583be442c1354aa18136038a54dc58b03a1100e38d8e8b151108ae201851f045647a45504a89863645c2115c4030a3e08ac8d18aa48457) (q (ReplayFast.packedGroup 6 0x142c1ad8185069214040c38f8b046e10c2126c185030e09342fb8f8b177917de1a4835b036208dc126807f000e02f401480810b0a06143bf8bb7108619b485985f7006a042408787ab866207da3bfc0290a16140421c834906b606c411b8bb100fe087400380bd005202042c28185030e177433685af2166186c2eb83ff07822f4400f88d308d62fa43838be08ee716143bf424d800e01fc05e80290102161412683e507d61dcc67b877f8cda3ef23b9c50b0a0240da126c07f01ba02f40148081049a2ff40c281870ee63e2c5f947738082001c2c2807f06b60d240d88027046e01843b287691f8e1fb412a8c0b0cda42cc2fb8eff17ed0936126877306920d6c0d88237147e0d241ad81b1046e01fc06e8185030e1dfc00f80eb10c91dfe1a4835b036208dc1e08a3c8ee701fc05e80290102001c285835b0692140427c8507246208dc86d8041004603742c2918b00c2321c3b2866d21663f1c3b942558cc21162126c24d0eca3f1c03f821d042a001c05e80290102161412a918b2462321c33690b30ee717dc77f8c6c8bef16bc0c281870356007c1e085d6886342cc21c4255843a06140c38f8b18ed093603f821d017a00a4040824d008200fc64d81f118ed093603f817780464352040cc0317aa33bc06e804107d6008c0c281871f1631fc8468254805302f403f8007030a061c01481ab003e00840bb8c0317aa03742fb8d1d0cc2163c7c5803518fe310410e8081082610c43b98d0702ba42dc3b387691f0a1ebc126828519c2090c7bb82d505ea0bdc62d8d2308fe1dfa3b9c3f9078d10c620983e5078d02066018187030a3e2c63f821d0356007c01a8c4101ba008421883f31a0e465c62d808113d510c66018187030a3e2c63f821d0356007c01a8c4101ba00842188c5b232e341c0ae90b701031d9c3b98080886300f40a284308bef02f40bb8c03030e061403f835b06923e2c11b8c7f043a2f5406e88ca82ef001c5948176886311648ca805e85570584032417787f608ac03f800700520d241ad8187030a3e2c11b843101ba0fec7a784790356007c01a802102ee2fbc1f98c011f2a414c6098bf1007a03bc0a289eb0eca1dec09381f305ba2fea0bbc5010a1610fc1fd8f4f030e06140d5801f006a3e2c1a4835707e617dc7bb81f305921eac63d8c3f19be08740ad82ab13ce04c40bb47ab86a20d5c7ca9053060917de1fd8187030a06ac00f80351f1616142e080b10f56321c10e91510bed1eae1fd8187030a06ac00f80351f1616142e086610bee087464986730bad17de4be867306920d441ab81f303be0b241d7897312e225d41878cea8863061c0c281ab003e00d47c58bb117ba17dc330821d176e0d241ab81f317920b241558b31036f19cc5f4402980fe06140c381b717622f0406b8c2317ba092c2d386611f162ef4014821d050a1eb43d58f85105a3e447e141b7886206dc5fb803f00fe03740c281871f16308c3668c0b0f2701847f79066886306dc5fb807f01ba1e4c0c2818707e630047c58c2320ee414c3668c0b17de2fc40a28c16836f01fc06e87930b66001c2c28185030e008c59983e51f1610c463683f3043a327c83b90531872314401e814513d60a0c3b38caf1f0a45cc0db83c70542182c311443180fe037459987931846008c01f843107e6343c6108f9520a601746a18c610eca16ac170911c98471e4c59480069843343c83b9053188e0514630443186b6061c285850106a218941358431087d305e01f90c920cd2cce03f80dd0f26001c1ad81850692061c7c583fb046e2ca4599803f182d2cce0c381851f162ccc60bccab18da198410e8b3b0ce632d2599c02300c21d9479b8187030a3e2c8338c87043a28f2594c66d21111e4e0c281871f1607ea3c5c18500660af40b781068eeb0d241a883ac8b4b16947f246cd804e008c5f9459d806641b21fbc0411fc616a205ec0070b3a0fdc1f2807f030a061c2c78f8b0d9a2ec45de821d005244a41f4878f179a1dd421a8bb5017a104c1e346cd87ea0fda2cec185030e3e2c1fb807f030e0fd45d88bdd177a197c10e912901ae1e3c3d79221050a2ed4121843181d602da1fbc07f0f261b3406e83f7180219a42ce43f7830a061c7c5807f0f2603743668b33165210c41fb878a886301fc3c980dd16662ca4366843118f52ca62e1850b0a0213e428390db1032455401f803b007a33dc64d8c2118b244fc17a82008f1720648aa803b1a1e10d4611443187f208aa1fbd129103245543c8803b007a0c24218814107ee318421a8c188b3b2ca49188bf30afe009c60b83091042171c2cd859d07f2302c3c584952135305e85b8061028200f41fb8bf0965306140c38f8b16512cce01191f896532fcc5fe88238082208a421c50b0a0210e2409c04d10851f9621a80e48f272ec403f800706b606141a481871f1608dc5de821d22aa2f742ee87930cde2fa23c9c58f030a061c30e86691676235c1e0801e8d9b01fc003835b030a0d240c386cd1762163c7c58237177a45545ee85dd0db62f845f487070cde186a366c07f000e06140c386e10db61b547c5878b0d9a303c6728c8b1032455401f803b1a7e32bc61682f7227d1e2e6098c8f10324554020803b1a8633f421a8c2e8d9b061c0c28f8b20fe305c649881922aa00fc2c6868320fe351c65a85dd1fe9168e1ed822a8787) (ReplayFast.packedGroup 6 0x17de014804f00a200e412180ad103233bc64d85f72199206601480390d0220646018ca3004616b48bc4819805200e434085f7219a325c33489588bef00a401c86810f360c240308065004617da40bcc0317e22fdc60983ef102d1e2e003866f00521ddc0278051001200e43408d011032008c01286cd18062fc45fb8bef07de167c7f88bfb0f162096200822a90331a0401480090eee0144003866f1a0220641f590831945141e280835106ae141c34687070e5520662cf83ef0d023f923bbc009226d18d62ee87210cde1952126c3eb07ea33ba004c02900b200240fd41db8b4e419c0ed825718390026014805903fe014c005868101ca18d400483e52386001a004c05300ae016401c87771806316c6128ca3049a00223bbc0530a16140421f8017000e17742c885b90aee014c02b8059007219a43bb8c1b18322fb42d0802300c21d941848f37104241642e38c2f0afa1a0c616477780ae016428084f90eee1d9479b804518a208ac0c4814b07f224cc2a6833301c11dde03290df0bed18d61a8802900a60d6c02c826900ae005c0038c97183a330c5fc8c550b42008c1fa917d21be332c3b283090bba16e479b882120b2334c82f8ccf0afa171c32b86550e42335a2fbc14b17e1168e2c783c68abf067c070442ba01a24c2206c185030e17da142c3e500c1046e066805e8013008c86f806900121d92051c5ab1091001e08d80a3000e301c1ad8349047203a40be4249830a061c0d58059003d04967f58fc28237331c0518c83000e301c1ad81850692061c11c817d01722f64013812500a6092400f81ab194e0a1408d843518be18c46954285807e028c6418027000e301c1ad8349047205f405c822b00c20fec1848d1910421032124c0070062301a092c007180e06140c38cf3024a329c0d580510062007a092c007180e0d6c0518349047204940bec18700620242092c0a3190602e45ec802707d6420a051c185030e3e2c0518c5f0492331a051ccc717b2028c653817d19e6049406e88171a6a10ac142822a8857052c03242858146329c0be8cf3024a3eb469585b70b5a00e43b283091e6e3f1c41081dd07ae157c16a84791a323e0c33485c70afa34ba124c17d19e604940518ca7009e3ebc613417d80ae014c5ec8039184e031462f81250146329c0038c07005e05f468c85a11fe2338c6638249104a19a43cb879b0f5e0c241428061042a009481d82bd188905f662f8c27194e0d6c1a8835707f607d4663826919c60c0412482d9169504960518ca7246200e45ec83eb07ea0fcc08d8cf31a32342c62f805320ee309c62280c5004a07d44f5812519c5028e28585011f7e48c2003c0070a1613e403b84291ffd001e5ec802301a2028c5d7817d1906168c68c83f50afe001c653803f0c6a018440c842a800f028c613807700a2001a2d1c0a3184e01dc2d18ca700a200a22d1c5a30a1613e403b842907ca3e6a2d1cbd9007e008c06880610eca3f1c115855f87f63bfc67941d9807e0182051cbd90136142c03b850101463eec01440bf806a043a051c0770146142c27c842907d60fd46798d190b1245bc0058006814701a405f803b194e028c62f802321be1d940048249198d028e653803b0236437c3b28fc71dfe33cc0ec8f3703ba0b5405141d98b4216ac68c8d3507f6431208dc3eb07ea0fcc6798d1920a6342a051c7651f8e061477f8cf300ae168c09f4009834a1ddc79b81db03b2028c2af811b00111f661f5882a8eff15ec2e340e181c21dfa318c14b182d06de3d187d881c3250c0cb8956817b0fac8c5407f80522f1405e8bb500a203841a4835b00fe08f401c868117b22ec411081b70c622ec45ec82210a1613e4214866708322d02318c67117d106de5e08bc517ba196c3d6407f978a06dc03f866117b901fe2ee80e10b5e06dc32b8585005202f45da804f177201445e08053179a005c1ad834909f201fc0fa82370c36175c1f2881717ca18c4088407f809e2ee40288bc100a62f345e482d900fe41ba318c721016a19520dbc0e1005202f45da8053179a01445e0804f17722ec45e2850106a20d5c283882d043a2ef40fa8bc906020b640db866d0c622f44252847d16f906de5e08bc506b60d445ee826b049606dc5a7482d81c200a405e8bb5009e2ee40288bc100a62f345e286810072140428387ad17ba19b43188bd1094a11f405789a88c6303843b983e50c611eb612590bf20cd18c60708029017a2ed40278bb900a22f040298bcd178a205c7d68be517ba16c4336880881c300a405e8bb500a62f340288bc10b5a013c5dc8bb1178a1a0400b8bd501c2092c5ee83e9102e2f942db86310bba417c5f0857d224518c65e28bb10d02142c1ad834909f208f45ec8429044218c2070cbb500a22f145ea81ff015e2ed40288bc10072014c5e685ad03b61e5c3d787ad17b21e547c29129177a16440278bb90016038410a81d106620af45db8143126103865da8051178200e40298bcd0b5a076c3cb87af0cd20a1205ec029017a2f3402b8bb9178a01645e0824906a2026c1ad826901c11eb61108665050902f604d80bc81c3026c34080e10312257a340c68117f203345e2468181b21a023bfd1b7132917de2b4801e886304045c9424d984a092465140bd8a160f447fe408187a2210a03fc3e50ee500a6126841300fe02f40148081000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab48f14c5f83620b2a62cc2070c52097262ac39b18a3190461f4c4d8e621aaa623c10505910ede30583b6988b0f6c21e42df85be0962620cf9d087d30fe29e872c84a70cfc12982e4816702d40594c3d899a05e261cc693097e34ca61bc3151501072e0e5900a985f1a841654c2d8d420b32614c5d51771309e2ea8bd898470e041c18ae49843177411c4c1d862a2bea108c355068e0d6c1084a19943204844ee4c1b86aa0d1c1654c198206007a609c9ff16f6045c57d4c0f852e1a3259fc5ef167d302e28d8aaa980f103c2f34c038d2647fa5eec6c117b9300628184388a1713e4285817d085108467ac821106c12ff61c1837f15f52fee0179038969b0e045a64bf98c8214f41cd91df0e5d2fde0df81fa97e73ecc8158f4a969b0dfc5a64bf1873a3df25f7c29706c12fb62b385630d9508fe11f82d097cb00c41e74be18d0e15da109c07104250ade15b83608c9f193c2bb4bdd8d7a15da5ecc1df03fd2f56106840a97a31e8c49a4bcd837e20641644bc98bda42825e2c1c704012f06312825a847f0d5411f4bbd8c7218f42bb4bb9837e08025dbc539087d2ed6104823890cb0e2c8d3428380560a0a3bfc53510c9137e2d0877e84e3137c13841c987da07225d8c36b23e92ebe2948fc8972b0fa48344b938b3e45a2416c38f2359160e293882c84af063412b424d8b0609324f5c39b1a7110c61b68430900f00944f546f186ee45b22edc6f10bb50a463788806834f069c14849738a6225ca4b3c38b12cd2e1629a90a6919714d44654b4b8a3a43ca2afc53f0abd2cce1ba92269663147c8d7476d806a44d2025c04b0ed92ca61b48f4093533b2436786d70daa3b1a2fbc5910bed155e2c9855693370dd45ca499580b23d3a4c1c037207525d67c39097046d25ce1c8871a92e3077c81a49678a5a37ca4afc53707361caa24dc5bd09360f8a469c74f0d55232e28e854a90d30d3c1a1823890cb10fc27a854a909309e47e648438e7e3dd2416c4ad1e8d09461cc82509057137426d83850d66473c38d481986aa0d148af481784d609bc03690d090270ddc78c82ca8fb30da4783477980a24082340c681087d1dce30b83b68d9b12ec5c24681a056014c21c4635873a190c39445f7805e08cc0e842eb883a108428642e985d60cf41744557806a0f3a1fbc4950d910f662c69080855f14041a8872d20fe1cba12bc19112ad093615781bc8103013c09f407f866607da034c08d0c31002600485f700fd00e630780928013001c004803907ca1dcc4218009000e142c28082570052014c034843e8073095c01c40698b66161433683dd0bad00e61fb8069010200a434083d90072005c00380090b0a2ff401180610eca3cdc89b80511936419c67b85dd0cda16bc30c824d0aed0fde3ec83d9000e00242c2916e87b3104c014868100d21f64003800906b60d441fb83d90492014c13480e513062ca461443d9805200e4340808100d200240038bfd0ee6008c03087690fda0f621fbc413005200e4340808100d2002400383fb17fa008c03087650ed23cdc3f683d90b5e44dc028804f19363164680863520f233f21ecc25519ed02063ec8009030a0204011802504ae1b345f7907703ea30045fd810f058e1b7c6074257800e00243ec8585204502060408257000e00242c285dd0cda0f64212861887b31f6412b800700120fdc02080b900c21d9c7c283d107b216140c390831fca155c3bc8425012d1de600385dd042a08cc7e18ff518d90fde0c380930c2e02421ecc5af0cda17742ba83d9049b09342ee834909f2141c390811084af00a400483d1045644dc027805100821a0403087651f8e010484183d318a211f41ff8c9e849b142c28087790ca901a612b800907fe001c0348cbb07d6002465f824d00521a045fc802323160fdc6658cd30b5e335c31ac50b0a0218d43bcc0b50875093600387d900d232ec1f58041030e093421280972012085411980b918e201843b38f85211a3f0a12bc0691976076e1f5822a80d301a41f2881300a630743ec8249192e00fc00480070ee6332c0ed82570f2e1de484c868122022fe2034c81300a630743ec8249192e00fc004800700d232fc1fe8773199645ec5fc824d22f901a64098053183a1f64124805718aa325c01f81a502a2205c3408bf900ca008c034876701ca0f841ee899b12ce21a489248178012426400348138012001c84c80288fb3002c01880288f27065c4d9478b9292040449847778b1e00c48114009801217de0189025000d11663348822878700c404b424d830e00840138c71084a08cc04b4009805200243bb80510786093422c8bf71936462c655445980521ddc02883c30012093422c804f00721a042d085f7004600945fc8bfd17e2205c6058bef10263fc42be8bfb21b2303a2fbc5a1005200e434080610eca3cdc86685f704963f9465d45f78b421a047f28cf688b300a401c86811986300c6518d1d00461e4a1e1c0290eee014400486810fb20f0c6778c031946008c84143c38eee1f64014803900161a0422c879b061201840328023004a05041e18bee88b300243bb878b0fb217dc00385dd0052013c0288039002e1a041a484f91032167c7f283d500461f8c2c78bf9102e1fb433485b70c6a044489d8458903300243bb878b0fb217dc0038029009e014464d8c5920b233f42db86351a01) (ReplayFast.packedGroup 6 0x49662ea867899a7013c0288cd2a4af0cc4706525582f605c424b84d0a4a715b42b186a0985f06a40d78c2ea4a3130c25d89d88f5706fc3d54c2f8aea15a4617524f866205ec0ff905302e1374e6e982231cc949361f18438a4970dfc1724a038986280a366c4c10d99383629f819b1c1a06440ce8964940712ec5014e0d9266065c49c415b82ba363c0ad8e0c942712ec5094e918b8619e249bc315126d05767488d8d02ba3822616c5d51f351c163828c2ca493149c2415247862e262a922c52f0242062a79ac3851e6a477280ad01523f544b642b8718a1030ca41da5015a1021e7a7bac30d0769327e5378d37193e14f41cb872b0d5641947ba8ac7145a1ab4906912d06e6296c376838d138e2a045228b43051a2eac3df4c9f94de0ed418683270666327a7d7c82d1ec22f2264fcac9193e0dd41d9837d145a2a044e38faf2029327e5168a81138e327c7d78ac712e60db434a8148a02b25cc80a8b42a3ab077c8ea52439ec21c0a920c28d175548fe2408e329827188c50c8ebe8d971b2c609516f8b8a08aa8b6c5950d45286650c916f16d9286634a916c810348d404046cb8d9628622acc0190532156291ec2f9066948e61cb90d4a46b006400a80b697c32f84286523386662cca914c331038a07da913c1130315488606c8dc2a41f02d4136520d82fe28b28ffc58d0d51478e8f191f8a0d304a483451f99522064c5164f3f9e7e3f32745ce8b0dd147d634a8864a3c734dc2aa505b8242416a7bfc0551efd41661b58219055a0a8c82c4b9f8bde2e7a8f0c3650565477e08987f8a39f17bc59451cd86d21c0a273c7b717621d42129cf2b04a6139c6f151b788ca03f41ac850c9fab16f47ea51af88c211b28d6c333240d3da63e086b51685327e1c4839117012eae102836b0ea12e7e34a86fe96870a341888c9e8553211c37f87a10ea20aa41134b3f9ed2177486e4b1b96362e7c5a285f117552c6e58d85ed167d2c6e58d8b428ee70dec3b9508d838242328d3c0f90a19468e0e1823aa32f08dc2ee85910c31462e1cd853d22d6191c397517ba1322ad28bcc6b7095e1b9a7a3c33f05163d1c12c516f8d322e8a8b6c69316d145ae29e857717ba1934397508d811e08da5b8cf6123792d865b8908d16c12dc618d831316e145a614d8302a2c70a34158510789e2441a8aac1df07323d9a8a8c4670d19335e35a8cd6a27f1bdc14e8360a27700640078092a26b006404951298d36146408091608e2f189438b4253851a094a892c3db0801448e0808ab4a23b0db45e451018382080286fc1a9035607e2868c6b521a143762b18654a1b7046482d50d985320c1286ac3730765094e37786b504a543466558ec0a19b12dc37450c98baa19fa5d3c52f174d430642b91dca17f0e548e650b78d322ad2859c6830d8d322e1cd8c8aa1631a4434b8560a14316cc2bb4d438a42182c6a1509d88c211ba84cc4af1511423618a8b5ca1033cac416507f8d0646e43634225854e0892836d06d04a141ce135832b20db0d544b84fc18c8a3f02834c29912e1419619383b49077212c18e883aa0b70e2c35c901712cd41663e788510dfd412e7b091dca077162c11d50398c8a19ea0a4c28d10ae21643db87c10eba0acc17381490dcd40de2c386a2a0670e541d75025803600440495023805e00b41644ffd9ffa335c5c04ffd8d6a1adc5d34ff18e6a1aaa7f7c3951085193e1b382268c9319243274feb8baa08027f2c6b51d69311e0058108973b14848794b91838a311a504ca09098a12fc5c84a09942a12f45044b1b8be62e7210dc21b0dfd1b2e08c8115163515c62b8856b0d951f163e2883e9fc706b40d5826a9f9340fc37f4fbf8a761cba328c1e304d9192e32586510aed3ef62e28a9e9f7715ac30d4bef8dee2fba7d9c02d005e0b3a7d7ca810d6a2b227cec5210c1643ca7c8c5d50cf93e0e3418f630d413df64c684829e9f11942864f4783a60c025e0c1d317813d0635686e298bf1a3c62f4f33813618948a54f19908a3c1a382c2c90b2a0b32114c36f045240fc3824ec986de3c1a0ebc5210c161c4a0eac1d703aa47826f9c04f0269094e1c38f2b0f7a094c3e34d19872e34626a3c5b51f01350e8798d3f806240e269cc3970e72422a69ad02b001640e21d8c73f076134ce316838f1e6620b2697c38f0c5a0972243c6b708c212bc09084869a570e341c78b249a3b16342c386749a331ce46284d0f89c61fd42384ccb8b5e332a675c64719d5342e815800b2015341e01f81dc997f06c465f41e9825a07a267ec6b50dcd1c661c3871899ef0f3c7ff8031046d33ce2dd865499df14f4396872b0c8e2f72675c64d237533961bb869f0c261c32671c1f90ce60ed2670c5fd180f301c2bb4cdf8e8a0ed266bc6b316f5334e1498300807300e411b4ccf9fae1bf2665c5b10e5d331e1ed8cc38a7210e2600c539180132fe07f82c8997716c43634c778c4a31da65ac4690a1932be1c791dc85730ae41b04cab8b6e124c36348138f820ba20e6c1cd1025329e296882c994712c47a34c9f822a0b9a64dc1d30d5a044c1854c978a720e6c3618c8699270a5407982c8991f0da43804c8b8d861cba643c6410e5d320e1b38a448e331ad4907425384a61c62245c3d1091531fe29c8994980330042524c7b8b8a1baa63bc6ad0e5d31d620786470bcd31b60db893498c3)) (q (ReplayFast.packedGroup 6 0xdc433c92710ba23f3c14b855d05913ece33c901b251643cc0188fb2a5230b2c8a182c8a51710448ab80ab06e24a2c1d6834d24fd4a361b78700a4d700640845063a0c64a3420882bb0a7e1d24305926aa0c74a34382853f0e7e13642698cc70812418a946c6790e0a14fc2ea84d8a51703ac20847058e0a18e431e86710cde104415d853f22ae02ac19890df03fe2ee41008771038a3c543a480eb012e14849475277901a28ea92eca2112ce28ca57acaf512ce2c1a8c0d275111d455e0748410985f004c00580968e1312ec51447058a7e0aec382874906f2104438480eb185e0a4c192817b2046040c8ab860b2301455e149841101d202bc075806d0a7e0aec3a4837922ae49fa92ad26d088608aa617c4110a7e0aec382874901d630bc305808b230319e47d9c5890baa0f32617c41101d202bc075853f05761c143a48379185e1eac7d991578c1a350c8c24fb38e12104407580e900da025c01691f0985f1c2420880e9015e0cc493b47ab8206455a384c53f05761c143a48379082203ac074806d185e1eac149832524fe18346a186790b9645fc378820d0e124a3a3d5c53f05761c143a48411185e03a4075806d0f561c1c306809706623eca3d5c705082203a405882bb0a7e1d2461780af01d601b433c85cb1f021eaa617c60b0a4243cc33c928d23011c1620883710e7e0cbc07580e900da02bc382817b185e3062382c371082203ac19783ad069a03a4057806d22ca474c39f853f2516102461787051f02497429c84cd0872306492a525d89a24974946c3ff0cf14a2e1b8841101d60cbc1d6834d204603a4057806d22ca474c39f80970e0a3e048e34705985e15b460c870497e714a42958527163d104661682bb082219bc945928d0a7e2fcc3a4528d881218e431e83790a424a441e08429251e006c6a1809097e74a2c20484110c7a1914338866f17e60cbc8b28f2503fe4a6c7c090fb08522ee49564d6581b603246b2528b8abe1cfc19784110ce20aec8b2928b17724a32958c05520613fce07f817088233fcc2088bf30a7e417421e4ff3a566157c7f981ff17e60dc41d6929b08793fce2088bf30a7e4ac482983fd25764ae40b88105020613449388ff2a5770cc495cc41117e64ac41fe853f09b13fce5db83e11fe54ade33c860d0e914ad627f8509087d4ace197855ea56319c421e52578a721292208cc2d24ae05ec081810502f22fcc95884110c8a157c1b8873f0bc230bc94392b30a7204bc7f9843aa56705e493b805503fd1046616925702f6040c082817917e61042958cc2d24ae05ec081810502f22fcc3388411887a015c2af83710e7e1784617841124ed4abe02b83e2a55b004c0058090a52b17042bb50638b1e3ffc1e7906325294aae01883ca980f0eb494d81fe8823007c2088bb6852f0d5414b8c069abf032c06e8d5e847f08fc1e44ce18aee083467052a98ac60f8a953c34d06860b2a948c3790c7218f429081d70b264a441e652a581ea04226a1c1a91a85072e1bb8239039608f25f9d25717e619c42af92a3a2ca1dc40ff52a1877e15da92bc32d24ad4a7e27f850908714a661b89002a50f3ddc0ff4c2d8a7e4a625f9cbf300a230b42af832d1c1a497633981fe9c1b0ddc19683ad069e457a5f9cc2d0abe2fcc196910c97e72fcc6164d43835a08e2616d287057614fc6168e0d1a861d241b89223001a49748e18678a52717a40044e0d9c1a1cfc2af515788ca455a706c53f05761d248b292928bf717042fd4c2d9c1a4a1c15d853f185a350c3a4837122ca3c9c1a68395001a48d4084925d0e0a07fc2b680511f0130b6616929d8b4619e2831c58d20c61882706c32d1c194a5601a82cea50f175433c85e905764a1c39f832d04023ffc21291651aa64a52943c5d50cf20aec29f8749250e071492b8200a5370e4c1ca8f76847f00dc11f52998aaa4a6429f855512854a6612b8930a52f1ad453f529592ba256c4a98baf12954a4e945928ca5230044947c37923761c4a946c95d12b6254c4a88945250a252a6a9c0db01aa037c6a9528b832a112c51352898a22254a65ac29519694a1e302860b079d32d61ac829719694a162f98baea50707b425142d1869a0b42938c1a924e14a062f48678a4ff408c04b527d8116007a93dc29307360c02939c5690ae618828abc29522ad4996927819709662a3a927c4b3145547ce35f90ce816f14542898aae801b003400580b685771ce4320853d24ca0aec20490a723e610e405780ab24f649cc93e87930662493c0fb81a9183149f60759264a4f7499432082bb0baa03ac2128678a4f304a40b8527782f605e4081813ea4eb065c43d526f8a2a144455c42bba4ca03a429e864124ca1ce429f80af015649bc3c980eb06621eac0d58c1902f60aec0b884d10e5e04ac1a683432046007a60cc02d183149ce92f8f768f5748a43d58096a4e306ac0fb526fa4ca19042ea867924d749ac075526d9516065c5134f1f86ee3c7a855d0ab08711e4e3c9926d14461e4e0ce8792a4db06444de526b8b1e2f92934c39b0d7a45a2933c36706d22922509c4c31425499639c855ea4c701ec5134a138966284a15dc17b02e2126426842b785760ada895c6f5052644aa930c5930d4108fe1bb8031006a08fa92fc6410a7a325c1cd83e30d821cba40cc81906621bc292ec5d10799496e1f1856d08d1) (ReplayFast.packedGroup 6 0x3aa42408e3e8ad706444e442f185e243d22adc5630ad6187201dc03b018a156a2fac03d0be9049602080270249196e2bf85c68beb009c0a78062837316044148f850bea06e437d82a10d4518666af8ded0182363a2fbc36f0bde145438145cd8cf208ec59d45958b0226ba2c8c3b5075a0dd43a244df8afe2e4a1fbc5dd21ba18621afc51f1b9d0be667686e11a510aae5f186cf0db62f9c0258bd2808f011c86542558dee1bd42df82f70d8d05de3688cd0827700fc32d80d90f5901862aa8c2d12ad011696a8061008a07bc0f881a9027616541438cdd19e24acc2df92c48277011409d85c1256504ee0bb85e904aa04ec030804503de07c466e8cf1197a210406e82aa82ef018402281ef035205dc2cb82f88557208418482aa85f34b3c143c6f90dee4a520bbc061008a07c437c86f7035233c468d85c102ed09562cc92b282ef16442bb413b80c201140f781f10df21bdc0d48bd717962f3c2e0813b0aed0186030804503e22f5c0f78bcb0dee1bcc0bb86dd0d422f8a0bbc04503e201845eb81ef179604ee2ca92d680c34b5402281f100c2331437c86f70b2e3fd468f813b0fc61fb47ff80dd0826095209dd2b30b32423a030c045256616fc03086dd0dae4b646a54061808a4acc2df81ef19ce33a2025c6f70dea05da022c0450b9a0a1c0258c9d09fe06a42cb84f70df214241af8fd5196604ec3678cb0809701145e185cd19320a1c09d8cb10afa0fbc02092b3006e2e545c980dd195a206c41085b71f8e0c24659804b00c2019462980250282462461d404589be206c79b85cd008a2f1c143813b17c61b3c36d8be717a60fdc16a82f9209a2eea1fbc6f70dea0fdc4188bcf22a62f7a26fc5cd008a2f1c14385a10df214241af84ff09ee06a42cb866902762f8c2be86cf0b8e2f9c7ea8fdc88eb0fc45e941778b7a12543624045850e01140bb83ef007e41820bbc0451e6e206c14385a10b9a1bdc379817708ea4acc2cb86f90a120d7c27f84f70352137c2be8cfb1a263f5436a8d4a82ef011479b881b0f360c2414385a10b9a04ec95984df007e15ec2be8cd119f634c41fa817707f2425c60844df87ea171c33492c0808b0a1c1fa804483b303640ec4045850e173437c85090dee0d7c27f84f70de606a42cb804509be3f5466a86cf08ea334226fd2b3007e32f426f813b19a1137e2be86cf19aa16dc5ca8ccc8277165c37b86f3057e1aa2022c03f050e16842e69067027619a406e8045057e0af46a08c490afa00942e390d303b1011601f9067008a30ac2cb85a103ba0b5437c850906be13fc27b86f5035230546a28fd519f230c40bb8065181a17dc69684df10363f1c2d6811918c6013c3cb4c318eca3f1c85285ac982b00fc83386f70de61b3c6214797807e17dc0368d2d1f16137c079882118920c24012806082770a1c02292b30b4200fc0ee85cd0dee1bcc2db8c5d21c605dc09d8c150f2e1b3c6188c4b0bee45b46084c4b8dee1bcc8b68d309863165c37c86f3057e06fc6988c11084a188260ac2870b9a00fc8168c5c827700fc0bb82d51862305433480dd00c20194012814118960af42fb800309be206c7e385ad08f20464633804f0275317695985b70b721bdc3798cff0d9e11d467d4c43a2da35023cbc66509bd11d615f916c850f4b542e681f517ae329401f8cc50dee1bd406e92dd050e347c21a8cf120de420c16a8023004a20c46028c431a4a01b4170847518b90a1e37986f50b4e092c8338661050e1e5c1cf87ed08ba14fc3a48d28a5bb142427f92b5087616e4959505585aa41522e6c1ff256617342ae52db8d66354282ad0550b59428637c86f721414b662cb86f70de61a8296bc6dd17c5339e37986cf24a6339a96ac3e50ab94b4e1a583530de61bd4968c3ad0e8d32ee37b86f519754b3e66e86dd19f54b362af91f912ad4b2e3c989c7259328b40c78a90a58f33b436b8d50a58b1b5c67f52c38d1e17a437e52c18cba32f42dc8ccca5671be437b81a90b2e15da420c8410dba34c26e7c375256526be10f8fc29347087c6e749a1934626bc2f989a0934717c42f789a2a57f16bc2dd81faa57b3cdc83a4ffb804e018208dc023023516b62d68ffa875f0dc495383ae988f005462352bb811a08ea95cc3750e194ace3a0870ea1b70a3486d52af865e3c941da83970e894a6e7e58c8ea5170dcc2f0525984fa0e9a922c3750e7e0eda394c39d0e51172e2e58678a3cb193429e8438a34b0c6c79a51938722477280cc6ef040a4064416517fa1261a6c8f251578722062a244c6b30911121e2978486984f0cac61341c9804e07228a8c389248941a6195906898171454605424d8056093214ec29d22a13f8e1ad80090bd20d2411e4b9b86de2e6a3f0c5310fc102ee28f80ba902f3f8c40b513f8a72464a603c52d234928361c58a0c90ab0ddc8bf404d809a2152201c38508050a5e3828793065a0a5a208c185227d0a5e14b873f180d0a5e15d853f0e92104414b9157016202bc92c85cb238e45947c0525997720a5a0e6c58703990a5e14b866f24b218e431e841122ae02ac07583c30a4249c49475259852e104415d853f01d21d2433892a2a157125c95750638a7242aa7e7d26b012d0a5e14b8c078e0a1e4a14bc371052e19cc6038fce8bf706ac2fd4fcf852e19cc208906308023ece84b80ea852f496433c8fb30b66))) (q (q (ReplayFast.packedGroup 6 0x1bd409285d125a1049602286f90dee49c42bb85b503ed017600080450401012e8268a4480430cb43114001845601740008cc50002017401083f119810086010804b19aa049437b86f324c104963678cd081af0fd423a4021998a0fa465e4001837201740e4804501ae04ec0bb80011cee32046428bbf18f2037402086330042445a000c0450dea04947ee8b3d03f6076440e881b1f0a3f1c4078001004e432c5e742558b3e196a0ecc66909be196c358825519fd049668d8bd719e203742c083eb024905de0dc86f90de6163c30d866f253d04ee0dc80450df21bcc09d858f212e186c32b866f02ee2efc63c8bf5017a32220bbc21d180a2ecc5ff80dd104504ee022817701ba04ec6428d1b08b233d209dc17701ba04ec0188045043e199c6408c790082445a06bc05d039201140ec80d702ee0544640821f1a3505de0228bbf043e2f6a06bc0df01ae01140dc81d90cd205dc02984350cf225f40fd85c1210602c41938f8082ef035c0dc81d9050e05dc95a86f90dee3fd42c982aa850f19a41fa80dd167625dc83d867881af035c0ec80451902346c5eb86670b0203740138fc30f1e1ebc3f68289073e3c3c209845b0a7e409a06bc1d90372142427b84290276035c68d8bd7180a199c20c80dd168225e43f2867881af076409d84f70a1210a40dc804505f22f6c5d9841901ae23442c9828703f50be633483f501ba0be206bc6690276011406b82f907ea0aaa09dc045094e04ec64244a7843e087460442f98b9a1f944bb41d98372011437c86f70de6163c30d86210bf607ea0dcc04506ba0d2c11b90971a9505de02281fa82a30fd4115405d83e6017209dc22117e901760e486f906ba0d4c37a85ad00ba16cc21a867104d2195202ec05d008a0d741a584ff06a613dc37986f503b209ac11c815102762f7c6888d2d05f20fcc33388cf0bea2cea09dc04502ee31f46508bd3027634320bbc0450cc205dc5e18bbf17b6092c10f8b2d118e17d20bbc04507e603740bb8ca9190a092c2d3803f22ee3fea0bbc1770b1242820bbc045119e238c10f824b18dd054602286f5198232646398ccd178e33242d3803f07e6009c2ec858122fa307c0298f4502a2431466a817703721b4435a8cd1121a161c85041b9834a077447b8b770f2a1abc40a41778dee1bcc191903702ed05460228c73004e00fc66084ff0a0a129c62b8cbb02a20b548b8806280bb01141ae83530096414c135805d193231cc66a8c57178e009c06d80a280bb0d641a9905306161bdc3698561195a314c5e1866101be00f4013814b00ba1d9c2c490890eda3e143398c3b195209342ec821f037232c22b0c6270ac235145f380df004e18c2313d05318c62eec06f8027182e05542c4876d186915860d1856117be037401380a28ac316ac02482e103ba1e7437a824b11c2237c5a890a10d5e15e42e885610c4e2d3a369c35906a60c2c0228c8918de3244627824b0cc20b8446f8b4f0beb1744850413b843e04ea2d6c1c90a1213fc21c83038b12445217cc0451912087c69641d98ce615343a241c9860634140e483eb17d5072617c8d29039216b417c8d2903b21be437b86f50bea35242d785890aee243423c86f70dea2f8a2fac3031a0a3eb466d45ad83e632da0ecc2f91a520c0c68281c9008a32540f98cb717d6336c2d680270fce1dbc0ec43038df21bdc17c8d290b6616242bb801107990be611583f517d50ab61f8822a8393072467682ad1976354436990dd1a990ab667686f30dea34a436e92c71f0635320e4c1c9055a34144ca83031a520be496384951a2d0c0e0e481ab055a34142c48286855b07240d586f90dee0ab469485b50b1215da156cced008a32545f5802707de15fc1818c6b0bea1d9c7c282ad03790c0e0e482ff258d072616a8ced008a32545f5802706a61bd41ac8cb706060c048628d0520ea1e543cd8f85061246340e48d4d1a2e0ab424c81bd222615fc69450dd8dee1bcc2c386a0855b011464a86f305420ab43118d4c8d8b158c36250d3872e3efa852c355068e0b22847d0611489420e37986f50e8d0216042927ca09f003c8274649a4d21922837d26d1555419e52285f11589418650d81971475413650d8191136940b6192915aa0331acc2014c078d2614646034fe78e9a1dca7f2c4f709fe15427edc7451a6d3d361c98f4c9f4f0c847c74f678a5220b278bc3951ecd3a3678b8e8d04963af27c5c7351f4d3d3619091869e230e3c80c4d4b86ba352a770cf6110193b7e28c8461020245fa74fc743240137b61b88c5c9bbf0a5c69b4dd586de3746921922e9b9f14f435246d78dae373c78686d31da9373e36786dd1dc11b5e76f8f1b0dae3c2a6afc3731e21352e02282389a8301141ae834b0471347e1b48bc884df0e741374d138576314262ac73118a933ee35a800299f31a647a44ce986f618343864ce786f63f9a66ec5c30dd532ce34a8e96993f1cd464f4ca59ec248ba137c64304dd32763068bb498cf46743754c5d864244e260ac3711829312e1bc82cc98931a4c6184c438e9a478a618c369237d30ae1b68f4d21253056149832105993036149832107260c025f1c6c525b5034e06980cd01b23752069cd9301a635625e5cf610fb126be74f8e6304463742420c3951fb520a61b990b88f5b08746ef47978a761432354cfe51bc5187629a850c8903) (ReplayFast.packedGroup 6 0x24c1a191a11101024e0dd8011003a220472a839501262292134c01b10fe09a4034861b0ae62202134c1ab035a0d0c1b9888104d202c430d456986f6233200dc87f0ad2006c468461b90e2179c45c4569803605942b4919b037515a62b482dd00d115a61bd81bb8bce223a00dc3731a86006c2b48673037515a61b98d430036183430785e9001222a41d988ad10e60e4c44491d7115a15a42ba86a3116246f440a861a90e7215c42388970a361c0c1b691d71109006e1b9887300d2006a454c1ad035e1bd41cb83608037218400d827b115115ce0d58011035a06a445283731082350411b8425201501a62b98569035a06a411b80691a85237e2678fb885bb21cc16e48dd851a416a16ec16510d6147c7dc856f0ad206ac0d484cf05b9236e84d86a490d721ac44748d5899e154a439c87311aa1bcc46cc8e3049521ce1ba83b3072e3db41c988b10aea15bc36385730caa21cc77e888891af0c3c14691e0919b18346a148c786f63272452c39511c521de43b88a5032a21ea17cc3db05f122d62648fb891370de43534877a4021d044704873910222a431688b090df1114115477d86461df22f3c5e710d721ac0c7887a902f14dc7ad45e7a4e222b440b8889062a179c44f86b7113617e628c8693095e4a6a2f3c8ad0bce22b41b4881711120dfc18a85f9022621ec0bf86ed073e21c444d87d90d260cc4422884b1862221479587bd0f720a348de87c705c60ac44588217048a21fc7a188808bf317e493a88a48bf322b426585f90a3621da2fcc4cb0662205c4448315115a22142fc828d22c203fc0b94817865649c22f3c51911351166146912886fb14a438e42dd8bae07ea125c24b065a49c216dc2db05ba116471e42dd85c20b7474042db9d320b74721424b8bce0e4c1ca82db11be0e5c47e88cd10f60df437d88b50ad215d435188d506de06ac0d48ebf1d1e24341258ca50dfd0b6e1be86fb116a179c1ca8393072e15bc2b485750d8e1a8c40b82db11ba0c4c35a8edd07523c6a16dc8170ad215d41be86fb05b61a8c45a85e70c3715d41cb83930ade1b1c0d586b51e363a341d4867121bd0b6e16d837d0df622d42f3839507260e5c2b9856f0ad215d432a86c70d46186c46d88e704ee24aa30dc5730ad21bec30d886f118e23942f78cfa90df06ac35a8e8c85b70df437d88b50bce0e4c1cb856f0ad215d436386a31d7a06ac7418017003a0b8416d8e411d2e0ccc09a437d90f60df440bc5e7072e22c21bec5e706fa0e54440437d902e1bbc0bf85e707260df443788d7240621ca46bd20311e521be44286ef0bce0e4c1be886f1a6e179c46ac3a924e121ce46c924111f521be0bf8873248221ba40bc5e70726215c40b88f311d22e3c38c88ef1d3e23c240bc5e707260df42b48575102e235442b91a891ab23ec353835e902f215c298817f102e2e3c444481791aa205c47c486f91aa0644437487391f2064443948c9851a3c4245ac8850d32226a40bc20506d6283240ac6951169179e2b48575102a1bcc79386a3102e179c37981a9191a334410e821f182234c42129272902f3c9c2b48575102a1bcc3518573102e33446a688c90e86186c46b86671a61232679385690aea205437986a3102e236437a88db1a9a000446488d50e8a145429485d50fbe437c42283271e56378c4664815902a0dd4476832d075923b640a81ad035e0dd41b084f9001217a438985690aea1a9a40ac8ed11ee24741da83711029243675f821f1cfd20562b48011003a15d40d4807f200a1a8c4868817102a25dc703821f1c2d25de4bb821f02aa36224bbc1551b3524360d48ebf121a39fa48ec8f70765243610f887e91ef06b40d788f706c223dc1d68011002e007403f8327200a04d4619886a91db00247ac88ed11ef0eac93848ed80fe0ed41b88569002200742ba81070d4622142fc8327111221ac00b801d026a21ec08a8d8102aa37f203fc1ab035201fa471c1ad035e0dcc6a1929306c105968c088a4829b05340ac816302ca35b20a6c14d1b3a055c6b8414d82c2055470c4039807205340a581551bf1053601c8d71028635f201cc15902c605346b3401b86e600440d681a9003600e46a148e181722346438887a919f14748a24877a03e225a438c88f0326218240ec74d1ee5179e2fc85e711e517e634a85f8902f232434a88d8902b21c434a8876901f043c0b845f98d3224722f3c69311d913f62fc880f0e5a13c427e8f73068e179a407c343069e3dcc27a85e68fcb2f747cb46bf8d7e137a3cac1c103ed1e3e321872e8efb077c7c74727934225e44be85ed12fd024e022835d1a9608dc33788168027004c00580928da714e41ed86a48d13048418986b707123cf232dc293064a0b32319c6ed0a321eca318c3652349189e1398fcc8beb161c3dd45d98ca640722e6c3951e4d16b6143872a8b4f1afc35d85768ac30f6c92b45058a6e1cec1cb872a89ff194c5f844df8a761c9a253c69506364a6a118c64d0c8e15da116c22d04620d8223ac5b10d1215da16ec2dd05b23a1222cce4305b638e217cd04120910aae036802d00d50a1e2db8fab1ee5069e2ee85b90aed03c607882d7034e1df409341d9825204b404241c98a7a103c323843e808f0fa4835804683731d148f14177a0961f6209dc461024b14648bf405d9ec225ca000c05d0de60724000834b06a6)) (q (ReplayFast.packedGroup 6 0x2d04482891b086e21d4447890916622d52482c875111e46c2475c4b711d522f634d8fd890eb243c490892d117a2d0448d888f086e241425b8919098a21d42989199228e247c287897e925b10dc25e822a921312f44844921968222ac44e8901111e4664457490f911e2d044968921121e46645cd490f886e12f4487488f96a22d04447892d095624844809047125d223e5d9888f0a3e42ea447c4ab17222272342c88f0d092ece5a088aa973f34743dd4b9b920224ba5a8c4ab16a2132c5cd8875031e22f25cdcb410a6622ac8218b91920222ba5a8c4ab168224344918b511202411c4924b5189562d425bbc3c9078e002c9544b55923624044944b51921a24625a7c43704552d0e0c7887c968310dc2228894967b10dc44a844511312cee26488b50aa625e628f87468fb7200c3ed490d870a23ae1de83b911d5240e3598f7d23b923ae35991dd0a5a3df2468c293064a27aa43cc7b32181218e2798560890b223c3ff84848c671d0c86a443790fa10dc28f88d0886f243421b88ae8a4b0f6c7ef8cc6886f18cc21b8531116510de292886302fe10dc44e486382fe056447546338e2a14940c7892a8a4b18cc4bc85250aa61d0c4484525915e25e4319901f0a4910de37683bd0776146434984368a4b14d4431852510f21bb4319817f077a0eec2a6850f0f961ecc44c884510ae2244481836d110e22ac43688b323a620b4441490396762f2448d48798c66154c38a892a8a4b18cc2a985250a5e153427984f5120618cc292854d09ea13cc29785310aa621e449383db2092331c76284a5016204c480949038e7625f448148639132218c22688aa92f318cc4bc855296771bb41de83bb0a3226863e58f1892ff1bb40bf83bd07761f2c3d9884510ae323c368897292f322bc4bf89790c663ee428784f5073e1d1c4d08b2d87b6331c338840093431bb40bf83bd0776246449387d90a6247024bfc9790c663ee427a84f3114225f66638721209125e63198fb90a1e1bb40bf83bd077614bc3e58845191e1a4c44e497792022272495c8910e7622ca48ec17f1206246439d88b90a62249a486c6330aa524061de88ff8d2614647ec87d891eb05fc475c8b91139236639d855291a33ee4319c4cf0c6621b245cc51911a118ce26484ab1142063c31988b91166028c44848b98a5e22e47b78859232518ce26488d9114212ac29788b9031e3dbc42c88eb0a1e18cc47f882f23262482319c17f077a0eec31988ae91d714bc0bf888f0dda22ba470c6930a3211b246cc4c911b214bc45048d98ffe12ac45c88a091a30ef41dd86ed0d2639ec27748b9877a0ee408b848488e711cc26e8476913f14f4643489b91c2287a44bc2931895223e1dd83bd0f6522261cc8b54910b014c7a2487b8a3e1c4a43bc36724b121c628a8f2f171d21ae1cc832716a91c5e1c989712476077c1aa86ad0e2e09aa433c6410c1a19ea430c53521dd004600888d085bb004416e4573802215ca155c01105551f9600887e483b300440ec41a78022069a118c0110461169e00885a6850f0044143408580220212324c0110c9101ae008806a8e230044850470b8022225a363c011251d192e00892a08c3700445f045fd802230622f3c0111fa915de00888708aeb00448c5456f8022192a1d4c01119d50d760088bbc86a700441ae40b3802202ca125c01117b906b60088bf8835700442fe41a98022472a0b2c011237504460089184820f004482f40a380221c42049c011022101fe0088576803f004400f4069809241e2015c38f1e6100762ea81fa803709cc615401791361c2a008c5e70022024c125801702ca024c125887710ce49c419588f5066223ac146830d0a3e03a48a3809b12021e1445c40178126092c4354011835a06a4008861b049624341b98239084a4092008c5e7111e06ac0d681a904960dcc11c806919c6092c1b9806906a6236441481a9042a01fc05c856f0356004400b801d0aea0c9c19686c7026a041c1d4801b1d8239c47438e171c8a366c01580a286a706a412581ad06e608e40d58353076619cc0fd45e78bce21841cf81ab035221ec0b2886b123a147c0fb833111120c34442914701d20a3444f809b0f09218643088770bcd24760d581a923ee21aa486c1ad035242b41254501840a34ba1a8c3510a021cb247ec36f101a17cc7e848fb86ee44aa47cced9232523de18d8c3091e7070c5da48f183c2483a477c6b323ba12e474548ed85fa0bec1b043d98e0e0f62474c29920e10fbe23c90a284ab0fbc12a48e78a2a1a547e587de91cb161c2c2870a91c70ca436442ed85ea0bb407e48e19462424c51448d1830a46147f144898a5a1222116c0450459233618890da89fb0e648ea44758e6213f20d7c1af08e922c61b990328f1f0e743c748ad87263e9a454c53122ad08461a782108c07180c5ea4223808a31ca0eac22320b105261898148834b06940ea48a58dda2e6a19ec33d1e8d02ee1ba80ba8ab306142ac423f8b4608fa44bcbbd19c122061ab8cb490ff0dac5cf487384fa473a438c39b22d507362c281cc856f011415b419f833e47e240ac38916851a8e1988b9086bb0e6c677421186ba08422d6c393108515ce29d82dd86ea0e5c16e456985361a3216ec7350b5a3e2a134c731076d06ee1bd8617213d006e43f801b012715a416e401b803621fc0d581ad04d2) (q (ReplayFast.packedGroup 6 0x16c4200423f878e164c11f4bbb87b630025d9c38506fe2bfa5d4c5210d8d1e3e29d878e8d0b14ec3424b9b8a2a2a525c8c51115192e262c585d680e713340394b6386d2256a5afc1851e9d1e2e3c5895296ab0cc46144939880216241e74937926e24e218fc31f248d01ce1ed807296a313342ea9124969f2e245b1869316bd2d0e279915896831a4c23842b9808a0ae259ed0c724ad1a36231868c8953431c2544b09826240b2490c12f124125fe3229154925f14442898b088c1f14fc03092cd0c1e21961cb8f7a8c1f183c29f8061259a25fc4ad8865129224b6197892c90cb24bc307895d072214ac29f92cd00c24a2c199894b171e1ad4146831310b21f0417281d3167a48b44324b3d8d32254a4bfc60f12ba25fc4a4853f259a0184197928906e61784792894b069a0d3c5c78857108e06fc37892c31e452c7e227822a92ff183c4ae853f00c24b341b985e112ef21c44a5492f8c1e250a496cf271a6e0d341a78854925732ac74a49298d3228a2493c8711461183e29f92cd00c206543078455145d249682b86fb124714fc7ed460f832a183c8d68a308c1f06544148a3306e617845108b8f10ae211c28a87df143e3c941a7844b144e183c8af49218256007a48fc693062e1aa248ec69912372e3c35a83131d6901ce039812f180111661888458922f1ad480b8b8e922b42948ba82ce922706fc7a5823b0e0e306a488c24b0c69243e01981d0921712f434c86ea920f12f434c85c518cd1d6600a83e2844b180c03f41b58f420d941c08205044a2eaa0d9c1b3036a1d62343c68721d11806309860100fd24165d486b516f9204e40988589203159c88748f7899e467a470c8e1114222ec4aa88f70a3a484c46f8743153a114c55f48f791c2228445d8955155223dc2678447153923de2268b99157d22ee54788bb12a923d618a884891d7174430348e191c22af2413d03f104d23864aa819514551f3639c884e8eb31d643e648db873a344a462d2971585230e04888ae91571914455867c91830e141c18b1e917f236c5c240ed81da42c20d2c0ed03491d6e076875a8f9b03b43e6475981da1d623aac0ed0ea922ee0c98a2a91671ab4312886a914322844e248b18b8a1ba2457d1c3169522ae45881f31e2d229e39d9212914325540c68a2a913b0e6c44cc73718a122560808e2291230cb45dc488b8986221e18e88e691071a5447b487d9e9a4ac4456486d8a364a6a417c09b108120067838f61171d1726674860d19ca1a741ae870b0b9219d23e5c8850ce90ad60d882b48ee70dec3b983c70b46164c38647c98b260f1a396c68f112d18de1cd86bd0e5d177e2318c0e86a31bd439683510686024c28685df1ee511d631b84748d0b1b0c3c7443787b6102466143bb8a7a0eea076c0ed086e229a076c0ed09762272143c721050d149638d871d0d5a189429244ef840a00aa242c11311510ef62e186e887771cac39786410e9d0ee640682731e7d03b621b88a7112a03b216ec6250162452a076c437114e0b7429486ef077a0eec45d889101da21f40bf84ef0fee238444e40ed86ea10dc45382dd0a521bbc1de83bb01da1cfc455887d02fe1f2442e81911ece2e3c4368883244a222a076c90506ea10dc45382dd0a521bbc1de83bb0f9221741dc887d032221b407686b511150ee64b9887c85bb12144508437114e0ef41dc83bb116614ec43e817f0a5622ec448839705ba1a1445787350e5622740c8886d0f9613bc3fb846d21161a6444347cb9a06125468a4685886e229c43e852b11e90b7621b88a70a1e145416e88ae890b21f444c8485100222ca242c8bb11220e5c0bf8899086e229c293882f077a0eec24281130242222c1948b33115e1bb434287cb0d5a21148c387df110d121645d8891113210dc4538527105e121437688af0e6a2ccc68a816d18d122ee21b88a7032e21f245cc53d05b9226621b88a7112b144444e482f90da20bc43e487582022402417c4370322229a21bc90f113a226421b88750a3220bc44a87411186249244ac8750a1e4112417c90f10ea143c417889d0a32145c4978911122d21d643a88951256243c3a0889d113221d421b88b9120e249425e891d117d22e644e84af1001225621b8895208a22644508553095622e4400c905100122e628e88eb120a147c2a984ab121e22e448b89150a0a1bb435686850a5e22ea45cc51d11d6241428f85530956111444e88c1125e22e446248c1921e141468c86ad12521bb4460852f0d0923ae4878899124e244c2228d19124522e629788b88d0b0ef41dc86849187242c461839111d5246629a854e92231d04909490d8b8a1b8a400c6ef077a0ee41dd852d0d66200244cc90f0a6621d448689110fe61fdc795884b113222747e987410e8624ac45788ab0a321a4c37e8659245e21f2486c90f121a12ac21b889d112a111448288ab1a32411c43e88b3115e14c445c4911921e243425585331132227447087411fa5238645783bd11c12436486890f173222aa487c8751121243680f8b3c8a9f147c3a0854e920b05fc43e4485877a0ee42424875921e21d4482901f095622cc48688a0920b2d0c80f84cb10d9240634c847290eb21d4482890122ce2452480c90510ea2d3c48884bd1201243e43a8898920b2414255901e920b25dc48249099996175a482d167115d223e0188f3890eb) (ReplayFast.packedGroup 6 0x1e943c0885106d21bec30086ed13661f747e6830d070205fc4e689b5040a47ec18a87cf00ee26ec1cd80e3013640f419e862502262ffc0c5852f1389281621589c7140a332683e89b6940b10ac6648ccb136527be66689ef1409333613c827713d1332e4e4923710b61ea44da90a90a0130ee91b8365063630ea0dbc1b70c4d33264e68cc92402272a664c733139533160df832d1e4e21a496192a690d71ab44354cc18f82492a5e5cbcb2379178e1c1817f051a178a61dcc3b10bd32f6442843e997726ec4e186930d51318e2558cdc989f0c9c7f44bf98d66271243cc4c90a4919de377846110f11046398867684cb12bc84e41e1841207841328411022123ce1bd861311e52f0642386fd0d26270a473c37719751f9635b88e68c771cc423a8c630ac618ea185c39b0e5e2f0418541a98d7a092c0d48c4e8c7718ec3f248879ec217da25ac4b5110d2efe5df8bf8922300b47e748e58fa61e9481e467788ea190c427891109e218144728676993309e45234bbf8f2632645df41e785260e6c19186f102ca1b040f38f8e913f0e6c44f4cbb837e3e2265ac59d04012efe65a8bbe996f189488348878d66221a65accb50f2523364668a20996b06441098cb5145612d47f78191146628c435988870b9a287a65ac513195a06445198a1d195e215c4238cb5143e1f7c4668a310b5a288265ac19114661acc8b286c902722884658c119062e0cb47234cad832228aa655d2b70cf932a60588645220a07c41364b8d8be22e320e2c1c504011c5e19387168ca3163c2c992b88c7f18fc3284b2795b617cc5934213842630b2652c0a9015a007a5e6c731179932860c88a328f9b14ec3e64c9d81623f02109d07d042531161ca82091f51084e1098bf9988a2702109cc9d0f262fe41094229840a09dc1144bf99a322fe264ec793042632660c88d190fa132561b78800992309dc01542139922084c4e04c91842631160c88a268427084c5df8bf9889227225dfc1910fa31124517421384263f12177c1911439084e177879304261cfc1da8843069e140c29f804b139a210c1c9873f136605fc4dd8b8f10ae32148eb89b88a071cfc1ba860d047207d433f42ef8f26084c0c8873f076a210c1c9830d144228cc5c786b5098621643ae86e714521a648eb8a1e84270bbc10987d10a050bbe5df8213842641943c942138fa21e4c10982ee8a0714fc02589cd1376272c94289c285df1f4429f804b0a4626cc4e5880d0be6211400487811e562734294838f0a72110c115922f12e618943568509198e140c6224213977e064429f8393009628cc5188529071e20342f99165108a002450f84431e560c7434a822b0a721c7438d83db0c4a1ab451486230216142478e8c4517f2040470e821305de0eac1b04bbf832232423e8cc95193226cc29589cb138627344dd8de310e21a4c25d8baf10ba26e43e886a90bd203fc1868bbe993332543c983730a7e0e4c8b283ad061a148c4d9860f0a560e344e589c31372273425d909311ce110c42286ad0a7208ac3c08f2b245e18942848893198e311400885038a06026c91384a8992b06443c98c19192328cc5108a3114524944646c529123d322e2f88ef099130dd485c4c8799ca1a741ae867a990b0e3c377924099030d3c4214c7d8d26290263cc07b14352fe629c83db17f130d6182830706aa0a6414d81e703ca06ac61a4adda15e1d12300c5ed0be227c211ec5ed0be22b720e7c1110c0208f411d820d200e073c03f4bf197e2128a639d02f222926fe1c789d08983130c26089be98df1cd491c4a99955a113c54c4bd3830a46da48bc38b122d0b0e3988bd2834f124c0d342b985860ae2455c743115531ae1bb91b48a0309dc2804875897e21d2433c73110cd12c62588ede98d30bec7bf4bb387062eca452c20904a11df61cc877c856f443410483951fc60dcc15b41d58dda07522f1c31b114916961f585a485f331142f185b705f1303e398847506f2318c0b284f30e1a18140d485a7181d319e3498a8c98c70de40b2870e98af17b48e649ef84e627ba629d2771529313e1bc869f0e19312e18a8b8f1e42189e1b3862687730da41dc4c3b8fba212261ac11104792f4e7bc86bb17a5069e81781a683c717540f14c1b9eee306c92b4c298b66128a610c6730401307e4d48ef4850700f40a2828298373ddc9414c1986e64862608c1bf183233ca2f1c3db226e178a4bad16922163042474cf8712ea08e22f1c3db0a72311447490410bc52f3e37b81ab1a8119b64908bce8cab17742d7866d0ca930661068c208c2b0dcc8ec41e3866607fa0aec2090c2a42340f1815d0165305e34c8b16856f0adc11b47978dea1e5a608c601047930262c2903a980b0d5407e900698033cac1c7871a97ff14ec6454bf9a1e2331a5fac5671ec52fc60f684a497d706fc48a4be787fa4a1a474c3db21f5174e20080310ba60f3a099c13311d12e267c081ff171207da2c5c1ff03ee162c88a4be383f64afc7c04be18fbe2c5a09ad051002644d409a415f80a207fa0aec41100fd056e0ad815d02ce057c6b54bdf8ac644c20a9cd8f02a635ea5eec5150a2628422f1c5e30ca914262848cc700012f5680388ec97a711d42d3807f0c76137a5e7c4cd0ac11afe32686be979b14ec4274bc78a723de4320849521dd2f0e8288098977f0ddc5e64bbd8b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc55a8365023a467484c41cf839e29bc19281e6839f296c13c837b0de60d9418d811d0faa1f5c3fa875d0bd6193455a847f039e2af223fc5170d3212bc67c86eb01fe170c1958cb908fe05c22f5c53d07362ffc3978abd08e31ab48bd407980f22b12103c31b10ed01e683e8ac900f228b208ec31b109101e607880791502296c84790670a7a09f41b38383062a21243e987d50f021e943d091fb088a01dc54f80e3013640f48a88625157a0f6c2668cc71e3a10047ef85890b4d01e61c1908f20ce296c03c8077126a1e843ea8877061a0c6c5378379052649fc0c3806f225501e61028383023a29bc18d807918da21da08ec27d11a20de41498325157a2ad42978517095e118410387a1023a32fc327420787061e0c071809b015602bc0c591ef020b040c082801e823b1e843fa864f18be11c203cc07900fa14f4102827d11460e6c1c1831b10ee1f4c3ea87d70f021e9410387a10eba193c0d880e30656026c81e82590c4a18ac0e98bff0e5e07f455e86ad0b8614bc372818b01da0474024875a8bbf0cac83645db8c8e0ea411885a70bbd082e10591c88533103c41941cf8d8604c419589eb060e0a640f281110d860e6c1bd832b12ea27ac0f2829b039d10161988e9a840f101431485eb040e176a0f3c1e70526083442a447f825204b48808bd503fd08fe375847f0dc903c64e380f101fa270411f8229173213241158447126108a64e08229089a24c2300c27b005508fe11f89c0894b14b435991eb1ee23c1a11fc23f0d52129437d87430c6622ac72a83710c0118ce11f8b9909561aa425288a10e2e18cc7f48393061a14b465d471793ce0e444df46a9847e411c4e5423f847e2702346c69506da23e2279c9b3024226ea11fc229240623842799203047e411428788e1139a270c4e585050d2617b435686fd10961d747ba91ec847f2384114823f09e714b44e185170d66272c2f686930dfa211479587fd232632bc4b391eb13a2274c0898716847f1cec4e642299f4624fa07ec0f1138e08a407e84a50e8614cc8218553076a0c34255823f13ae284450785310d261aa462789fc847f08fc3a185530a66410c2a8863307260d345ba84f501d6475c311810b200204448388499092e1a34661835d038617445f1423f8e8614cc82189cb23ae26cc11f88451e5646f462789ba81fb20c44e380f10452480c07e89e1138103f63a19001208a13cc319834d072603ac09c811101fa475c08549e18e86475c300c601139520c60788229094b34644e6422984522722242c51f0e821542114c9c1045227cc07889c7240641f441885ed13c227e491b885d0f0e21bc38a853309920f6c45a82f909e6026c24284a4906320c44db851b136648dc5e0885690631c542998a17088a282c26483db168222d45e8869909e6124c4fd84a322ca20c25e8c3db203622d25dbc36f13692d06299847907ca13241ed88b5203613cc817849307ee41245f886a110623a2482a8eee93e703c44e38229138241f44e492031682272c4f985ed0e2a20f45fc80029683480c38a83f713e7272c4d98715138a27cc8b281390d9226ec09086b91cb2198472149f38a62146c5028faf13e61a5447c4a0586da26e24f4cf2d22a1279e27189b48c0326cc1c889c5209608fa114c0f1138e08a46af89cc8453271c07889c113ce273439d92030d5642144e18693136e146c4e489b50c0208a24f3d203139527562308b40934311844d040f181e226f2271cee123b903c6078842a847f146c40687df13cd05de1c2817681e303c44e0420389563ee2078c9c7040603c433a89cd070a466c4e5851b13861a4c3ec884510963cac3fb91dd138a08fc255846d08e6138c07f8de30e3a26ec31281331126276a11fc675139a466c4e5838513861f644228f2b23ba2714425875d0fee1a4c11f83a52002275411584bd0dce11cc35a80ff137604cc4edc11101d508fe4ea822b097a3a9c11f862293ab0f6c3d1c5d301d519d639b90bb236219047bc9107203619f40578f9481e3080c07889c6867b17cc33a880c81e3332419e9047139a499c07889ca8ceb2f4442640f18dde0e044d989b502fe14c42f9820504e60ee44068b29108a21343c08f2b0f4a1f1c3d1919323b624d4357807701ce026c4548259009203c219ed0470e6e42ec8d888990c823de4883839b203602bc24a8f950ae22fb431086748407271c101833c90a7124c2344265a3ba214c1324203840610aa4bed1930d6612dc42c875d1219080e4e4820313790c2e45a84c909e613d44be8552859712bc8d742038596270410186fb0e8e0da45e488451e5617b428d904509ea0c2c4f1838523ba276c59d886e86170da41c189cd23ba374491b89c50c4a26dc0588bb6840714dc1b48bc910a21f7442287a50bda146c37d8f43136e09e41c0884911060c3418a89bb20020024075811113720a641bb88fb037e1bc45dc8c93040617d418542cb937a272c4e0916719920dec28f8fb909560b2c34789b3139a48dc42b84450fea08ac59d89c3138a145c8d742cb9f7212ac4d989cd0a6248dc42c84451ede08ac59d89c317f227142438403137626e40df829306460b2a0dbc1b723f50cf621589c1140a332419e89c90a361bec300862d199627a46ea89d4999718b437d86010a360da46e889b2867b27bc4e489bd0a36315c42687a3108a) (ReplayFast.packedGroup 6 0x17fc01b85db0b4e137c397870705a1179e04d84718a7614843798409214e1a945af81c907c2021421490f90462169c23185070f2d0a6e1c1839f00f22af4297829b1502048461b86b710ee1f4c3fe91eb15690a6e2e5839f259611c4537837905261a8c192839b0536334c055801f020a49e2238ca5b07362af41c1827d19060e7c08e87d30fae1e943ae85e7207a189429e84710e5d179e965809b05370cac07181d90bce0a6a2d8c5b103fd172e29e80b10b95179e204853d08760724195853d08120d241a2839b0a420c041828995077e179a308c3e500bd15d62ff86110495156604290f2853714f4204839b0a421bcc853843b050e1564183830500b20a6c04290f90ae918163088ba88b97194c8534579873e4b22208c141259506de1b381b6854f01e4106824501e229bc516860d054e321c6744403890e3e948a842a78e622b241538a81186e1ad44b988590eba1834201868f0d3e1a74372835d1d21100e3068818856b133459642a785260c9430686f10d3e1a74385835d0b9509161068079054e0a845b08867145a05fc5a683651502296c564828d04a61ad429887d323b628341d38859048a3302153c079041a03c45168a5b054e18348648772854f1cc4564853106360d941bd860d06560a9c098817902e212ac07f8ab50d32100c23986ad0ff630d43b082b510d10a9e3988ac9157a1acc65788590eba45ea106c0f100f2083415384110af117f60b8849902f515e65168a810af229bc1bc8c370d6a25cc42c87c10eba0cc42fe828b077117f61bf82e72496044c0e983bd82f207fc25583bc8af3313456444118822291223ac4750c6a213c278809288230a845b08411150228b427dc6b5070a0d940bf853112e6283442b885f0f6e1f741d390b71761104651682a116c209be5408ac9051a2f3439884750c6a2af4427878509e2026c137863f068e024a153c0f100f20a9c10641d18656077c30381f70ba2030c0e842a7854e28b4298841114de2ad42458abd0d66464c23084af10b23dbc24180b10c8a44ca245c325052604c44b84411854e0a842088abd02620cac0ef860702e207dc2e8890e88230c6c51686b3232621643ae8c270c0e2a7c2e190cc854f1044564420d94b601e41538a45150208345648c370d6a189c3e98f2b12e628b221ec32505260ee607580e9015649fa153ca2d01e201e410682a701e22b241dc8a6e87ef02ac08243b9956a0c9429883f7157a04c419283b887ef32bc35988591ede47ac08983b982e203ac0749001015617f2153ca45054e2b221d1c53107020c6c31387d30fae3cac3ae871d0c4a079c54f8ab51216170c33e42a78a621bbc102827306ca05fc1c0831b0c4e3cd43e987d50fae2af479587c70f421fd43ae81310e3a18940f38a9f156a12f428b890b0d3211dc2e182a72502089a1a8c7310a7a3de427d9107087a16f41a8430f86ce0814540830f07462af43988c5106860b0e398864105863474302870c874705fc14681210d6e14bc34487850f7e1f0c04d86410ea2200c21e84eb091508365168a5b18aa08345378a45038e2a0461b8ab5157a189c3ed8486838f1cc40e3420d98aa2d34641817f0e62423c5408273040a0c3c1468fcd0fa633643e341c78d7e303a0d4c4750e6218ec09e86c1035101e68378a9120fa071c59081c700f21c541dc874b164617b4572871504f208341fb8eb6838f01e41dc80f10af22b140e38ac70a36315c4228f2b12e6073c35a8a80838f1c543a5861f163614c475b827d074a0e8c0e38b4506560cc428d8dd1166a2cbc32f91f48af301e41dc8579158918ce057801e8af314c45638a5b06d23eba1dcc3b9152110161ed84cd0f450ee603c80f120fa2b141dc837b0af21c543a68ae50e2a09e410684050656434457d44059d360c6c2028aee8af3296c91b885f0fba15e2314c62d0a6217ae854802a8af3296c13c87150e9a08342bc830d066221241b28a6e8af33a6c18d8a6f080b30448e343b9945a2b142988c8314b6423c83382790c5a0814130d015005601dc550420d8c5a09e475d407980f22a420e6c201080a07da0dec20d18e901e60788079037a073456285ed158d07360e68ac8839f077c83488a5065617aa0e6cac51e8607340e7874f1d6e09e457241cf8e9e2b9413c8b230a360da40e78b4d183a44f20e7c32b15ca2c8c1c08353165216145dc8aee839b2b1c0e6827914b507361c1851b06d244f41868bc910a21f743a78a5b165229bc5dc81cd11ea0d4c54041bd80f2187c58d81bd175a1d2c5a3827d1d6d06f60de8ac4838f0e9476d41bd80f2234c03c8b1b0c3e03c43a78d3d1a7606f45a6826116c2073c0e38b2b10e62d6a130c331186e3b6a0e7cb6d165e2d841dc8b48838f0d9413c8fcd0faa211c5e48b4524822dfa0decdc101720cac76d831b1db60e941a98579039e071c73e8027037a1e44184844500c9073e5b68b2f1692081422288fd00ca009c1304079958a01e40e78ac88bd702b40548795003d073e7a181ce880b16d48008f8083cf13345dd41cf81e2073c540831514b609e40f38a6f06f60cc42028beb1226020c80085fc83cf2a0452d8365023a1f4c3ea87d70f7a1edc3ae8ab5145a1a2455e83150d32235c07f81e702e611fe095812f13b5079e25584cd1f7a1baa0e7c39b14b614f40e78fb106a61cac55e8ce50d5a)) (q (ReplayFast.packedGroup 6 0x1ce484045db804a11ba1e0c3c1003d137e7e284df0bb6377c492460d8e0a0ed22ffc53f255d179e266817a89bf3f142ed8a5f04da28741b884df2432293a26fc32f166629845c788591ede06544a38a5d14ae121c224844f14b2295411585210f56137c26680af015604140bd45db943a065c52845a784fa27922c5ca3504fa29721dbc379076d15e63648f028a0718b41028c90853f1a2c14f44fb9a8e07da278ca9308922a2a276c6b7132111d625d8a8c88230c5c67e43cb92b2256c4a288871ecd01f67a8861700fa4aea188c31506210e8e1398c9886a3021407143118d6e17e2154c68f08d90a9635c8967131a160a151ca4b12ce28e214ac2b1056606c407f820118c605ea148c1df1a6e488c1a38333072a078c2c5826a844f0a341c38bab22810786146836b0faa07843db916284371a243e2917883c31bb43e987d50f8e211c10d41d7920211a20eac36d0dda0aa20d2c12921b1029610285ef0dda069415181d5014906963769217054a3f241134183801e002c09f40fd9b3e055470d4079806a0f2a025c18301fa475c07e8183009601e40a0810986f606fc1968913122a02240d28295021106961968855069e3c9a0c1c0fd0306012c1bd88f301624074420856f03c203aa0c1c0fd0522060c537873f009633a403c8141105241fc08581a500f2012c564912315021ad41888e1e830729bc14880790306075c5644183958a296c516862d03050a4602580fd06f648620ebc04b18de03f62088079809601e4306829100f203f48d681d6868318343d58111015e0f8444990fb0c7218f436341d7809601e430681d71952231a187c3650d6a458c3da91da854f04b415342b582523cea153c1290221075e54882a720dd01f615f859080f3012c0b2804b06f601e407e9223009601e407e80eb00fa3dec43481c3069e012c1bd8cf680fb012c1bd85e104660ccc0e6407980fa1c540258fe700f101f603e81d700960ad41878b8b0e7e0ed4188cc810a050c3e433804a856b01e48fe8ac8852302345ce41d780960594025839f00f22b245558731054e339c278884e82cb023430b8b9c80fb1484025808d0c2e43ca025c16500fa4914548807d02ca4914025837904d22b2496581d70d3a1a7c14882b515790a46025837902ca01f455a838503ae1a3c35984af23ba0a4442c882b0eba044c37386e3061a170c65a8170856b1eac7ce835d11260212148c4af08c24774137c8570fea11b2136c73f24090596025807d02ca1cfc8eb416582ca2a42106c40301360832129c4750b7e09b2106c64106a1074623084af0905059696581410419012e0258165235a01f20b2c165211d06d605491e882cb012c03e91ad14de2a440da816516c22a0451684fb159106d60da816500fa1c545b08a2d04de296a0dac16500fa2a445fe830f145905965378165009601f40e88a5a82cb0594129804b00fa2b2454882730c622af409883a314590596129804b00fa059456481b5152109165af8084836b483413986ef06d62ad418d8f350d3210247ce8627157a0ad403b87d5153e06d43fa84bd08e50596121814102c90836106906e82cb41bc1228a908097012c148807d259649141ba873f19122b24537838b0dde03c41b58e550d6a296c102816514590a46540807d0b5a4b2a129cc5500f90596146817f0682205203ecac502ca094c1ba922300f9094e03e816506662ccc5648a4514b609dc10286291459060604d840280fb01f40b285cd0096059403e832d1666060456489c715020c5c35a8a5b04ee18b44958e9880fb41f403e804a834b0c442bc407d82ca01f48fe8a6f030214843798409034a14e45af85b0834b483456481a502721b2c3648cd71c8609dc330818315c906961b589dd13ee27fc29888c880fb41f403e4183872248bc5408f6910b106060b2814986ea486203ec5db138e05942d38ad915de2b945858b251a5618b42f8820506d60dd490c8afb06220a3438c86b504a6215c42c885b02921e7c64287c10d221a5c8fd84ed0302060c172807d052206922d3c9c70bb605941ba92190b4e2cbc5958b47166a1c6435a88590f8220522d3c16506ea48640bf85db14b629bc56485a71501176e64f816484c3081413b826082cb059454840a584ee02922d8c0eb200202122d3cc85225915e618e8b5c8ab30ce43b144e59f6a216a0b2cac502ca0e7c84741658af20592245c37910390b7620484e485a312dc458429b87361e943fe825b03a649ec6308f8e82cb059451641eb8d5a2c220b2c39f00f209f4641838305360b449658ac90a6205940f5885f0fba0e9c16e848b186d0b761c1820714dd07ae16e871c82cb2b2413e8c83157a15641bc8ac90a420e7c3a68f730e1e3cd42ff8165061a30dc0f585b10ef9156655e827d0c6229ba29dc531174d0b4614d839f00f2148413e86f305a22b2452d85310c5a0814015809b081214e4272cb5f09bf14e48a586a5034e0f842ac42d1853609f45648abd14b614c43168205105a00ac42c81891ede294c55a429b873e01e4641829b0b96296c26f82d114dd137e2f38205070609f426f8a81051a0e7c965838302fe23d43e987d70f021e943e3875d04ba096427286250316044c17081e7156a08ac25e8a8889bf09f45ff862511ca0472168c3790a761484379840908e22d7c05580af010a007c87990f9006a) (ReplayFast.packedGroup 6 0x4b2c0d48857108e1c0c2fb85e920722a4a0d4d1bd232625cc53b81eb151d0606150857302120cbc3068922821304241528197151a042415281ab032e06040d4820d14ed06060c084df021214fc152908f035611840cb84b30abe4b2c1bc8a93089249b40da8a77064a07243f9829b0aea094a14dc52105521c4a129c39b064a06942d841c9873609dc102838d0a561ff414d86250a7a102439784390d5a0f4492441b58a4213cc152855f06f2100c04d853d08121a94071843f039244bc1d485b9050e08c4363870f0a0e1c8c5f7418182120a940d5819706f206d40d48a770302094a0dac109054a065c2af8a930892172c93641ab854a065c2af853f25960a840d58a8f06620e7432990cf036a23c408285fc854b0a845998735065e3db403e427182420a92084c109032e2a5c1c8853f259614ac0bf8475151a19f433b919310ae21643fa8f6f090e294c53b8113064a05c407f82708cfb065c15081ab20fa157a084c2a1021215ce2e6807c821319f434b91d309be0814136852b02122aec2b98ab682131a5c8e984df04da1a4433e83790d3a32bc42c885b1ede1ea408484870d3f48645414109840a0e3429582770c5a00ac0c4825b0b06074c35686b9115a042234ec379243203a40c08a868d2f1a440ca895d232621647b78953090e45944a5469185421734039467d832226d41bc82a1065e292c80184df00e632bc42c8f6f1482121c335d2191471094654a85f7152507a652489d5148102a6198829303be41a40f49229003e02a410782508cab02c432a42538c861cc412987288a4b0e44292465f8976290232ac653220d18fe3498a7c8c0b31e49318ad28bff14fc46d88d28bf717ec33c457981d203ac056808489e7158c2b2860489030fac771444188f21b24500853f09a6284c781410994fa294c543407d80e618d423c85ff08821e4c03e8109139a1acc240916502721b2427982971cb912063c983710a7e1d1462e8578821317fc4d9407d8bfe11043c984790a7e04244e684b30d66120429f80610f2601f44e14579939a464c42e87870a7e01844dd90a922a101f64e489cd2326216c3d488591ede149c29f848714a626ec0c48449072614044e0807d136904262ff84410f2611e429f89e309661acc08484818e7e459426985788213277c3c983712432149c4f1838f23ba21647b789d914a6044c35984b308c2120c23c853f09a601843c986c91e0604244e78277090117fe220879306e248640c8879308f204e43648a3314421acc65844418f260e5c793879285f314544e5411b8dea14f42204073823601cc17c8ddf0bd728ac0c889c485f301cc08d8635145606442f589c51e4a2afc1cb8ac31ece215c423892d05f2331456045eb945606444e285ff145606440ca8955138a0cbc2958b3314862afc56182050ae709dc225c62d0bd50f2e3358c770dc501ce08d80730796104c6ef8212859f0b3c51944058896250a1e5c3cb0826084c221840504550f2e3e88195089225621abc5d508010b3e50d8a31145232545104073823618d4039863f1bbe0654857835712a20cbc1678a9886af248c1ab81950c1e25642b983cb12b918fe039811b0c6a30b40c88213215e273431f924522ca272c4dd89c3175e20042f48e0d176d18fe0c890af139a15ac91b885b0f522c7c109856b03222734369809b0a0246cc82645579506113c53c41bb84ea40f2039c11b0c6a06ec039863f144d0b3e2f384cd0aae0b3a31fcddf0a7e42bc7ed835786e20cbc379835680e7289c31f8d3900e608ac228c451128501ce29c860f00e61b4c312809b1466250c50d852904ea13ba31fc32f0a7e415c66f8a2f0ae7148458f860f099a1b4c21b83db1a6a43cc32a8400891f13342b9435788121eac29082dd015e02ac00f8105006e05c40bd82c906ae123a2b9c5e701d603a4155c2ab02f110f603b81c68377046c31a81bb24a2084c9228a3106e242e45199165136614a4514891f14410b6e3b882da837730b40dd9165146226cc51084c3145242bc6468a328377084c29f85210ae628bc21e904d03760d3c03e443d840a28cc294821304ee18b4015809b05b9071e1028277104e17da08dc11b0356065c51541ab951e046e0d581970c7e197c54684bb24aa084c0a083e5099a0f6c14b8ee50cfa36d402083d31fc2046a0d5ca230c7e197c31a81c706d20e04109853f24da28a43ec88451e5610f484781ab146620041be844314421894115813103cd10f69668341a10a0cf20d5c2bb0c823de435f867b0d7606aa0e3ca3104260de40e3855f146610f41a080ea887b084c8308c4b087a288233ec3db099a10046f085cf17c918fe33e8197151e18d433e838d0cbe14fc0cb855f25961eac1db8b9b152a46cc546863f20c21a4c94688451e561a4434b8a968d231a441dbc297076d19f633e8a2a84d30de4134467d8a7e157c33e92ca8d2f0df43128893010a03aa348c2bb0c823de45e38b9f1e011a2e2888a2885f3145456042cf85f202bc0558fff020a0b3a32fc55f0d16065c515868b032e197c517468b95262a3c32fc53f0cbe1e4c33ec7ab0b610fde05783f68cbf112483741cd866206fc0e6464f8c5a13ba31fca030d9a1eac1e0c6d3015e02ac1e044718a222ada16ec5390de6148423882dc8c7718ec13c827315b518ee581827715a118d626f8a4c8c53))) (q (q (ReplayFast.packedGroup 6 0x21343f4884b0f7221142f9836f0dda0e2414692090f8e086420d426da24e19e210dc6990626086a12ec5f3171909460988f3a820702c42ef40ed917a2032024c69b21263f5c23b402b8abe040c076802b00922a2c2898a2302fe017c5328a3b06d60a1c1288a9518a61bb434a884510961fdc0588a51071a08143e3828d14ee325c13682cb15190946015810301da288c51d805f14ca0a1c39880b118a229441a1839b058629dc090826c820700ac54b802b14760a1c0588a51040a03b40558049144614ac0bf805f14ca0dac5068a7701d60cac04b802f0402175492a40ed805613c4024c02b144614ac0bf805f14ca28ec1b582870136012405780b114a20e3410280ed0a7a190487782a517362a5437687df108a1e043e3818b05160a340898a7724be0cac1cd86370baa17ec18040ed805628ec14380b114a20814511852b02fe017c54b80eb14ca28ec1b58983141a29dc19581d9020605c2024c02b172200ac143809b144614ac0588a5114762a4c13b82051a662a5c1c6888d00be29942a2844f045609443c187a71072062c12c903d18b2044c0e980490c4a18ac32e843704da454453b81dd06561e7418380ed1e81094629e86f50fea211c128852103ce09b454681c98d3246ba090c17f024207220f3c40916be0f020d4d0690af100ae2af819705520a64497805f143e286c143809b005602c450e838104e6081418d88830c4e28c43e987310f4a09743128f9124a900ae14c805f143e286c143809b035228cc1578a1d04e608140158625189618c4510826d0262079c92a42af81620a1a154c2990fa2289a14cc2990abd0a6e542909314f90a660cb829903520a6c5194299853214fc8478367032e017c134828701360c6c0588a1d070209cc7e687d30faa1e94423903d16b2189451882a58c161cc433d429b853214fc8478367032e017c1348287013602bc20480b1143a09cc102802b0c4a0c6c3188fcd04da1f5429c8509108e226c29082451f390a6629f908f032e28bc02f8269050e026c0588a1d0e12065c1c0827d06ce0c6c08e87d30fae1e943ae903d0cba24a4375428781d2157a113c6890f8a089a134c26914c909fe087818521cd09b65158197151d09a60cb8a1e84b72564224895084a709fc327422786261adc16841c9870e0a34293831309661adc11382e709d617920dbc313051a245a091c4b3024505ae35986b7150d04ee4bb895a82470c4c3f2411f95862b3c543869b06261adc0e44109895a04ea081c32b1e7641dc10040e38746162a02fc05f01c6144434581911385038e02f80e3020649bc1528b908207017c288810281c7038c02f851102060a8403984df00be150c28884dd09b649bc3458b9114822aec1368205195e11c4359885904ee18b47b7833b0055040e0cb8a2881c7017c8e985111452065c5c8405f80be06043c9405f80be038c1cd8d13021228bc58f8181021214fc0718a2f089249b402f81030e9e0d4c2b385630aca192a081c2a1080601cc08481810552038c517844924da017c23c84f30a420de429e825304960a1c35e85751e3a0a641fc846901ea47c2071c05f02120604150840300e6038c29f908f1442040c08f82691462048c514411f8206017c150840300e611e408f82bb0c823de42b88bed0c4219ea08fc10300be0aa419883791a260d341dc4103821206041508403145e017c0398479089249b4198811f02f205ec081813f00ae013c6e7411f8212060429f908f0542100c26f807301c628845178a29024628c4293844924da18ec08f805e82471adc34981c9062a288a08fc52106f2118435b86f508f214f42048881023e044c0b591eb059a1ffc1d490eb0fea0abc14d411f881214f4279852106f205c43b684390d4a0a1c16d405f823e0c9408482a1080601cc51984df00be0e3c65788591ede1acc23c853f145213442c1811302ea03fc132411f8302100c0848a211466137c29f908f1896288a02fc109030228cc150840300e6038c02f832514520a8420184df00e632bc42c8f6f10ae1fd4359818101c611842c1811302e203fc23740e388f2499202fc2a1080601cc29381090302497407188591ede215c5198a210d720aa41f286ef08f2137c29f908f017205043648a2908c2160c091811f00be0b3c1db926c80bf1fd43d082971b86353c2ed87b300be101c20a84170ece24d445b875481c704240c082a1080601cc92e885b0f5221647b78857108e28cc51086b909be0e3c29f908f040a0aa4517863b0c5a14042fb844904b6026c518926d01c6148403b8a290916160c2f482d9036e288a201d07d055306042af420d9026259a0f5c6b50dd106060c082a10ae506066ef8925021206041368a30830342bc08481eb0542474c03982a9041a0602154c479249d08361b89219021228bc15091d309be09dc0398205065e04242938141089611e436480b90a7e2bfc35b8ea91b3213445f383e51d42019402087651f8e0f5477f90010b323e0474241eb821228c40f59245080a289a0f5c109036b28bc22a8942835314a45194181943604260d48181021214fc0da908e83933f2c94641b5832e2a541b782a10bfe01cc54684b30d263c1c2308fd88357076407541a9854215cc82b81818302065c54b853f211e042454a836f05421d240d4807318ce23e20d4c53f211e065c0848a9506de) (ReplayFast.packedGroup 6 0x12409d8049036a291c12d802b0a22012432f8a490d320db4849884b0892113c3dc87f70eba28fc51e83330522123c0758a39148607647f981e884b701240da802b06ea096c01580490cbe1a6448d866a84b701240159233149506d602f8a36827706544a24109943601260848a29032a01244a98109855e06d412d813b009204241548287032a1a6c266805f0c4600ac3848f010e720b3c1948294850f012412d8286821304ec15784cd04b6017c31181b5009200ac14381090d36424c4228f2b128614ac25d8f010e7214944ae42af84b60124470805f0c4606d4157828705521a6c06d80df1b2d0abe288802b00be042414389430d1a34644ae41b5836a065412d805f0c4606d4024805f02120dac0bf802b04320a1c34d909310961ee43ae8333055e0aec4a38277071a029474b42bb86661aac911920b0522252a157c53f19bd06d602481b484b700ac8d6825a8553017c0844295826205e212dc04904321154024821900920a5409d852b00560dd419992231666251c12d895d040a09dc91b8d3310b2026c0c48f6f0da6294c4aa42958092250a09dc22b027601240ca845082770a54024813b05510aae1c982aa827700ac02f89431292256c5ac88451a323cac4ae813b072247744b983290726255435682ab82620c141a285e08553253c2278958852b00ac14a92450e7e19441e3429580922c7c10c4287946206544ad4219945e06544ac412d825a374c11089a2825b39d43d68ea48213287c0ca8948809300ac02484ab01d203ac1998108825303ac0748109855605ea024c04900563464094836f005601241cb810906660eb41a289eb025a1a545ac884b0f721d74148848f0aad04b6084802b0666017c24782a8825300ac0248d19005604240948333091e04b20f3c699157104b658f8aca809300ac094810924de0ccc0f3812d02620e4c90c8171068a03fc18286ad04320a1c5ac88451e5625cc0248aba850f2b3c55c89730d32215c3fa8472843300ac199812d072604240989219068a0c14356836303ce04a4143412d825200ac0f38219025a0dac199926f0d2a1c04422884b0f021ee43ae80e901360a4453e8a871152044c0b880ff00910a46189828d05290866094821883cf00ac199812903ce042402f82cf02620e4c90c8291068a0c14356889b14662874422852918010a1e02f8a7304df29ac53a805d1e0d086602f8a7306de29ac53a880114c5079e0948923005504b65678ab9123a2a12094c02b235a00ac919802b06ea04a4096802b159a2adc34c891b0d3d04b62248109025a04a401583750432079c137921914f909be1b5852b02fe0a34788922314ad079e015837524321a6448d86f303ce29ea10cc10900560ccc247844f154904a6084805f14e211243798a690a42113c0948a66825b00ac919802b06ea042402f812d24320864519826f08922c52137c6991236288210cc10900be04b451486f304322bdc57e81e78a42113c29c81e70455086634c891b146504b63798af108922bac290844f15d204a629c81e6821300ac1378d19021104865608ab904362a12084c05f005604a41378109024204b42898413050e1a5407480eb013601b404b802d04322acc3468aba8433203442587f7108a1e04076827f04322b0c53f88a9065247ba143c51315822ae456786992326215c3fa82ca824300ac13781290212017c289812d14620a1c0908b10850f28ac230828684ff1a4c165426f8252042402f826f055e112413f42af88922ada13fc513159603b42308abe825300ac8d6802b0212017c094826f04fe112455f427f86ea112455b821b0d3d09be2248a7082531f440844121962e2f84091884515f23cac8408739163232bc1488ae08213017c0158121025204b4937810914522ae455981230d1a29f43148aba8213017c0158121025204b40848a2b15822d6442287811e5609bc53f832921020e4c2f08739068a2b0c85487e084df21c4561811f8e7234da084c05f00560484094812d24de09fc08f832921021ce41378acf02122ac2137c4610d3209ba08fc21b24de2a143468d19023d09fe230869924de017c7ec889a825b49bc5398a1f14d629b41b78f070d2623e44228a750ffa1ce4243908114c504a60908129156e2ae483e80eb087a295a094c12102522afc56080eb20fa01dc0e38a58825300ac090805f025a0aec10d82c30652248c0948acb155a042608480ff055d04a690c83291a6e482c34c8129021203fc075817100ee07640e38a54825348641948d3724161bd41c98623155e297c13b84090b6214f4075800f025206940b8872104fe3ae421386591d650b0e5428a8320fa03ac21e8a4e857728ac5148a271462042409180ff14420ca4157c0eb03b205c2096ca1f0a5649bc5398a6914d629b41b78f070d26211442588f90f021ff43fb8a75090e275453180ff0652172c0b88635022604b4094838d0316026c1a8412185760abc015837524320b0c53e8ab306260a34090905b14ae3fc455d42c3a4661a641618ac3123629fa161c6990a22118410d8a8704df09bc8c942bb855e00ac1ba8a29144e148415d921914410aee34c891b117228ca157c02b00be287c1ba8a690a42486445c829884c318b413042a994e2113c53342a581e604fa14cca7514d629b41388a62850f1a642898fd916b10866274817f101a)) (q (ReplayFast.packedGroup 6 0x77c839418180562da2031c3e500c5057625b8c7a82771acc276412580563ff2084c5ef0bda2cda03ec461095e049203bc4af04b501ce04e825280bf214c340402b80be065c0ce802b1365017e09d802b02ba01cc6168077038e09a413f805e80ef01f40c88077146601cc6168871144232741ca80770a7e0c9c2c8407d80ee27344d983910a5201cc4388b5913762114795871b116648ba039c51500e60644616818100e601f4177819100ee28cc1c781090df614fc5ac8695096a130c42285eb1e560df431284091986042c514862320ba2252039c07d136e09c46168269140a46cc4da8205136601cc2b582130bd605fc1348077139a0e3c376887116b226ec42283930f023cac3e3922f051618948a5809b064e1f82039c077139a14a428a807282bb00ac3c940739e5e20b2015c0730055052645e9092827704ec7d080b9005504ee0ca814900ee0574922873f021204ec69b8930829305240cac95b00e60a7a0a4c19502ba0a640a4826904da017c1ba9003061a148403986f3038e48640f185eb01cf02c429c81d90812091407341e3853a26ec46e89b2829306540a4807300fa071c0f181911442064426189291235078e0398fc50292078c039807d038e09a414e89bb136626dc4b3817f02ca215c642904c853b06444664299985a00ae307802a82bb14fc0ae894c832b0a6403b819514650a6614c807712b90a66039807719422732114c4092051078e13480731392272c4e28f6702ca0b7442d89b501361ea4280415d80e64b2a03bc07703c601dc2af410d81ea043203bc07702ba172c13441c7853226e20aec1c700ee34640ae8229224200aa0aec07702ba00ac6164287864e482c90c415d86e60e5c2ec86531e2e180c0ae4077a3fa01dc0a0807d050e0a660c88a1e850f0a64155807702120a1c0a0807d1a320adc656819109860c744458b590d2a1ab442590d30eba1bac2e28a250c9a191c31185b1053a192a15bc191145d0aae03b8299096206445144299853201da143c077038f05046164077838e01dc6168269011a03ac61641c790ca01de0158d19185a413414f828701d601dc0e389b6855316d4183416b82d6231214fc29913950a5e102875084db023430b837b1ead084e136821304d201cc0c882970a2a060613480730a7e4b2c50f818100f90a5e29f8299248a4b2a109c21304da064414b84b514650a660c88a30852f09b4134819103c64914518426d84d201cc13681e3248a0be413889b90303060413fc08d056d09c603e89b884db01cc134847903c609c4922873904da272a138c27100e609a40f1924505f2273434689b284e3078c134924500e6272a136c2a10a7e188c50984d30d2a3c02134c2710276084e68c81e2827709c403982130bd609a4039810904da04ec0f189cb139a27041c8868d09c626e48268c4500f909c6134807304e109b6039826d04d209c6084856b08922702136c073042617ac03981e310860e4c8fe873f02121102134c073021226ca0f1c0730f2506b62b485768247006415541118c8214f40d68637037a19e42e78576816f1d7463d4083956205945674073805601cc14f80eb011a078c43380b71052022404181110576048c5478a9504e209b4134427196aa00aa136cb5910961fdc1384123832e00ac5158a31059e12cc09184a714421ab444f41e3853e00ac07580890106044415d907d011a03a404d81e3144e29545588aa9071a477442e878724da45449458a7a83c70a7c015807301d602240418111057641f416681e30c6a09b413f928b1bbe0a6213fc51300562a5c5478a65195e0a5c42b85c90fea2a54138c27f151909b650f8ddf1445078e0158073053e03ac044808d01d21754138928b03c61dc41364271805601cc14f80e9013641f407580890106044415d8513059a09c42ea853f152e29445478cab195e189442b921b0fea0aa453b42719466288c8d68270859b00ac1668197059f2d5450f42cd97e6065c5198a2b05870a445144271924e09c214fc02b00e60a7c41491b324a90aae198810518d50a7e115802b00e646cc2218ab1144e065c545928b066634dc53d9207052e2abc4388a6884e3288c9458a20839b3edc14e41b7823e18ca039c07300560a7c29f88651fb501ce015829f23fa4a2c15581cd15062b341c486b5171e21643e0875d058601cc538828d062606dc172811303a60ccc1de4073a3fa2b340398271156d0b0e8fe8acd25162a0c5c788590f821ad41c4910d23a60c34538828d05ca074c0588840839b0aac0e6844900560a7c0b291fd25160dcc53d8ab1051a0c4c0db905b02262aa419982af9ef630f41a788e8839b00ac14f82af02ca4a2c22481cc8577119433641cd839a29a2157c02b22420a7a155ca2f005605942248a2685530cac1548a8c822303ac8008110855333e407f8171054e03aa14fc29f24da0aa42248a928553065c517829f089249b214fd1b30055083635c820c852312bc80c42878ad628ba12dc51913a9086610c8ac4841714b4529411d86ca04720f4c4c1141107660579182836b14ac29d413b97ba03c203ec2a100f901ce150807281f703ec14f411f8106082a084c141177d012629c84a880570124520813b04b60424024802b00be28dc5249093108a3cac0da811f149506d61c891dd237a25cc5218a390d5a0ca4155413b8212) (q (ReplayFast.packedGroup 6 0x19cc8a682390382048481580c882430ccc00a812f101d044619992070c45040e01580b911c203b45408a2d16e629ba076c02b14b5038e21680a6810700ac548801b8056006c55e801b0106038c8b38a6d158228ac1c18873039e2afc139881714b1038e00d808314da038c18d88c12122133c5598a9d208e2afc483820681c7020c00d8a6d063623041b38ac3158228ac298869502fe038c52c80ed14fe28340cb8217061d03b619580e920d2077c07581f7005e3292071c273039d006e04180b701c600ac025829d003600ac5fe831b241a0d9c5638a2d15021bb434a8689051a065c27387be803700ac025829d003600ac5638a2d070621cc0ca8ac4803700ac025802b184600ac18d8ac7156a006c52d40e3816e00ac14e8ac90a5a0a4455a40b78106038c0768103063614dc08888f722ce188c0908a251136094c05b4121870621cc103812115721f5c3ae81b68223020c07180ed0cae08540a48a27145217c42578111099e1114512414981da459c04180e301da040c1c182070fae1d744398623029206dc090414990e62ae2088cb310c3e188c1298efa820714dc13e8a6b095e040c47b916714ce29cc2e285ef0d263b24188884b109a298c3ae875f07360f2a081c657042a29a42f88103099e09fa081ca6b166229cc30f8623127503b604180e301da09f4318831b14660e0c10387d30fae1ef43ae8689150e2aec34c815d154a0cac267817b056a02fa076c0e3010609f41b38a75143e0e148ee8f3510b2216c18a8f6f0f52298c535820b0226062428081031499038e04181490222038c0769167159503b629b91b12176410c255850f14622ae40e487f30f7a1a2444e8a8481c7044418d8215040628bc1c182110956069455b8461185603b407181a91559084608886950df60c6c0d28ab70c4612bc1958ec684070c6c40b8737236242ec255850f0fbe129c42886ad0d6e1f744af8627149d052604181110292080c1088a330a5a0b0a108c211208e2b3a108c52f0c620a44139907d14ad052604181490221080e1358acc829305245198177145105261b383830292080c83e8a6084070c6c1398c2b1575052629783830d2a0c6c35988f9243a143c1014111822214dc0a48a73208629c20a4c6ed06ce29c450f8817217648440bf852f149a143c5348a6b1342105c19e4111822229cc8238a7082230d9c53a8a1f0d6609ba041c149022209b4134808315822b0c5218a2b0706073c13c8f4314b1073e18d8c2b15650526015808302922b1c0a4811104da020c5248a310c462ae409081b7107e1f7408e81cf14bd06de34c84af0636057484c86eb15461ab42e184cf065608420a4c1110cae020c0a4874f0056291455a819d062209e454081cf14b505260a4826d0222020c0db421b94820c4451c41b7836e226c50d8a2910a20c443ee8a21023a073c50e41b78a6e086c0db822a843714bc1c186950636133c2a6850f0fbe220c422884b0f021d74074809b031619a411f41b78d2a0c6c25b85c5044e1bac41c883f108e1f74849911d0536047455381a914ad02de42584b7016d05261348a4b022209b4519838306362aec10d8c2b04f22982088c269022200ac55e8ac30cea2afa088c02b01060444563811104d2020c5658675159d04461368269010600ac0a48ac5148a2b240158a2d005646cc60587df108a1ef43448a8107360eec08886ad153e12dc25341a5956e0c445414149834a052452041a586360a7c33a8ab7062217e454186ad07360cac07480eb034a02240db429f9576052628c8461095e0522136c08314e629b41b48a6b0d261464783884b0fee0b2a134c08304d209b414f8ac1053e1c5432b8747054e21147958a2b00562af461d8a59245e41140588cb6854f424c559429f86360d941c286b30a5a18c48ee829110ae2164423875d15721a5437f86650dc909b6041826c84d3020c134829d00562af41c291dd10ae211c0158a4500562b1c3ef91b318150a760158a6e84d3020c134826d94da1c543598a73143e0da41374269810609a4136829d23660c6c1b28a2b15662b04349851917961c0453f884510963cac3ae922f0c4a0a7c25584cf0dd6170c94e429da3660a7214fc0eb054e3cea14ec38523ba215c423852d0522226c55c8aa70533146c346426d957e09ae2968291156d020e136826b010600ac025851f14e2059446f8a6904ff1114533408384fe0a645668ac30106298410dca331576086c0e78a86810700ac025851f0df604743ea8fb90fea12ac55d80830a2e072214cc02b22ce012a13fc02b0096147c14c827f11be2a7213fc299157e41f42e2829d04fe18b452c429d8b8a0c6c5888ae31216467408e427f863648bc42c875d04fd0a66015831b070a012c28f86b30a5a477414888590eba2adc16888df045509fe4858ab284d709ac51b427180564244025426b84d200ac0259167149509a6134853104d62902134cad70a5a09a2136c02b208e012a135c291148509a656b829115a9094e1298aed0d262bca129c695182d078e0f182108427365c0608dee8423307c4d48ed10db23c220f1c68f102226a477b86df1da5078606580dd1ab9031e06c80c71ac5032606480db01be356a0e3c0c91bd506760158c1281db1464076419786da0e9c61884e103c10656321839d03be0cac444926904d61b0447582108323) (ReplayFast.packedGroup 6 0xa8c52180b7061f064c4a2421b84360a8e10b80a3136a132c2a9821684370adc51d80a3136a085c521830f128a290419e8a390436121c5248f6f22ce2164151433d842e235451e832501d20cf41d28da307d60fd476188851da90cf66cd83eb07ea3a8c4428eae861f0adc16cc19314750ade0518d371369028e0c78a3b05360b6452580a3148e28f410b873b0a6e3f4c15b40a3831e28ec10b82d914961cec2a9818f1476085c16c8a4b0146292428286ad095613245218a410a5e045c65187ff0ffa1fd441b825b02ae47b216cc21705b20c3c2648a4314820cee08b919306332634105430f842e0b640c78a3b053614c41c885530e8229241878a43022e12e48c9885910ba3dbc3c3848903160f4404d8ec4861f085c5238533116a467c520850f147e1a4c2f686fd108a3cac43c42d9831e28ec14d8a47072228f42e2830f14920b64521897d11de1a5418b8a3722ca28e2187c18f1476480c10b42d9842e29040c78a3b0536291c51e82cb0b8a000429890c30d26146451c830f147e147416c85e90dfa2114795882d031a28d40738944861f146434985ed0dfa212c8b287f710ea28da16cca410282085c28e840916962d7c7fb80311e720f3460a8589146e040471342cb8a6a085a164ca47147a085c8cf82b7888a28fa14dc217053626d415b904714910ade52082170e86235451e84bd1a32292c15b832f1fd10ade52086930a321bec10b8a370c461a3478084cb14850a6e10b874302820adc524829b1a32292a14dc53105350ade74f8216853729044da86fb0d26430c14d42af8a661d0c7e9429b947237b451b810b0c46487a14cca490bda28fa148d01712e5069e20485351f32069c21f42699a7e2d2a11fd2ad21363e6211ec5631f7508de51f85ef155d086611e8ad30bde2c3a0dacb27161906be5238c8b155904ce393899b056e08642f882ca815b061405681330165067608b811915f904ce005817c815b04cc0c28349194a02b40149219005a02146f98c3301e105f6014923106b60d2400485e9047205f2099c3492445048e1ac80450591047e70881551b25040e6cc814b1c8503f607e816102ae35d2041c7490339004608180110106400408f4011802211fc61e91b30eae05c2081c10308fe46cc081801106e60aba081c37300220eb41cb804b251646cc081829904d20a4416c8c0b0d1a400414d811f8246276a081c0b9236600441cf8373075a0d3c1cb928b024a1b2402583b50e8a195c08f831301d2026c05789db0206048c11f4103862606d40918103046e27a46f1411f842a3a6414487b10fde0a9c1f288e880230cc400883330105012633386610cd23c12008c47f0a7246cc02580eb01d2047c04480b1015e276c0088465061e05bc83881330a460d645e98049081e10bc81081af0cf207d418c41af8c1208cc0d781fa861f03a4057811f13b6119400891b3009605cc92b833b07be2f3a15dc00116bd047e8d9811f009603ac0748089015e007c00882bb061e350419d855d06310cee232816f0a462cf218cc46520e230141a28238861f03ac044811f01d202bc00f82bb016246cc0258bdf04660cac7c08f6b03f50c1e1b4913c860b14640ef402b8056448a180c02b19ad012e015804a81e300ac07841b9805606e2023c02b008d0be60158c4285df00ac8f142e58056286216ec02b24190b6e0158d2a85b300ac5bd42cf8056263a166c02b08ad0b2e01589aa858700ac56342b78056267a15ac02b098d0aae015845e854f00ac22e429f80562a0214dc02b16b90a660158b7e852300ac5c0427f80562c4a13dc02b142909e60158b7884df00ac5d1426d80562af2135c02b145909a60158afa847f00ac577423780562daa0d0c02b0341089e01589c6843300ac4bd421780562912109c02b152107e60158aaa83bf00ac55a41c98056255a0e1c02b08b507060158ac4836f00ac4d641a58996407a0cbc1a5047505260db915512fe065c1b982091e9622940e185af1812052411d81c103ea175c0ef8345206a192407581f9016641a40e441f9967604c496541c383f2070c0e083ce839318944708653039107e60db915512fe065c1b982091e96229411d90fd0b1a02c40fc42119526081e0c78a2e83f3077c0fc832b0ca61d1c80689890407042c3c58e30839f18248d141c9805603c40e481cf130a063c4b041cf839e063c18c896f12d225b425c86950d6621b20e7c9651332265c14c8992839300ac0788199031a3e8c5828ae716022c1c88e8f61101506de45280b1114a00c480541a9952a063c51841a5a1fa16140fd41978412465c7ab419589922d9a0aec42f0e5d05262c290fc825f0c940bc41218dee1be403f41118e9248847604087833e0ccc7bd8d37072e0d341a78087037e21547918c210e89040e0158b8106262dba063c02b1591021e9458f7b072e44840638d370e8a040c08880b904320ccc043913b019213343f5817a810f3dec1a7912125160ccc1b9908d010e3d44090892102f246e42668b88822302e410c80ed04f6049436480db1b31040e7bd8397018e02e410c912101da09ec1a7928b06e608dc0e08103024a1b246eb80cd1b31040e1998dc50172086491a810f0bce0326229822a818f354c94591210666481c08180c92202048408880b9205600ac50c80c7042503267bd834f224234dc19983730172))))) (q (q (q (ReplayFast.packedGroup 6 0x19e4299812e841f354c0e491470a66453c16884f71836083c03a826306c1035e08881f3224a035a167c18f1285035e16782f500aa3e0408881f304560d2463f849d0732414412480d70792425487f8d530391035e06b8d0907e62f5a1ccc1f304560d24088849d05ea414412483c107910be68a784a2859f04442e085bf0b76418a106c349104906de07492cc824b044417a8055024a3e048108f771fbe4792092c1f30222449486784a1069208aa088c2f507323ddc08890cf17da0494199907d036e4b32088c111212204442a983990222083417a813906661d1a0dbc535233e06da106c535132a0bd47bb81f3220a163c09288f7036f060c1e7412585ea04e2088c39905ea3ddc0db80e10df641f40e4813906661b240928110836f0e6417a8f7703a60c3432b907d11c206dc09c833305f106de08981b7041a0b3a1ccc1f308020e6411543eb873a479a1ccc1f3069106461cc8190842f02e410b8061010f004404381c887630dd41d843dd871e139438f43a98e8623521d3c3a714e1066e02981051e3d03860e083a901c20b0c1ee80f1248a066a1f0c29f0d6a031a1eec0e107ba0ccc0cf43dd858603840e09207033d038616183a90382038402591ad1261038602580e08797012c03043a98282018402582c286a3383c3318e10869b0ea40784349869a0d241a88da4878300041be43bd829605546fb41e78d2a079a1ddcdfd029635da1dcc14b1ae90ede2b386c48753042c0a643a78d2a1a645d243a3899e04a21a3c327072a0eb41a384fc87433aac32c8eac872f424c0ef437d8a3a102430e437982aa052c700436b9af2050c6c242f783f6080417b877886cf1e2c4c48e3086cb116414f407b80f601da1adc323231d0d667298dbd028a38aa1a9c3531dae198c76743538cb219747664351869a0fa46d8434d86920fc41f38da686930fd41f9848084a7094c0c78b4e861f0c3c5134343916a0f3219ec3e107ba135218cc0a724b50c3e0c78a8a840f081c5d042d989ea4462168c4f522210b2e26582c995260ade1038abe84cb09940c78a93031a256415b9165150604543a0873b156e2b2c56680a3897e028a15bc04b15b909960c791d71525081e132820713910996517814104c90a8e267812e85370c648ee4299895e1184481426583820a6428f8fb909560a640e0852f0706459c14d8a7113922adc56684610d66477442b88590fea3dbc243820b09062a0c08983d1064a14d41328aad0d4a0fdc0b8426588c2145c132846d01fe1cb214dc479073e0a8400d89c885332b2c55b829588c212bc47f421b94e2040455b41a58062446a097c55312f21532051c317014502de34985192535028e35a838b0d26104461c8559106d01de50d8217016e01dc4a280a314961cec16c40a3816e028c4da8217148204bc523821b14761d0452486930a320a5451c91bd10ae21644238f6f0dfa121c14c81a514850a5652080b7042e086c51d87411492146405189b506520a6c51b868d1486132c14a429b8436459451d421b80ee0c3a097c077128a0a6c16c40779482085c05b8077148e1cf4524873714960a6c51d80a3136a2f2c3ec81771472211452181311e56132c8a389730d5a2d0a03bc0a3136a085c05b8077066e086c5258531025e28ec3a08a4906da28dc8e9832f146a20b442c8f6f0546290c5208c07041603fc8f742a3816e085c0978a3b0e82292403b821b149614c405189b506da28dc8e98a35105a215c42385330996467c51f85ed0a3631f437e412f816e01dc10d8a4b066e0d9451b82a310b21d7409742a38a62028c4da882d12e6477451a86ad0d6a290c5848a38825f04bc51e8077042e02dc10d8a4b014626d415184cb14861acc1d082d0854701dc10b909124cd04be03b8365146e085c1cf80b70436292c19b8657014626d42678b3b1486477442c8a411ede082c2438113025e28e210dc2170e761ccc9338a3a80ef028c4da8217016e086c52585370e761ccc51d8a49054628f426788f70a9a28fc5208d1f109621443fb87dd00ee195451a4077816e085c3998a490e7628ec05189b511ea212408e8a39061a28dc468817b148603fc03b42a3816e085c3998a490e7628ec05189b50b8a290425e87d90d26146442587f70eba1bac18d8315146e28e446891af1485086e10d8a3f05460e4451e82cb0cae028c4da8a410a2e0adc52191dd12fa099442c868f0d321a4c07f8f6f146e292424383790cb628e215bc217014626d426582c88547086c51f85310e2a195c05189b5042e02dc2678a41056e2cec3a08a491f5e41f451a421b814626d410b851d228e086c1518a3d099e290415bc0b70722290c8ee88591ede215c42380a3136a085c2438f07041628e452481130e8205e451d832500350a8e1c882170a3a028c4da91471486477442c8f6f0d6614c425b80b114820adc7cc421b816e0e4410b851d014626d48a38a4323ba21643ae8f6f10ae211c35987150cae086c29a902f092620f48cf88f7222a10242558a3d0002290448685c505a2121c78386990d1e348c1868a39149228dc2868541112d086e1c882170a3a028c4da91471486477442c8f6f0d6614c410d809b054628f425b886114820ade1e88e2c85470e448ee885d0f0e454451c85310316044c05189b5042e133c79d421b970a085a05bc2b71476028c4da82170436) (ReplayFast.packedGroup 6 0x399c2d0803f0386372c0688023050a1da418483f90fda2084731825f04fe02f420c857d009a39ac7348e6d1cde177415541c381c6070c0eec3f91cc5070e0218d87007e399c2d080e30eee39a42bd827f0ea6206a072c0430401038e0218e6702a2361a021cd870086398c1ff81da80d309243f3876f01b60a12021d0531c660ff407180e503e6397c0e185d103ba39bc034879905a60b842d58d87008637a483b888507de380a0eec3fd1f2a002c1e641c38b662022072cd87044631c473081f7029e2654265848d06fa03c2071c0e31bd2414c7198d8701ca031420990772112380c32b81c281c7414c71983fd044631c402980e31b0e41dc8448589133a380c32b8f9b1b96104c06881c281cb026c6c380c50392464401880e48087414c719804303ba1e6c1848d87018a201c83b8e028603289c0c9895085f7477442b8847056a3c1a16dcdb903b63ba2167cb3f21e50b3629b919e858b10646ab42b99a32031a15ac36f00ed0aae2db8106854f2a3454a8c670a3212ac23c846109aa11b43f987f71e56212c15a8a97054e2a3428c8c6708c211b43f98f2b0fee212c15a8a9704261cdc15585ed15250ad68ee83370e010a9e10982a70956132c5468a8f0a2e118415a8a95055617a42f68a93208a190480d87cb220d0ad68b3821285572a346338ccf08d90a9e2a982128547218c7dc429b8e6e235214cca8d1452064c4a9421d843a064c6338a94843b254c349895a825b04b40f8821c84ff0f942e3426987ca0b32131c3e50569097e1f282aa84b70f94153424b87ca0f5a032c3e500c909261f283d484870f941e9422b888e08aa11fc4c5045508b625b822a844b0fb4115421987d208aa0f8c3e7045501ae257806a83db0de41b541338bd204ca0f1c385053107863388c72835b092c0d641c787fe3e6a0dac32d047d06ce1c2829a80370e7c00d41a3893e1a1a091c34b024502961b780a482b7068c0d941538242186a03cc58900f1036606d8ff8802f005c7b940cb8cae4b34065822b0e8e484c2228950819725949668535059e24cc32b82a280ff0724792855480e308241b9839506c1016e02d822a80d7301c12d86930a320cdc3fb8f5c80b308640da404593de169a01bc045019600dc07481c8806f165c01b855d0a6a3e7c1fc854c808b01642cb8037008a0924065826700d6097c7ff840b0b8201c403f4049809203641d0410f9f3e0d0a038c0b30162119c1be81c880b30164035c77701d615740658fff00e210cc1fc854d039101660f8855d03de032c7ff805900e2104c1fc83e500d610cc2a640718a3a108c087406b886a19e40e083530092071c0a9807080b33ffc20980cb008a00dc124855d07f20f940f781f103c201ac02c80f9086a08941be84210cf2070402481c702b601c6166919500c9016601b82491eee078417d81ed1ffe032c022855d07f207bc02c81f1003e01c4476822d13060b140f1422d80da08b487b851d021f03ac0e4406b806e03cc03580710572043a112c0f9218d032e0658d5283c3098c17e8f76838f364432e8d94819702e401b82490b8201642cb8045019601b400f81c708462fec8638467086a08920e3c0b92015036632e86631d61032e0f080d903c207bc2ae81c707f218640f880cb0dc235820f0c1ef0aba071c1fc861903e2036c3708d90838f07840e340e38b66038c1f14167a01a0b3c4a6414d82f60534078415382a6059c0a78e3e82cb059404480ea840f081c5c3411f823e19646ca81551c2505960b282430c260f3a121c37b00960594808887a81c3012c07041c38386465440342219c3a05546d0413b8276255210ec9af043a373410f8ddc843b08741108e7283d307a426c862302160b940158e22833f0c7c49b40e180c2067c0e486fb259a085c197826916660814063824301c218b447083010d9214b4300809b1ac9090e0e492cd065e2ccc063821704d2081413a819f07260ec447081c1195e1acc296862d10b218041ee8f6f013a074c13f8c0d0226082a0cfc1c90486067c07692cd1666031c16d916505a3085c37d829f01c218b438c885b0f5206ec229844d013608ac36981f8833f0cbc0cf424384864b341978269a53203b2092c38b024908fe0df83ae841f21fc34a883a836f09a4879823f170904ae90980f0824b0c5c35a8411243a20e426d8d0e8223049478581111e35049609286cf0db63c0a092cf0d0da23be2088c6d51e01035e4a4807b14d101d601c80f08057089c015829c80df1574948405580aa044406b812b00de03ac074806d0062007a037c11101ae049417a81d302260c340378075228e143c28f8333066206dc4a6898917660d244228f2b0f7a0b44107895c85a3258c9158960841f14c46f1894a836f1ddc6a940758222035c0e481b71aa601d4490406f8222035c095812503e60bd402a806f003e06dc299914f18360ccc1cc41b7839200c46a9406f81ae01bc0e48d5300eb01b419981b680df083c037835501ae049408881f305ea451c299914f05a2147460d81ef06662ed409780950cf21dc403a420f8222035c09281f305ea01541078125022207cc17a877100da19e46a981c90a66154c1d5812e841f083c19981b70a660e66882812e8693323c4ad420f9f020ccc2dd834880df01540be811101ae0bd4107806f00da07bc1998239036e2d9c04a4349836e)) (q (ReplayFast.packedGroup 6 0xc4c18b829d044e038404382c300ee0ad416e826b040a14c48de885710ba1d443c3807f05ae072485488a880e709ac02e829f00e60a3414e80e105860ce406385311bc6215c4238f0703bd01fe42e878710b61ea419f8387013a085c13a82df031501ce063805d053e0184076838700e60b0c82d804b04da0b440e44073818e14c40bf86ef00ba0a7c03080ed070e0f846f1885710b21f041738127044e021c03b82b5052d0186030809f018d018602e829f04d60e242e6829d051a018403f807310961d743dc88450f7a0c4c34a868905620acc13681b10f9a47cc050822702b2049c37582e30b86074c0fd40a180c201fc039884b0f72017414f85cd053a0a3415980ff056206c416e88510dda09ac1c487cf010e01dc5d883331d2e179c8b98200813f017414f806100e62dc4135407f80c20e5402e829f066e0ce41b1836d056a0eb414e8087061a089c135807f024e3d0c05e40618586012c1ba922300c101ce04f8077221a0c34043822700ba0a7c0398829018e0f841c5826b024e46f4298885910ba1f043c382e90316074c4174073813e01dc5ba86fb0e8a021c7a1806080bb09ac02e85ad009607241778735018e14c40e08375042e42fc03980ec80bb017407683470142095c135405d87260c9c02e8f5f00ed017619382c300ba0e4c0528f27053902960e08277058617bc10a826b071a0b7415080a51d2624048ff8cb281430b0c02e81c104d60b7416a839f044e021c19480770bde028405c83471e2a03b414e838d04ee081405281d51b1a1e9c07481a101361e2481e82591e6e18ac68340a1858601740e482ef014203b414381b881430e4c03f829d0392021c03b820504d602741c680df00ba07042f7832905ba0e4c05281d510ae1e0c3d38839246e06ec06386250a7a2ffc397826d0d5a1a5429786e7031612ac5cb409f9d92077a02ec39304d6027c1a380ed183201dc8b2805d053a07e41939219076a0d1439c80c7072e21143c08f2b195e48bc3f08f3304d9027e0e4809f042a085a04fc2b900ee0724135809f01da09d404e815a813f09ac1c9807f00ee028437d84090c8a027c1368cc703d204c40c840a183f2203405088450c8a3cac435897282b701dc07682051a32031c13583910a620b743778393056a077c78388450f023cac3d287c7031625cc12c828b19350286076883500ba072204fcd19018e09ac1c9834700fe16b414e82c3060a1a3202ec26b1a32031c02582c3101a01748b2829d072609ac16e80ed1a32031c1c7820500960b0c2f9851b042a0ad437686af101a1ac44228dd10f023cac3e3862f05160a3c19387e10142027c127815b11f9049625f8124824f0a7c08a826a80570f2c113829d0056049c172826f04f2060418283172355049e1b282c2820f042c71140ef81de089a00cc019001e230a077c0f124261cec4e680ef01d203c439d89cd01de03ac04689b3072214c43a189c90e82026c05889c5020e049c2f7850313f1049e4e58531176e09844db410793e20bec4f640ef936603c480f84ab0e82272c4708bf92326215c42380ef1f32218404d8625243626ec1c989c31e0e3c9c50240efa32621647b7852d07a2120c23089c281c7486409c40dd8a3a03a4075804f010a14d42048185234d01164f7804513e9019606e866902a201948ca825e81a300b480f900a817b031c1f0829080d30ccc03140679526064c51740638aba0802026c3011515011e05c829880871adc3598b82807b00f46c380431cca058c023403d9b0e010c01e803f1c66397c02680551cc101366c3803f1cbe010473185c1007a38cc0218e650dbe1b647368f931cdd011e6c3804d1cc6011c034404d809a0fec733404d8086399436d8e6d0daa39bc3708e61017a090471985bd0d06011c6c380670b26380c01280ef00c61d943bd812705aa42cc3508b31009902f602185c30419011e068804701c602f46c340e58662188a071c0431cca12e480f80f0808f010c73284b9095e09ec0688d8700863994116804707f6398a068c0431cca11e473386d50db61b847378e6d1cc243b40fd40bd808e398c0218e6507f6033a023c0431cca08940a080431cca011c719847d00d3010406d82431fc20192023c1410086399402381691cc2036c03280bd0dbe39b2023c069008205040218e651c06009403187650ed63cdc40280d1008e02f4736846b04c611e43648e710e4239ac06d85a481a301040a08e03004a018c3b28fc700863994719847d048502f60348043177a041c3b28fc71e6e0104023857108f2090a023c2d505fe011a026c683009a1eea034c0410282010c7328e6f0b521f9c36c86d10ede39847368069017a036c0e440bd8172012c3088623004a0b0470140699cde010c73286d51cce11ec2d486d11cda161c3f187ed07a201a447080b901d600c41e7841304d101a629982f8809b03843534047a0ea397a021cd8701c6010c73380470cc639a402687771b96008c73180410b3e01a2026c3f901c5011e6c380e30086399c0268de9018a011c0ee403b84b61fc43b7803a809b038c0ee80bd1b96013472f8d8701ca038c0218e670b3e01043bb8e690af609fc5ca881b038639aa05ec04d1cbe361c07280e30086399c068802307f2398c2cf8041017a0a1473587650387099c3b88fc705ee0bd4125923f1cdd01366c380e30086) (ReplayFast.packedGroup 6 0x21c02780eb00da05943798007003e025c07c82d683ab0914085414d848a0532071c245008a092c08580fd010e0eac071414d802201120a2c31f028a05346d482191b6d05360a881db1dcd01e603c814c828b001c189832f061205140f98031066e43940ea433788120814053830a8613346c2c48710828b2ddc197831307be0cdc855875706123e6c71281451c9d0cde7cd81d4865f0c4c6db831f8b120f1c2c490bd03e50c4e0a88313055a36ca189c313092e0c7c3ab808706110c7e189848d17b6001c16b431397b6001c1858b76861f123416b430b83e60b5c01883cd0ace158c3ac8468861303c41278b76860f03544a84305843205446d643019dda05446d742e9938a0ba453f42fb84920a7c00d41f185f6033c0f88dae85f736d40ed8ee485f316cc0ee40938426024a177c5af03b903b618780ed04210ba608c811514550b9e0a88358828705540a18d8085cb14b4653897323b62b7a140c9470502294203ac17300e901fe02c818f00fd059e0b3842a84531acc0ff421da3b20e4c79441ff92ba28cc0c98a968387095c0c381c30451043e2c4810e830f08140c38f5482ff095c0ee81af185100de0ff8037040105a610e8169053100460bf801085370a6c00842e196a60042151c2a300210b7e1d4801081a3034400840198032004206ec0dd00210b7648c8010825704ac00842cd859a00420cac19500210abe1578010836f06dc00842d9914e004216bc37d00210b4e1d18010821f043c00842d185b20042167d14f002104be0978010834f069c00842cb85960042162c8d900210b0e46a80108583313c00842bb8616004215cc48500210ad647b80108567226400842b1915e0042155c54f00210aa659d8010854b218400842a19f32004214fd19f00210a7645a8010852f233c0084291a08e0042147c81700210a2e2828010850f484c008427d9fa6004213dcfe5002109e66af801084ef0d7c0084275970a0042139c77f002109be465801084db3fa4008426ba2ce0042134c99b0021099e908801084c72cc40084261a38a004205dc0bb0021097e762801084bb3e7c0084259a086004212bc533002109462a38010849f132c008424b89920042124c53500210916267801084871cf400842418e6e004211ec537002108ee3998010846f1d0c00842318e820042116c73b0021089e2a98010844b154400842238a96004210bc5490021084e28f8010840b14740084045808a27220bac30d022603fc0a3817501e107de1f5801083ab033c77940e788ce08c204dc0110812075404d40af8022000429a851d0162039c45f409b8022147445a8fb30851011600880f101d6075400880ef01e207dc0fc80eb011a03a404d851d084a107c0248625086a02c405789c5136e01140428185040a046c8f2864709aa119c3254205939a14b4277807683f3407c00841f781d60044078851d1f72004407881d507fe1352022c65701e2023402240bf8022102428e8535017e06dc9568b3f047a49320f9cb4b002107a61968746826704ec099410d821a14320efcfb9002107268228010824f049c0e4895083bb16242eb41d99e8a002c88d403383ee07fc0198a9a83ab1474204853503b222d415d8084839321bc09389588387061400f41c1a2de06ee0338958817b02f400841b98b1206bc15485d6835f16247b241aba1ca068601880ea832308ec03b418b8b1224220c0c16701e105fe26784c9138a133c0789211208e27344e1847901de272c0bb89bc826704cc30f800282d31a4c4b641258146050c092416382c605840ab8d6a82c736340aa8e0882b7108c1224159804e0a12093c0c904562ab2084c49109ad04166bd81431ad503b62f681a881c30c3c2f88076818f355420c8da8817f14741678b4b115e08f400583e310c102f626582508153015c15240a58eae053200bc56d0ac6156c00b40a181e602fa04fc6930249010e0218904813b06bc03b85f1046d01fe54a810900fe2ce2043c08702aa050c6bf4087877237ea03fc5ef04ba2ab2039c101143d01861628db680bb054477c404ba01a2532015ca29031e2a3200dcf0f01d5004600d807700c20044025401b80564b3400d829d00ba0a7c02580a900360a7402e829f009603b403981f9200201fc041c0ab01d101fe08281ab064a05c2039c02b00360a74070821306820b0a025c02b2595006e041807f0382017414f802b009603b4342826b00364b32025c02b042609cc1c0804b00e60722025c02b0426012c16183051105020e150802b04260184025808701da09cc041408780564b2c02e829f00c209ac00d8131018e021c4228f2b245e18940c8408780c2012c1cb82c280ff0184015821300960b0c6df826a80370a8401582130036063c113405d80ba00ac161804b259901ce0c9826a80bb00ac965802b04260174136831103bd0176039802b04260c54135805d03820dfc25581df060a31245e580b704e6031c356878f01d901ce0158213062a01cc0e4807f010e0cc407580e9053a022c036892102e603fc18291d0810f00ac109826b03f2178c198829c80ff01cc09481c880e702e4030c02b259901760158213062a17bc015821304fa0dfc18283068057017403f802b00fe0a7403991fd00c203b40438077013a0ccc052409d9a3201ca03fd0af00e7017414f806101da0e1c06386ef00e6))) (q (q (ReplayFast.packedGroup 6 0x37c0b58d99019a03046eb8df1005a402a019c081058a238c364817b02f20bfc9459165006502060408047014a093c167817e814b0ccc127817b07b6031a040c333049e07e412780a5049e4492032c0f51fed015e1188237051604ca01dc2450076015c09f80f302f500ee16982450102097a01bc95b00f62aba013c46309a900966c180031c6a05640814023849204ba008c1510022008c71a80bd00ca379c062803a804700dc72d857d02a202f413f86dd0b42391c0f78e3a8023054412285c30046009c0128dc91c6a37fc08582bd002102f606d881f0fda096c0a840658afe095413f8e490b3610d472c40379b06170c03282bf1b0605441228037021602f2032ce5102a209147238161006f03c420980651c8500467288e470dba396c7218669006e167472386e11c9a37fc0ab8d8302e2054400889c8806f39447238e4301be0e94334821504660a2400187af0af6207c5c980371c9102f66c181551bfd026e04b8c2f1f19026607581410136092c00380bd00620f3c04c81390646048c06e40bd978a0c8c09c409b89aa026c787408b848219047c840618a36145c4d2404780c20a6c03082df021e288c0a2810f00c20b7c05e808b048a2a5c3598227048625cc54a88591ede1d74023806b041605d48f6410f817a022c0c9806105be02f404580b9021e0f44519852d03c60a6205ec061017a0b7c09688ba8117022c096c06101d603a42ea810f086a1ddc33c408b80c20a6c096815b00c20b7c045415b82b6043c1e8806105be057429686b3232621647b781d1053105764b2817712d5056e08783d100c204b416f8a9502b626c429681e31349056e14d8060825b018412182c2821f0184122835680c30184087822702b6083433982971f0e04b20adc0bd00c207e45bb414580c207e2096c12d0321044616d821902a236aa087c061017a043c088820d02ba089a088c1a50419043e05e81f905f6004c1f18563255502f612b824f053e2d443e4824f1f3602f412082fb07920a3c006811105661c9413940bd96a20f1c78781cf16a21f247cd824f017a0f1c5fa8111046e090c2d1814505f6056c4a880770be6256a063c20d006a043a045c9a713320a544d84061849e0914030816305a205bc045829105c2031a0b7c2491ef219042de8c40818f09141e8824f007a031c470416380c2091404583d1049e00f414888e1046e0904063c04d053207fc29681e3054d022e030824f048a0a1c0ae89950aba07ea030c24f007a23841228061040a099c14380d5054a08dc33790f3045200c407183b7079901860e3803d048a168c78780610432054404580c712a101860a2816300c20c1c6ab416381b6076c4a884191bb50576181811e82b708ac02640d5850e0c0c152400f840a0c2c17591c301aa003c0058318829700045bb830b17d20544693411f8812092465e82a4822b06745be8115163904360f38a6b0d2629ca07ec2490871038e1828dbb03b63baa06ac41d0b45030e01883cd0ace3fb478780e90002013c20682d68137107c12b80e90002013c0ad408b843203546aa4051860201440ed8dbc80a30864180403d848a06ac01e824500c500f6122803d0035007e00f82ca807b09142ae80eb048a425c075808b02de03a40b6824f048a439444783cd007a0cac2b18bed03f601443b889951f0219e404d81f70085026e05c83051ca238a47848dbb050639e201ec1450cc6199c0248d9103b641ec74e401f800e007c024855d007a07ec10084d5008b0cac5ab403d8136006a00fc0070355007604d84d4800f09140858245000e007400f803d008a199c33183ff1b2101161228045049602e410d8d6b1ad2160410f83f907fe35bc6b98b93103e1ebc15b8288807b0114085803d0186199c07e80e3155903f62098ffe818735ac6c88663043500f606181f5153605943118221074e199c0b1401f82ba091400e8045003e00f40ea80fd04363854086862281fb055407e4041829605546fa403d803e0754122801d008a001c12581550cce00f413482c8807b091402280b90c460bcc0ac804107f2388200fc245003a001c125810b003e199c1d3826914e21a64103401f848a0074022803d003e0e9c086c2690421007e01380e90172047c21a801f00820a143b38f85049a03f61ff8350803f0554705401d800e091407e81f301d603a40a6806d07f20ffc0d0867f0cf2094410b8243046e188c0ae8feb003a0cd40f282f5003e06142178309021a094c63243098c4602e41de804102b2094c1794159804e16543c6815885e7055470241f3863e091408590c9048607cc0a6862304a6088611081571aed07ce074814d0cae001c12283350baa432416a8679048610d431181d504a636ac6dc81f30b3e15ec17a827f1b164af440d41f3828635da07ec2450216195c05c80fd1ad60fe41ff8e0b1c1e208c01e815d81c63ffa07ed0c9048608dc0a6862301fa094c6cb40fd82aa0532071d1b31305001e122810b029a03ac18480e3062607cc003824501d203f4043806d066a48f4027801f05e603e419782170e8e0944841815d0a190cbe6e081551c5d038e189824b048a038c074808704f6037403681390c2a025a189c313063f08dc8644313848a03f4043833505ea0074046cfff011a260a184c24b048a413c04341f3849609140a681d5010e413c074814d03aa) (ReplayFast.packedGroup 6 0x42c012808d1866187c11a822f05e20802017c0e9016203ac00e801b2002005409c904f206204dc07c809b18d20bf41ad82ed030a01e4003834c803f006c12583db009e0a8a001c015003a03c400180e901d602ac00f802f1222025c82781ec805f006c00e80eb01d202ac01480b1039213e413d82d1044e00540789001005e042c00381ed046a08bc4768138805f2ee40df832317c63ddc07e402983f600bc038808c803f000c11383ff0035000e07480ab01d6000c3a38165003a068404b4003802a007411880030272007c60c861e803f006c00a80030272459400e8007064e0d32001c0eb003e1ddc00a801d01e200948b286c902d6000a012c01d00360054085800700e9000e00186670205007e83e8231002a0074078801b200202e401492530c460f6485a9165022a007c0218f811c76058401f8e47057e0092014c015003a03c40148265145d00a60858032803b006c124829f07f2092400d9001040a03ac0428409005203f41df801d0c7a18e41ae81530399007600d9001005203ac042840901fa0efc00e820501ce046a00ec24900360a7c075827d200203a420480fd0eee001c00e83ff00ba00a400a807b0de609a416b80650082021c333821080f71d1c0f492a280f308bc881407197ee025a027c071041a162402781a104b9013e0278079053a006a03cc01b002a413c49c404f81d208342c4801b177a04840d1804f00520b5a038c2cf229101763bb8098803b053400dc01b05f6005400e405180561a4c0d4402780ba003c013815100a203c43ab81ec80a32fa42e18051001e000418784d4804f01c46de8f9b00e236f402e8be9000201e42c4802680f30174102800f00f101c603881db00ba00042c48f9b00f63404013c00f054a0b5c177802706b901ee0078f9b040a01e6084822480e30174007807101e21d5c173407180ba003c26a8d2700a20004187405d83e201c402e82ad019e36f202ec1f100e201746da407180e2095c11182051f3501c613781d880db00240774069805a49ac0484063850e089c0318d8502a23e6c7294063801e04ac1ff8e5307f2392c6c280db03da00d41438fff079e38dc2c788230cc6395a02fc95d031a28ca02bc21101c20594076405580f6252a029c3691456012635984a500d6051c61c404180820412022c18d12a500f63598a32807700ac5478a970676288a018c00f09a900a60c28029010a05f2011c06d00460dcc1e14023801201b40118097122200c41d94033821a050c1dd403180120e4c82881ed01e1008e1d9834f0eee3ffc11c401f822a1b240218d828033003c0fc4015801e008c79d800f004605cc07f8047001200641308205003e00547ff850f05f603ac106877702520c3490a8045009229c41d38a8323562b2a011c0470012003c00c8261040a00547ff812900aa07ea00fc00f01d603a400a820d0062020c04b90111ffe1ddc0cd4019801e09c200ac00f05f603ac0238015059a42242e94015801e00240238022801f09140078015018603aa00ac009049e22ec00a801f0476011c0078019045205b408981bb053207fc0d9820b1ede21648c982e517b22bd200fc0150426072200cc047048a0be406a8f9a802b003c122824f002a00640c190e48033003c122816d00c50056004800f02da091402380150e8e09441cd818b00c500561688015048a011c124843905de014200ac00f048a093c023905321560a1c5ef814a801f00f4122800f008e0bbc17c82a5024d003e1228009008e003c075877700c60cc400f400f801e091400480470381003e0238245007a049c000824f001e005414382a1054a4384390883d05ae02d40be4015801e002401e8047048a049c000824f0b7a0054124828707c60b5c0c3800b00a6316c158809104ea036461281bb223e1c840c48f510195003e004824f007a22ec0238245024e000400782291a46015c071400f801200f40238245024e09ac0dd80c9219e05a400782a10222003479c400f801205a4122823d0002093c4ca855d001e07f40728d20802b126c00a8a06801300640198245008e002411e822d044a08140934009807630640348019001200cc1228081008e02fc093403b810205ac364803b0b860ccc02f80471a6e4b4c3ba807080bf0ccc00c800900660914006805f0562057c815405f80d20ccc00c8009006609140238d0b00be168c8a6405f8c3e0274001403b810200cc364801902d60024122804700f248d4006803b1a4a348c093824905ae102402f82b0807700cc1228081110a035401d407980660914023807903ba16cc150803a80f30204364816b1a4a348c038c019001200cc1228047024e0a840d3833680d3084c11881c880af09240074019866600cc122800901020ed4116806903c2047c00d4009872a011c004823116ea422c14380ba801301e401982450002015c01d8205072a020402382871e4a02841d58009036e08242ae8238801317a400482d701f601c400c81d6814308148868775003206dc0eb82d680f3181c1ca8033048a011c0ee82ef0b6a3d4c9114057807600cc1228579002a02ba01dc033007a011c0198245024d00ce019832922ca05ec0508178806700cc1068333010205ec0548178806700cc194817b03be162401a825c806700cc0408d37066604a40bd817903f201e40528057224200ea052c0810516)) (q (ReplayFast.packedGroup 6 0x200fd00d0001006e0038fa30001006622680008027001c30f400d83260002005c007145d00160c6800180060004002800901e2002c25f80450025002e0038003000a0064118800d00020024078800b12a22564030801b0bda254c34986fd10961d74208894b22ca188c3c5801f00d6092c4aa401f8006001400c823100122624083401b8006001400c823112b5006612480030002001400480f100320aac00d916512960c5c00f84bf065a3b2a00fc00312a5006612480050572001400c91650037000c00289890c4600241014019801a092c002800b0e2a00c2006c00700060004093400b8006002c00080050012017c078400b800a08b40058615000e000c0008005001203c4145800b0d86255425c86ad23fa08b44ac80770e4e187c04a800d041e37948b280d6801b000c0038001012a187c39380371bc9002e0018007000a0a2c35691fd045a000400480f1001601dc393861f12b6000c000809512a220346f2884b00361d7418b8c0312a5002e13c8005800625340058249000e0e7c00c8003000e25640008951073e003c131895b1a3e21443ee884b0f7221143de851b000a00344a18383003e2524439831b0d2a220c08e807705020e740a4894b051a1a248d59209117603fc0d8817302261fe417186ad03a6065c7df401f800e000c1cf8943070625640008951001e098c4ad8d1f10961fdc28d8005053205a400f894b11a225547a480ff0045007e003800312b200044a88d1f10a21f74006831511ea21dc4a388e700ed00360038003073e003c4ac800112a2025400f8263000a256c68f88510fba00a44a4800d0532252c18888f51176251c15d820909fe168c0e54029800e000c4ac800112a20e7c009800f003e098c4ad8d1f10a21f7442287bd0a360e0c04a8883023a0a0486784ff02921ab4068802923be252a00fc249000e0e7c00cc00f025d004e0018942801b000c000839f012a0ddc89d801305260c9414c9023003e40248038113026223ec4aa81b303fd002e0018001073e0602002c00316c5000600c80030002253416c824900060ae4002806d12aa002c60c8077000600344d2833b12d90036003800309721acc4ac836f041e01248b28986800b001c001895903f2092c8b78005046200b4003824b064e06e48b2800300121e2c006402d8496125c0018231001200b43c580d5001900b61938371052601ba006c00300122624311810b1c4d00160018007049600246f680270932042c3c58e2b03ba16d401640018002001416c800b80062572002c003129900061248003000a000400582b50095002e0038003000a00044c0895912ca48dc42c875d131607e4255800f033e45bc0f540018e2a002401881950002000c1248195081207e4017800d05621a048158435001500be124800700061024102843b034e44fc246833d21e6142c047802e800b092400380030e2a08144ac840903f200cc0188195000245bc01d843b227e0be424a8497184a348c62d86b5000900ee1248409040a2d7c05980ad05ae029c23182a5078a15ba019c00303f2003c025401980060e7c00c81668063000c09d8010802f084c00b402f840a070a016c327043900ae004887c8053003c0b94025800e0aa2011c00f23e100861258560803f003c0bc40078006001c148801f11c200841368237058201b41968025219217a45428a63086229f2010c003008e059a00fc023008e00ac01082910c4600a40118007008e042c53b82af01e22a1453e863f003e298a010c029000e008453b832d04d900ae160900c8053008c023900e804b00c411340238006001c4a580218006011c1608166800f000c003823704da0a440108047065a042c1b38007046e09b41488021065a043406f8ebe803f040406f8e14800f007c00381990492007c18a8291008e03c414f82670956273435a89c3016e272a003c2490006007c18a8291008e001c0788941053e099c25589cd0d6a02dc49e40078006011c0118003003e0a44003818f12d9001e00f831505aa00ac25f8007016d007e001894d008e00944de818d003e28a2012c003008e008e1338180803f0a440c68a950d2604945834015802a018a00ec0030099006e00180548017000c2048249087602d400582a5001e092c1e6828702ce08dc116902e80230044036800905d2005608c8117144100460018009027201b43648e4301be25546c18015097239341ff8e510cd2004200ac23f09aa3932003d1090007007c00d8249000609640458015003a03c40038023046e00ea011c01b0006022c00a801d01e203a407580230075001e00d808b073e063c51481a900a628ca001c01d0036007c0018025044e1aac0e480e9000e04f41ff8fff05ed001e0758777003a007c001826b004a03a40758023044e006c003801502721aac07890010052021c48881bf10d230fc8ae8be30bea01447894029802a015c0784025804a03a405880eb003e000c13586f5003a400400a8589005204e48279031026e03e404d839b030a03dc1ad80790c4606f40d6402981d6007c001822d04d6005400e80f1005200b4044861f00fe021a014c0250b1200741e7402581d202c405580eb003e000c37a801d200200a401780251f02158c0d083ce804b03a405580eb003a00941918bb9038a025a012c01d04d603ac07480ab005202c437a801501e2) (q (ReplayFast.packedGroup 4 0xc01c811305ba004413c8005000e010c5108a31014628a2008c0090006001c0a0803903f200b416e8012800f00248b2800700120c9c0028a29097e000c00a8e191ada00cc1258009143e28ac34c807d1c3a28c400891fd007a387a00ac00500e5001e0049165000a0c7450f4003800a001c0048a2922ca00140048003046208b407f80431462027c51040138026010401140078282042a001c1410216001c00b800300120c840a08c47210e005200bc01f058e00240038141188e40c40108045050e00748fe8017001a42d4015402180122d94448861509f5007e0048007028209dc0da8c47008a40c4143801d800a00bc01880131b8e35640a78dd8800f001c00e9142800f007400f8009028200840128029000e16d44568bc3004d009636b8499004d00861968008803f00cc11f8db4803b050486b803502824a940104011a372188c12383750462024a006c16b002100260a0801e800b001401b800d003a00040128195001203c200ec06d007e003c0fc8019003900de002803b001200da012c2bb0049000e00188e0808b000c03440438006017a003c00703b90106003809c807f000c0254017800e005a01dc007139100060648000806f000400380668067016c0004031800e0162017c605000100b600181348053001c0d7402381a6) (ReplayFast.packedGroup 1 0x2800b0032000400289b3001e07e451340018022050400d800304960002001c007000600240a0800d027208b40f640118012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32543 : (runProg 6 (evenMask 217) (s32543,get4 s32543 0) p32543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5001,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6074,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2769,(R Z7187 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4134 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1221,(R (R Z5133 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2209,Z6380,Z2209,Z2209⟩,⟨Z2893,(R Z7567 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z475,Z4530,Z475,Z475⟩,⟨Z1407,(R Z5259 u79 79),Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z6598 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R Z7831 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4815,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z5701,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6776 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1111,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1111,Z1111⟩,⟨(R u98 Z1967 98),Z6134,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2785,Z7262,Z2785,Z2785⟩⟩,⟨⟨Z317,(R (R Z4167 u14 14) u78 78),Z317,Z317⟩,⟨Z1307,(R (R Z5153 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2235,Z6424,Z2235,Z2235⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7658 u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z531,(R Z4671 u106 106),Z531,Z531⟩,⟨Z1440,(R Z5303 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6662,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3242⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4872,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u16 Z1618 16),(R Z5839 u106 106),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2579 49),(R Z6836 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5095 u14 14) u78 78) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6210,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2821 103),(R Z7340 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4239 u79 79),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1349,(R (R Z5181 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u60 Z2259 60),(R Z6468 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3043,(R (R Z7687 u64 64) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z565,Z4749,Z565,Z565⟩,⟨(R u29 Z1483 29),Z5477,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u40 (R u16 Z2444 16) 40),Z6692,(R u40 (R u16 Z2444 16) 40),(R u40 (R u16 Z2444 16) 40)⟩,Z3306⟩,⟨⟨(R u84 Z921 84),(R (R Z4912 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u98 Z1751 98),(R Z5978 u68 68),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2617 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3575⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3978 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1187,(R (R Z5114 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6278,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2850 40),(R Z7501 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4375,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1380,(R (R Z5228 u79 79) u106 106),Z1380,Z1380⟩,⟨(R u45 Z2301 45),Z6510,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3072 60),(R Z7732 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4771 u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),Z5603,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),(R Z6742 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩,⟨⟨(R u84 Z968 84),(R Z4935 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),(R Z6018 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2714 113),(R Z7021 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5016,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6084,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,(R Z7227 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z285,(R (R Z4142 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1227 u20 20),(R (R Z5138 u14 14) u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2214,Z6388,Z2214,Z2214⟩,⟨(R u113 Z2934 113),Z7624,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4575,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1411,(R (R Z5278 u79 79) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z6632,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,Z7840,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z729 16),Z4836,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1565 29),(R Z5736 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z6805 u64 64) u68 68),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),Z1119,Z1119⟩,⟨(R Z1974 u104 104),Z6154,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2791,Z7281,Z2791,Z2791⟩⟩,⟨⟨Z329,(R (R Z4174 u14 14) u78 78),Z329,Z329⟩,⟨Z1316,(R (R Z5159 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨(R Z2997 u106 106),(R Z7671 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z541,Z4715,Z541,Z541⟩,⟨Z1445,Z5418,Z1445,Z1445⟩,⟨(R u45 Z2385 45),(R Z6672 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3259⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4890,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5859,Z1639,Z1639⟩,⟨(R u49 Z2589 49),(R Z6851 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R (R Z5100 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u40 Z2044 40),Z6220,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2828,Z7368,Z2828,Z2828⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),Z4318,(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1354,(R (R Z5186 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2273,(R Z6476 u88 88),Z2273,Z2273⟩,⟨(R Z3048 u124 124),Z7716,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z569,(R (R Z4755 u14 14) u78 78),Z569,Z569⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2473,(R Z6700 u64 64),Z2473,Z2473⟩,(R Z3313 u124 124)⟩,⟨⟨(R u84 Z925 84),(R (R Z4917 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z5986 u68 68),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2660,Z6930,Z2660,Z2660⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4011,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6291 u64 64),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u40 Z2859 40),(R Z7507 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4422,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1384,(R Z5237 u79 79),Z1384,Z1384⟩,⟨(R u45 Z2306 45),Z6528,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7784,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4775 u79 79),Z594,Z594⟩,⟨(R u29 Z1504 29),(R Z5633 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2510 113),(R Z6750 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨Z979,Z4955,Z979,Z979⟩,⟨(R u40 Z1824 40),(R (R Z6026 u64 64) u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2734,(R Z7083 u88 88),Z2734,Z2734⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),Z5027,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6092,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2777,(R Z7233 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4147 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R (R Z5143 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2220,Z6396,Z2220,Z2220⟩,⟨(R u60 Z2950 60),(R Z7636 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4595 u106 106),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1416,(R (R Z5292 u79 79) u106 106),Z1416,Z1416⟩,⟨(R u45 Z2330 45),Z6640,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,Z7846,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z784 16),Z4848,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1569 29),(R Z5769 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R (R Z6823 u68 68) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3829,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1139,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1139,Z1139⟩,⟨(R u103 Z2020 103),Z6164,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2805,(R Z7291 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4186 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1329,(R (R Z5164 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2246,Z6440,Z2246,Z2246⟩,⟨(R u60 Z3004 60),(R Z7678 u88 88),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z548,(R (R Z4733 u14 14) u78 78),Z548,Z548⟩,⟨(R u84 Z1453 84),Z5439,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2398 45),Z6680,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3292⟩,⟨⟨Z883,Z4903,Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5954 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R Z6863 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R (R Z5104 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u40 Z2048 40),Z6242,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u103 Z2832 103),Z7386,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u40 Z366 40),Z4334,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1358,(R Z5211 u79 79),Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6484 u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3055 60),Z7720,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z574,(R (R Z4759 u14 14) u78 78),Z574,Z574⟩,⟨(R u93 Z1491 93),Z5531,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6712 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3317⟩,⟨⟨Z934,(R Z4923 u79 79),Z934,Z934⟩,⟨Z1765,(R Z6002 u68 68),Z1765,Z1765⟩,⟨(R u84 Z2667 84),(R Z6973 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5123 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,(R Z6354 u88 88),Z2159,Z2159⟩,⟨Z2871,(R (R Z7511 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z420 1),Z4454,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1391,(R Z5243 u79 79),Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7789,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4800,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1527 93),Z5658,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R Z6757 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3370⟩,⟨⟨(R u84 Z1019 84),Z4964,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 Z1835 40),Z6038,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2750,(R Z7116 u88 88),Z2750,Z2750⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨(R u40 Z1940 40),Z6106,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2781,Z7241,Z2781,Z2781⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4155 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2225,(R Z6404 u88 88),Z2225,Z2225⟩,⟨(R u60 Z2962 60),(R Z7641 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z522,(R Z4651 u106 106),Z522,Z522⟩,⟨Z1425,(R (R Z5297 u79 79) u106 106),Z1425,Z1425⟩,⟨(R u45 Z2335 45),Z6654,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3233 u64 64),(R Z7851 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z794 16),Z4858,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1590 93),Z5785,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,(R (R Z6827 u68 68) u88 88),Z2575,Z2575⟩,Z3503⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨(R Z1143 u88 88),(R (R Z5090 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6182,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z7320 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z353,(R Z4210 u79 79),Z353,Z353⟩,⟨Z1341,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1341,Z1341⟩,⟨(R u60 Z2252 60),(R Z6450 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3018,(R Z7682 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z561 u79 79),Z4740,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1469 29),Z5460,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6684,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3299⟩,⟨⟨(R Z905 u20 20),(R (R Z4908 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5966 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6871 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,(R (R Z5109 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6258,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u40 Z2843 40),Z7393,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u16 Z370 16),Z4362,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1368,(R Z5217 u79 79),Z1368,Z1368⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6491 u64 64) u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3062 60),Z7725,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4764 u14 14) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1495 93),Z5550,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R Z6726 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩,⟨⟨(R Z957 u20 20),(R (R Z4930 u79 79) u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),(R Z6010 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2682 49),Z6987,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3617⟩⟩,⟨⟨⟨Z257,Z4119,Z257,Z257⟩,⟨Z1210,(R (R Z5128 u14 14) u78 78),Z1210,Z1210⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),Z7555,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5251 u79 79) u106 106),Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6588,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7822 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4804,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5688 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z6763 u64 64) u68 68),Z2522,Z2522⟩,Z3385⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4977,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u98 Z1846 98),(R Z6054 u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2762,Z7181,Z2762,Z2762⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,(R Z5005 u106 106),Z1042,Z1042⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨Z2770,(R Z7203 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z276,(R (R Z4135 u14 14) u78 78),Z276,Z276⟩,⟨(R Z1222 u20 20),(R (R Z5134 u14 14) u78 78),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2210,Z6382,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R Z7575 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4531,Z488,Z488⟩,⟨Z1408,(R Z5264 u79 79),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z6599 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),(R Z7832 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4816,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),Z5704,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R Z6777 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5062 u14 14) u78 78) u79 79),Z1114,Z1114⟩,⟨(R u98 Z1968 98),Z6142,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2786,Z7275,Z2786,Z2786⟩⟩,⟨⟨Z321,(R (R Z4169 u14 14) u78 78),Z321,Z321⟩,⟨Z1309,(R (R Z5155 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2236,Z6426,Z2236,Z2236⟩,⟨(R Z2994 u124 124),(R (R Z7659 u64 64) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z532,Z4679,Z532,Z532⟩,⟨(R u84 Z1441 84),(R Z5305 u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6666,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1620 16),(R Z5845 u106 106),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2586 49),(R (R Z6838 u64 64) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R Z5096 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u40 Z2041 40),Z6212,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2822,(R Z7341 u88 88),Z2822,Z2822⟩⟩,⟨⟨Z359,(R Z4247 u79 79),Z359,Z359⟩,⟨Z1350,(R (R Z5182 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u60 Z2261 60),(R Z6470 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3044,(R Z7704 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1484 93),Z5499,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u16 Z2448 16),Z6694,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3310⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u98 Z1754 98),(R Z5980 u68 68),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2628,(R (R Z6883 u64 64) u68 68),Z2628,Z2628⟩,Z3578⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3979 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1191,(R (R Z5115 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u109 Z2121 109),Z6280,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2852 40),(R Z7503 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4382,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1381,(R Z5229 u79 79),Z1381,Z1381⟩,⟨(R u45 Z2302 45),Z6514,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7776,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4772 u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6745 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩,⟨⟨(R u84 Z969 84),(R Z4936 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1815 u97 97),(R Z6020 u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2719 113),Z7029,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5019,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z7229 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z286,(R (R Z4143 u14 14) u78 78),Z286,Z286⟩,⟨Z1254,(R (R Z5139 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2215,Z6390,Z2215,Z2215⟩,⟨(R u113 Z2939 113),Z7625,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4583,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1412,(R Z5280 u79 79),Z1412,Z1412⟩,⟨(R u109 Z2326 109),Z6634,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R Z7841 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z750,Z4838,Z750,Z750⟩,⟨(R u29 Z1566 29),Z5746,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),(R Z6815 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R (R (R Z5067 u14 14) u78 78) u79 79),Z1121,Z1121⟩,⟨(R u103 Z2015 103),Z6156,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2794,(R Z7282 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4175 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,(R (R Z5160 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7673 u88 88),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z542,Z4718,Z542,Z542⟩,⟨(R u84 Z1447 84),Z5426,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2386 45),Z6674,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4894,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5864,Z1645,Z1645⟩,⟨(R u49 Z2590 49),(R Z6853 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1155,(R (R Z5101 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u40 Z2045 40),Z6228,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u103 Z2829 103),(R Z7369 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u40 Z363 40),Z4319,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1355,(R (R Z5188 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2275,(R Z6478 u88 88),Z2275,Z2275⟩,⟨(R Z3049 u124 124),(R Z7717 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4756 u14 14) u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),Z5522,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u104 104),Z6704,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3314⟩,⟨⟨Z926,(R (R Z4919 u14 14) u78 78),Z926,Z926⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5988 u68 68),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u84 Z2661 84),(R Z6947 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3593⟩⟩,⟨⟨⟨Z218,(R (R Z4050 u14 14) u78 78),Z218,Z218⟩,⟨(R Z1196 u88 88),(R (R (R Z5120 u14 14) u78 78) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2152,(R Z6292 u64 64),Z2152,Z2152⟩,⟨(R Z2862 u64 64),(R Z7508 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z4426,(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5238 u79 79),Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R Z6530 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7785,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z595,(R (R Z4777 u79 79) u106 106),Z595,Z595⟩,⟨(R u29 Z1505 29),Z5638,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R (R Z6752 u68 68) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3355⟩,⟨⟨Z980,Z4957,Z980,Z980⟩,⟨(R u40 Z1825 40),(R (R Z6028 u64 64) u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2737,(R Z7107 u88 88),Z2737,Z2737⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z5036 u106 106),Z1091,Z1091⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨Z2778,(R Z7234 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4150 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2222,(R Z6398 u64 64),Z2222,Z2222⟩,⟨(R u60 Z2958 60),(R Z7638 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z512,Z4599,Z512,Z512⟩,⟨(R u60 Z1417 60),(R (R Z5293 u79 79) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),Z6644,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,(R Z7847 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z785 16),Z4850,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1580 93),(R Z5772 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R Z6824 u68 68) u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z6170,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2808 u39 39),(R Z7308 u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4187 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1330,Z1330⟩,⟨(R u60 Z2248 60),Z6444,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3005 60),(R Z7679 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z554,(R Z4734 u79 79),Z554,Z554⟩,⟨(R u84 Z1456 84),Z5442,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2409 109),Z6681,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3293⟩,⟨⟨Z900,(R (R (R Z4904 u14 14) u78 78) u79 79),Z900,Z900⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5956 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R Z6864 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R (R Z5105 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u40 Z2049 40),Z6244,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u103 Z2833 103),(R Z7387 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4342 u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1359,(R Z5213 u79 79),Z1359,Z1359⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6486 u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3056 60),Z7721,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z575,(R (R (R Z4761 u14 14) u78 78) u106 106),Z575,Z575⟩,⟨(R u93 Z1492 93),Z5545,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6719 u68 68) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3318⟩,⟨⟨Z936,(R Z4925 u79 79),Z936,Z936⟩,⟨(R Z1787 u39 39),(R Z6004 u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u84 Z2670 84),(R Z6975 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4074,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R (R Z5125 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z2160 u34 34),(R Z6356 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2877,Z7534,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5245 u79 79),Z1392,Z1392⟩,⟨(R u109 Z2314 109),Z6582,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7818,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4801,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1528 93),Z5668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z6758 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3373⟩,⟨⟨(R u84 Z1024 84),Z4966,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u40 Z1836 40),Z6046,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2754,Z7165,Z2754,Z2754⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1102,Z1102⟩,⟨(R Z1949 u34 34),Z6118,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2782,Z7243,Z2782,Z2782⟩⟩,⟨⟨Z300,(R (R (R Z4162 u14 14) u78 78) u106 106),Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,Z6414,Z2229,Z2229⟩,⟨Z2965,(R (R Z7642 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z524,(R Z4659 u106 106),Z524,Z524⟩,⟨(R u60 Z1426 60),(R Z5298 u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),Z6656,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z7852 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z795 16),Z4862,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1592 93),Z5788,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),(R (R Z5091 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6184,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2818,Z7330,Z2818,Z2818⟩⟩,⟨⟨Z354,(R Z4219 u79 79),Z354,Z354⟩,⟨Z1344,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1344,Z1344⟩,⟨(R u60 Z2254 60),(R Z6458 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3037,(R (R Z7684 u64 64) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z562,Z4741,Z562,Z562⟩,⟨(R u29 Z1470 29),Z5469,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),(R Z6685 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3300⟩,⟨⟨(R Z906 u20 20),(R (R Z4909 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6872 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3570⟩⟩,⟨⟨⟨Z159,Z3884,Z159,Z159⟩,⟨Z1170,(R (R Z5110 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u40 (R Z2054 u39 39) 40),Z6270,(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨Z2844,Z7395,Z2844,Z2844⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),Z4366,(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1369,(R Z5218 u79 79),Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3066 60),(R Z7726 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z579,(R (R Z4766 u14 14) u78 78),Z579,Z579⟩,⟨(R u93 Z1496 93),Z5579,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),(R (R Z6736 u68 68) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3327⟩,⟨⟨(R Z959 u20 20),(R Z4931 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),(R Z6012 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2705,Z7003,Z2705,Z2705⟩,Z3618⟩⟩,⟨⟨⟨Z263,(R (R (R Z4122 u14 14) u78 78) u79 79),Z263,Z263⟩,⟨Z1211,(R (R Z5129 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2197,Z6374,Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u104 104),Z7559,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R Z5253 u79 79),Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6592,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z7824,Z3158,Z3158⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4808,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1535 93),Z5693,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z6767 u68 68) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3422⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4989,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u98 Z1847 98),Z6058,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2763,Z7183,Z2763,Z2763⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),Z5008,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z6080,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,Z7212,Z2771,Z2771⟩⟩,⟨⟨Z277,(R (R Z4138 u14 14) u78 78),Z277,Z277⟩,⟨(R Z1224 u20 20),(R (R Z5136 u14 14) u78 78),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2211,Z6384,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R Z7576 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,(R Z4563 u106 106),Z499,Z499⟩,⟨Z1409,(R Z5266 u79 79),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z6600 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z7833,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4827,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5710 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1116,Z1116⟩,⟨(R u98 Z1969 98),Z6146,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2787,Z7278,Z2787,Z2787⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4170 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1311,(R (R Z5156 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7668 u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z533,Z4687,Z533,Z533⟩,⟨Z1442,(R Z5306 u79 79),Z1442,Z1442⟩,⟨Z2382,Z6668,Z2382,Z2382⟩,Z3255⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4887 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),(R Z5848 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2587 49),(R Z6849 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1149,(R (R Z5097 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u40 Z2042 40),Z6214,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u103 Z2823 103),(R (R Z7342 u64 64) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4251 u79 79),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1351,(R (R Z5183 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u60 Z2262 60),(R Z6472 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3046 u124 124),Z7712,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z567,(R (R Z4753 u14 14) u78 78),Z567,Z567⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6696,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u84 Z923 84),(R (R Z4915 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 Z1757 98),(R (R Z5982 u68 68) u88 88),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u60 Z2645 60),(R Z6889 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3579⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3990,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1192,(R (R Z5116 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z6284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2853,(R Z7505 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4406,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1382,(R Z5230 u79 79),Z1382,Z1382⟩,⟨(R u45 Z2304 45),Z6522,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7781 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4773 u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),(R Z5610 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),(R Z6746 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R u84 Z970 84),Z4952,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,(R Z6022 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2720 113),(R Z7030 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),Z5020,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z7231 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z289,(R (R Z4145 u14 14) u78 78),Z289,Z289⟩,⟨(R u29 Z1255 29),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,Z6392,Z2217,Z2217⟩,⟨Z2942,Z7630,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u106 106),Z4586,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1413,(R Z5281 u79 79),Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6636,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R Z7842 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z782 16),Z4839,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1567 29),Z5748,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R (R Z6818 u68 68) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z6158,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,Z7285,Z2796,Z2796⟩⟩,⟨⟨Z332,(R (R Z4182 u14 14) u78 78),Z332,Z332⟩,⟨Z1322,(R (R Z5161 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2243,Z6436,Z2243,Z2243⟩,⟨Z2999,(R Z7674 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z546,Z4719,Z546,Z546⟩,⟨(R u84 Z1450 84),Z5427,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2394 45),Z6676,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4897,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5865,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z6854 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1157,(R (R Z5102 u14 14) u78 78),Z1157,Z1157⟩,⟨(R u40 Z2046 40),Z6238,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u103 Z2830 103),Z7381,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4322,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1356,(R (R Z5189 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2277,(R Z6480 u88 88),Z2277,Z2277⟩,⟨(R Z3050 u124 124),Z7718,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4757 u14 14) u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6708 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3315 u124 124)⟩,⟨⟨Z927,(R (R Z4920 u14 14) u78 78),Z927,Z927⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5994 u68 68),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u84 Z2664 84),Z6950,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4051 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R (R Z5121 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2157 u34 34),Z6350,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2867,(R Z7509 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4442 u106 106),Z406,Z406⟩,⟨Z1388,(R (R Z5240 u79 79) u106 106),Z1388,Z1388⟩,⟨(R u45 Z2310 45),(R Z6532 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7786 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z601,(R Z4782 u79 79),Z601,Z601⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),(R Z6753 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z988,(R Z4959 u106 106),Z988,Z988⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨Z2748,(R Z7111 u88 88),Z2748,Z2748⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5037 u106 106),Z1095,Z1095⟩,⟨(R u40 Z1927 40),Z6096,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2779,(R Z7235 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4151 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R Z6400 u64 64),Z2223,Z2223⟩,⟨(R u60 Z2959 60),(R Z7639 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z518,Z4615,Z518,Z518⟩,⟨(R u60 Z1420 60),(R (R Z5294 u79 79) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),(R Z6651 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,(R Z7848 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z786 16),Z4854,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1581 93),(R Z5773 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R (R Z6825 u68 68) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3854,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1141,(R (R Z5088 u14 14) u78 78),Z1141,Z1141⟩,⟨(R u103 Z2022 103),Z6172,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2810 u39 39),Z7318,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4202 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1333,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1333,Z1333⟩,⟨Z2249,(R Z6446 u64 64),Z2249,Z2249⟩,⟨(R u60 Z3006 60),(R Z7680 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4736,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1462 u124 124),Z5449,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6682,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3294⟩,⟨⟨Z901,(R (R Z4906 u14 14) u78 78),Z901,Z901⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5958 u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1165,(R (R Z5106 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u40 Z2050 40),(R Z6246 u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2835,Z7390,Z2835,Z2835⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),Z4350,(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1360,(R (R Z5215 u79 79) u106 106),Z1360,Z1360⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6488 u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3060 60),(R Z7722 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4762 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z5547,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6722 u68 68),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3319⟩,⟨⟨Z953,(R Z4926 u79 79),Z953,Z953⟩,⟨(R Z1788 u39 39),(R Z6006 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u84 Z2673 84),(R Z6977 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3615⟩⟩,⟨⟨⟨Z244,(R Z4095 u106 106),Z244,Z244⟩,⟨Z1204,(R (R Z5126 u14 14) u78 78),Z1204,Z1204⟩,⟨(R Z2161 u34 34),Z6358,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R Z2887 u104 104),Z7547,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5247 u79 79),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6584,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7820,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),Z4802,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1530 93),Z5670,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),(R Z6759 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3375⟩,⟨⟨(R u84 Z1030 84),Z4968,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u40 Z1837 40),Z6048,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2756,(R Z7176 u88 88),Z2756,Z2756⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1107,Z1107⟩,⟨(R u98 Z1956 98),(R Z6122 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2783,Z7245,Z2783,Z2783⟩⟩,⟨⟨Z308,(R (R (R Z4163 u14 14) u78 78) u106 106),Z308,Z308⟩,⟨(R u93 Z1299 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z2979,(R Z7654 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z525,(R Z4666 u106 106),Z525,Z525⟩,⟨(R u60 Z1429 60),(R Z5299 u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z796 16),Z4864,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1594 93),Z5807,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R Z6832 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R (R Z5092 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6186 u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z7332 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z356,(R (R Z4227 u79 79) u106 106),Z356,Z356⟩,⟨Z1347,(R (R Z5178 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u60 Z2256 60),(R Z6460 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3038,(R Z7685 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z563 u79 79),(R Z4744 u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1473 29),Z5472,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6687 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3304⟩,⟨⟨(R Z907 u20 20),(R (R Z4910 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5974 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1172,(R (R Z5111 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u40 (R Z2055 u39 39) 40),Z6272,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R u40 Z2846 40),(R Z7397 u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 Z372 40),Z4370,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1370,(R Z5220 u79 79),Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z6500,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3067 60),Z7730,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z580,(R (R Z4767 u14 14) u78 78),Z580,Z580⟩,⟨(R u93 Z1497 93),Z5593,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),(R Z6737 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3333⟩,⟨⟨(R Z960 u20 20),(R Z4932 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1798 103),(R Z6014 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),Z7004,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩⟩,⟨⟨⟨Z266,(R (R (R Z4123 u14 14) u78 78) u79 79),Z266,Z266⟩,⟨Z1216,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1216,Z1216⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7560 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4510,Z455,Z455⟩,⟨Z1403,(R Z5254 u79 79),Z1403,Z1403⟩,⟨(R u109 Z2319 109),Z6594,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),Z7825,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,Z4809,Z618,Z618⟩,⟨Z1553,Z5694,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6772 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3424⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4993,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1852,Z6066,Z1852,Z1852⟩,⟨Z2764,Z7185,Z2764,Z2764⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1057 29),(R Z5014 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1880 45),Z6082,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2772,(R Z7214 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z283,(R (R Z4139 u14 14) u78 78),Z283,Z283⟩,⟨(R Z1226 u20 20),(R (R Z5137 u14 14) u78 78),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2212,Z6386,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4567,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1410,(R Z5267 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,Z7835,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4831 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5734 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1117,Z1117⟩,⟨Z1970,Z6150,Z1970,Z1970⟩,⟨Z2789,Z7280,Z2789,Z2789⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4171 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1315,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1315,Z1315⟩,⟨Z2238,Z6430,Z2238,Z2238⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7670 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z536,Z4691,Z536,Z536⟩,⟨(R u84 Z1444 84),(R Z5308 u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2383 45),(R Z6670 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1628 u64 64),Z5856,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2588 49),(R Z6850 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1152,(R (R Z5098 u14 14) u78 78),Z1152,Z1152⟩,⟨(R u40 Z2043 40),Z6218,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u103 Z2827 103),Z7351,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z361 16),Z4314,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1353,(R (R Z5185 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2264,(R Z6474 u88 88),Z2264,Z2264⟩,⟨(R Z3047 u124 124),Z7715,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z568,(R (R Z4754 u14 14) u78 78),Z568,Z568⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2467,(R Z6698 u64 64),Z2467,Z2467⟩,(R Z3312 u124 124)⟩,⟨⟨(R u84 Z924 84),(R (R Z4916 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R Z5984 u68 68) u88 88),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R Z2651 u20 20),Z6927,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3589⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4006,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1193,(R (R Z5117 u14 14) u78 78),Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6288,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2856 40),(R Z7506 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4418,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R Z5236 u79 79),Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z6524,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7782,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4774 u79 79),Z585,Z585⟩,⟨(R u29 Z1502 29),Z5615,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),(R Z6748 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨(R u84 Z971 84),Z4953,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1823 40),(R Z6024 u68 68),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2731,Z7066,Z2731,Z2731⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z5022 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6090,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R Z7232 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z292,(R (R Z4146 u14 14) u78 78),Z292,Z292⟩,⟨(R u29 Z1260 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2219,Z6394,Z2219,Z2219⟩,⟨Z2946,(R Z7631 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4587,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1414,(R Z5283 u79 79),Z1414,Z1414⟩,⟨Z2329,Z6638,Z2329,Z2329⟩,⟨Z3207,Z7844,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z783 16),Z4844,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1568 29),(R Z5754 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z6822 u68 68) u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R (R (R Z5069 u14 14) u78 78) u79 79),Z1131,Z1131⟩,⟨(R u103 Z2019 103),Z6162,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,(R Z7286 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4183 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,(R (R Z5163 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u60 Z2245 60),Z6438,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3000 60),(R (R Z7677 u64 64) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z547,Z4731,Z547,Z547⟩,⟨Z1451,Z5438,Z1451,Z1451⟩,⟨(R u45 Z2395 45),Z6678,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4899,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5935,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z5103 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u40 Z2047 40),Z6240,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2831,Z7383,Z2831,Z2831⟩⟩,⟨⟨Z365,Z4330,Z365,Z365⟩,⟨Z1357,(R (R Z5192 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2286,(R Z6482 u88 88),Z2286,Z2286⟩,⟨(R u60 Z3054 60),Z7719,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z573,(R (R Z4758 u14 14) u78 78),Z573,Z573⟩,⟨(R u93 Z1490 93),Z5528,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),(R Z6709 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3316 u124 124)⟩,⟨⟨Z928,(R Z4922 u79 79),Z928,Z928⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5996 u68 68),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2666,Z6952,Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),(R (R Z5122 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2158 u34 34),Z6352,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2868,(R Z7510 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R Z5242 u79 79),Z1389,Z1389⟩,⟨(R u45 Z2312 45),Z6578,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7788,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z607,(R Z4783 u79 79),Z607,Z607⟩,⟨(R u29 Z1509 29),Z5646,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),(R Z6755 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3359⟩,⟨⟨(R u84 Z1017 84),Z4962,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,Z6034,Z1828,Z1828⟩,⟨Z2749,(R Z7115 u88 88),Z2749,Z2749⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,(R Z5040 u106 106),Z1096,Z1096⟩,⟨(R u40 Z1928 40),(R Z6098 u64 64),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2780,(R (R Z7237 u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4154 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R Z6402 u88 88),Z2224,Z2224⟩,⟨(R u60 Z2961 60),(R Z7640 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z519,Z4619,Z519,Z519⟩,⟨(R u60 Z1423 60),(R (R Z5296 u79 79) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2334 45),(R Z6652 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7849,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4857,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1583 93),Z5781,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6826 u68 68) u88 88),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3858,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1142 u88 88),(R (R Z5089 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),Z6178,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2815,(R Z7319 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z347 u79 79),(R Z4209 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1335,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1335,Z1335⟩,⟨(R u60 Z2250 60),(R Z6448 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3009 60),(R (R Z7681 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4739,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6683,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3298⟩,⟨⟨(R Z904 u20 20),(R (R Z4907 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5962 u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6869 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1167,Z1167⟩,⟨(R u40 (R Z2052 u39 39) 40),(R Z6248 u88 88),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2840,(R Z7391 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u40 Z369 40),Z4354,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1363,(R Z5216 u79 79),Z1363,Z1363⟩,⟨(R Z2293 u124 124),(R (R Z6490 u64 64) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u60 Z3061 60),Z7723,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4763 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),Z5549,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z6725 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3320⟩,⟨⟨Z954,(R Z4928 u79 79),Z954,Z954⟩,⟨Z1789,(R Z6008 u68 68),Z1789,Z1789⟩,⟨(R Z2675 u124 124),(R Z6980 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z4114,Z247,Z247⟩,⟨Z1205,(R (R Z5127 u14 14) u78 78),Z1205,Z1205⟩,⟨(R Z2162 u34 34),Z6366,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2888 u88 88),Z7552,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4475,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5249 u79 79),Z1395,Z1395⟩,⟨(R u109 Z2316 109),Z6586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7821,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z615 u68 68),Z4803,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1531 93),Z5671,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6761 u68 68),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3382⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4974,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨Z2757,Z7179,Z2757,Z2757⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3795,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1108,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1108,Z1108⟩,⟨(R u98 Z1957 98),(R Z6124 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2784,Z7246,Z2784,Z2784⟩⟩,⟨⟨Z314,(R (R Z4166 u14 14) u78 78),Z314,Z314⟩,⟨Z1304,(R (R Z5152 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2231,Z6422,Z2231,Z2231⟩,⟨Z2990,(R Z7655 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z528,(R Z4667 u106 106),Z528,Z528⟩,⟨(R u60 Z1432 60),(R Z5302 u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2358 109),Z6660,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3237⟩,⟨⟨(R u16 Z797 16),Z4871,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,Z5809,Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6834 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,(R (R Z5093 u14 14) u78 78),Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u104 104),Z6206,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2820,(R Z7336 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u40 Z357 40),(R Z4231 u79 79),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1348,(R (R Z5179 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u60 Z2258 60),(R Z6466 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3042,(R (R Z7686 u64 64) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z564 u79 79),Z4747,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z6690,Z2435,Z2435⟩,Z3305⟩,⟨⟨(R u84 Z920 84),(R (R Z4911 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 Z1750 98),(R Z5976 u68 68),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2616 113),(R Z6876 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3574⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨Z1186,(R (R Z5113 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u40 Z2056 40),Z6274,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2847,(R Z7489 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),Z4374,(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1374,(R Z5224 u79 79),Z1374,Z1374⟩,⟨(R u45 Z2299 45),Z6506,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3068 60),(R Z7731 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z581,(R Z4770 u79 79),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5601 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),(R Z6741 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3335⟩,⟨⟨(R u84 Z967 84),(R Z4933 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),(R Z6016 u68 68),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2713 113),Z7017,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩⟩,⟨⟨⟨Z270,(R (R Z4130 u14 14) u78 78),Z270,Z270⟩,⟨Z1217,(R (R Z5132 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2199,Z6378,Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7565 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R Z4527 u106 106),Z459,Z459⟩,⟨Z1406,(R Z5257 u79 79),Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z7830,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4811,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5700,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z6774 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3427⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4997,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u98 Z1858 98),Z6068,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2768,Z7186,Z2768,Z2768⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32543 ok32543)
