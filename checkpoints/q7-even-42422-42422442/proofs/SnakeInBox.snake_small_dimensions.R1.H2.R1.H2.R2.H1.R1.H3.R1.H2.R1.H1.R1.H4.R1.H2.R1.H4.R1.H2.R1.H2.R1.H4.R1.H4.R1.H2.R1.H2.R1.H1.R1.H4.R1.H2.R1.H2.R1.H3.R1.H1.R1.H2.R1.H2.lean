import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 1008898685709058088) (lf 99517145063557) (lf 99517145063557)) (node (lf 6912794631) (lf 1130511268542185492) (lf 6912794631) (lf 6912794631)) (node (lf 7315693605) (lf 8560036937906308562980) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135173) (lf 3162487) (lf 13490135173) (lf 13490135173)) (node (lf 130303739125901) (lf 9297978754052024352796) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1130534361507938372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 7305793459875714990136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 13087653934) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 7379508371979579588652) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 8707800028486463782924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664330421) (lf 9076861061328427384936) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893319) (lf 963853892805378064) (lf 10268893319) (lf 10268893319)) (node (lf 1548467) (lf 139650191573046) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 8781397859094644441110) (lf 15101305045) (lf 15101305045)) (lf 9445881521099733975230))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 954862087250280500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 1130534358420930582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1153029267752779812) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 7449468967) (lf 9298113862040845713436) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 1130537660848177232) (lf 5436448785) (lf 5436448785)) (node (lf 8523735143) (lf 1153051259327840312) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7822320301741961707564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 7305793436785970806798) (lf 135804116164807) (lf 135804116164807)) (lf 17114783927)) (node (node (lf 101165338640532) (lf 7379472327789397770256) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107741) (lf 139651667968076) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 9076861016248450646038) (lf 8523604055) (lf 8523604055)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 1144024266716463176) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 1130511269615927332) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 1153052357497307172) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 1008913528579162128) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485289) (lf 7379508369780556333096) (lf 3154485289) (lf 3154485289)) (node (lf 123709085556881) (lf 1130538762373087342) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315726417) (lf 9076734940747651481668) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108257235091) (lf 16913031292) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256201) (lf 6125057704176870785044) (lf 6510256201) (lf 6510256201)) (lf 1153056760913526968)) (node (node (lf 120956816359564) (lf 109960827043856) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114325167) (lf 9298113888429124780108) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 891820483057057824) (lf 140752589668572) (lf 140752589668572)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 6715389547731715719196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 112713566560397) (lf 1130538757541249062) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 8707755006783841157158) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 900812295390167080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 7822320299542938452008) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 140746883858444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798452) (lf 1153049061244076102) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7822230220957885309074) (lf 963886881576763476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974313) (lf 123157382692916) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 8560226080294565445652) (lf 2056415) (lf 2056415)) (lf 114852565098911132447113276)) (node (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1130538755796418572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1098992666072973344) (lf 1990887) (lf 1990887)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3506491) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 918828892184739884) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 1130533258775068692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 1153012775078117412) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490266257) (lf 3342711) (lf 13490266257) (lf 13490266257)) (node (lf 130304812884109) (lf 116558702215196) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747471) (lf 1130517868967493702) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930598572) (lf 7674737348549831868472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2214731789) (lf 12080144436) (lf 2214731789) (lf 2214731789)) (node (lf 134702322573477) (lf 7527091331768779194412) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 1153051256375050252) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260727) (lf 1153055660864077932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118207768879239) (lf 6641530507245635469328) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 9298113876334496874550) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 8781478923887937257494) (lf 14832804045) (lf 14832804045)) (lf 141304359002337))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 1008906382290452534) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 137999849668640) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 9076689887159191650340) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 6641602578033813061672) (lf 96218744414351) (lf 96218744414351)) (node (lf 794705) (lf 1130533264412213352) (lf 794705) (lf 794705)) (node (lf 139654017663206) (lf 9076897063737167347768) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161436819) (lf 14227767331) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 9298113870836938735660) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1153030365788028942) (lf 122609976533143) (lf 122609976533143)) (lf 9372058511608756486326)) (node (node (lf 33537319477261) (lf 9371720687753653223440) (lf 33537319477261) (lf 33537319477261)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1044925280483049504) (lf 1843423) (lf 1843423)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 1144026465739718732) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162629) (lf 1130534359360454692) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 109964250251336) (lf 86321394720901) (lf 86321394720901)) (node (lf 385065) (lf 100066832859176) (lf 385065) (lf 385065)) (node (lf 114912656949392) (lf 140754334679156) (lf 114912656949392) (lf 114912656949392)) (node (lf 1657385143260479568) (lf 9076861041537218084932) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 86321931657349) (lf 918844288233209928) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 7527172397661583638574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 189122443133000) (lf 1153011674492731412) (lf 189122443133000) (lf 189122443133000)) (lf 140753864818872)) (node (node (lf 12819030159) (lf 123154966773776) (lf 12819030159) (lf 12819030159)) (node (lf 581699) (lf 9372081013107238862932) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1098986069003108384) (lf 843877) (lf 843877)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1130512370469748792) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 1153030367398641702) (lf 8389501035) (lf 8389501035))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 7822338313941447966760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933397) (lf 1153011673955860492) (lf 5704933397) (lf 5704933397)) (node (lf 16980549875) (lf 1153055658313941062) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 1135030264486920288) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 9298059832039456702516) (lf 12416639145) (lf 12416639145)) (node (lf 1126021967398977738) (lf 9003083046053221351444) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9445872513900345131196)) (node (node (lf 1400995) (lf 918820096091717660) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1130494775464869902) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 140753058463776) (lf 1925315) (lf 1925315)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1135001674298916908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 140754333892628) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8560118002699601379364) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294115606660) (lf 3375485) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 1062952877763674252) (lf 139648446742556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920481182422974478) (lf 1130537660177088582) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1957999) (lf 9002902921859335503928) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 1008913530995081268) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667591) (lf 1107963581577822222) (lf 7986667591) (lf 7986667591)) (lf 13798732086116386258998)) (node (node (lf 12282159239) (lf 6641584550441164013584) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 117661166649416) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 8560172038198548529174) (lf 14832738461) (lf 14832738461)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 14362542166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 138004279394336) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 8781587017975575740452) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 83572547674128) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 7822194198753371848744) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 140754334580840) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 8707755023276515573828) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004465157) (lf 14362001443) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 9076861011850404134926) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249001705)) (node (node (lf 85837127537679366701088780) (lf 7527055287578597376016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 936839987327189024) (lf 1843297) (lf 1843297)) (lf 3260685))) (node (node (node (lf 4764852231) (lf 3539291) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 1144031963297857622) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 1130504672680280102) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 9076626837863919976486) (lf 15638257833) (lf 15638257833))) (node (node (lf 112710479126669) (lf 138551552573564) (lf 112710479126669) (lf 112710479126669)) (node (lf 368657) (lf 109962437656616) (lf 368657) (lf 368657)) (node (lf 1728595) (lf 7305577262904345001996) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 8707800060372300988486) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 1135017070347386952) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 9371909855430677545006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 9076545763175022510100) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 14899724438) (lf 7896107262643771342864) (lf 14899724438) (lf 14899724438)) (node (lf 1630403) (lf 1130493675819008012) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1044943972181000224) (lf 942183) (lf 942183)) (lf 3522845))) (node (node (node (lf 13490069639) (lf 3285391) (lf 13490069639) (lf 13490069639)) (node (lf 1417261) (lf 7527055294175667142684) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1130534360702631992) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 1153035864956862502) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956875) (lf 11543273516) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 9298113868637915480104) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 1153022669072302092) (lf 5704818709) (lf 5704818709)) (node (lf 16980549861) (lf 8781713142954398154832) (lf 16980549861) (lf 16980549861))) (node (node (lf 1252047976952643590) (lf 756688309945958416) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416622745) (lf 9298113875234985246772) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 1107967979624333334) (lf 8389402717) (lf 8389402717)) (lf 2089087)) (node (node (lf 88253503491431971867082756) (lf 1144000077460652060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1130531059349127182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 1108016358136594464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 918829991696367662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 1130511268676403222) (lf 5436416071) (lf 5436416071)) (node (lf 16443547813) (lf 7305793448880598712356) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 7896125283639350624284) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1130531063778312272) (lf 1712209) (lf 1712209)) (node (lf 1040495) (lf 9002947957855609290808) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 900819991971561526) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 123156845821996) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 7305658328797149446158) (lf 47834326425623) (lf 47834326425623)) (lf 16577880279)) (node (node (lf 10268893333) (lf 7895963147455695224848) (lf 10268893333) (lf 10268893333)) (node (lf 4094074909) (lf 116561923440716) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1153030366324899862) (lf 6510338135) (lf 6510338135)) (lf 3285391))) (node (node (node (lf 1220741) (lf 3424597) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 954873082366558280) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 138005219033120) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 8781695104366632828964) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 95668786282536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 1108015258960576620) (lf 53331750363153) (lf 53331750363153)) (node (lf 909421) (lf 8560226106682844512324) (lf 909421) (lf 909421))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 9371765740242601426990) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 936830091722489876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248985273)) (node (node (lf 103914386137229) (lf 7822230214356251344912) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 9371900862525073948744) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 882806686598234144) (lf 141302345490641) (lf 141302345490641)) (lf 3178773))) (node (node (node (lf 1171591) (lf 3490145) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 92369446043676) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 1130531060959739942) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1049465172316979368) (lf 8560172046994641551398) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 918820090991370268) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 123156577386536) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 738667307118886924) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8707908146763358076998) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 1008918477656555596) (lf 117110136348821) (lf 117110136348821)) (node (lf 171527639580724) (lf 109963242962996) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810635) (lf 7305793440084505690132) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 158331889221648) (lf 9298077826646756917264) (lf 158331889221648) (lf 158331889221648)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 140750776483872) (lf 1990885) (lf 1990885)) (lf 3277089))) (node (node (node (lf 10268844165) (lf 3195253) (lf 10268844165) (lf 10268844165)) (node (lf 7315234829) (lf 100066027552796) (lf 7315234829) (lf 7315234829)) (node (lf 8117504253868195217548) (lf 1130512371275055172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 1153051258119880742) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 1008900885470511148) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 8560181039900245147660) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 1153052360450097232) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777044238822162438) (lf 10201726992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007677) (lf 116560447045686) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 9076536757075279380502) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 88255274414894044026257412) (lf 900812294651969576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1130485979774369812) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 140753998102560) (lf 7047258181) (lf 7047258181)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 810742501127651372) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1130512368053829652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 8781397866791225835556) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490266245) (lf 3252619) (lf 13490266245) (lf 13490266245)) (node (lf 103915460010125) (lf 9371765730346996776988) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436432455) (lf 1130537660042870852) (lf 5436432455) (lf 5436432455)) (node (lf 130307497500845) (lf 7674728341350577111096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1140973581) (lf 954870335063883822) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 7822230229749414133804) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 8781587004781436207116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134705544077493) (lf 9076870070726705397868) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282175639) (lf 1143997877900525584) (lf 12282175639) (lf 12282175639)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 9076545764274534137878) (lf 15101305037) (lf 15101305037)) (lf 9445881521099197104318))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 963869286505037876) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028805) (lf 1130537656955863062) (lf 7047028805) (lf 7047028805)) (node (lf 7986815079) (lf 7674737337554715590692) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 4228243471) (lf 9371900838335818137628) (lf 4228243471) (lf 4228243471)) (node (lf 6510223433) (lf 1130538760359821392) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 9003083065844430651448) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 13691543628) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7896107278036934131756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1153029266276384782) (lf 118211661586583) (lf 118211661586583)) (lf 16577781975)) (node (node (lf 237595) (lf 7527046280379342618640) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 1040479) (lf 747687700647411744) (lf 1040479) (lf 1040479)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3277145) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 954875281389813836) (lf 7046766631) (lf 7046766631)) (node (lf 1053954476615417994) (lf 1130512369127571492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781927) (lf 1153055656032239652) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 1335448) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154485265) (lf 7527082322370501181480) (lf 3154485265) (lf 3154485265)) (node (lf 123709085524113) (lf 140754334629998) (lf 123709085524113) (lf 123709085524113)) (node (lf 893033) (lf 1153035866970128452) (lf 893033) (lf 893033))) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 123156980039726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054145634376) (lf 7231862348601457147924) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 140753999134904)) (node (node (lf 120958896808084) (lf 112159850332176) (lf 120958896808084) (lf 120958896808084)) (node (lf 2089151) (lf 9371900864724097204300) (lf 2089151) (lf 2089151)) (node (lf 1153045214564942032) (lf 936856480001851424) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293463))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871693) (lf 140748628738075) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 8781541983078813581350) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582794) (lf 918826688060915747) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 7896107275837910876200) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7305649320498383061004) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781667380) (lf 9076861042636729712710) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7822230218758660702340) (lf 1008922877850550356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 8781587009179482718228) (lf 1728715) (lf 1728715)) (lf 141304224719085)) (node (node (lf 352291) (lf 756690509506084892) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 140754333827084) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1107999865461932064) (lf 1892547) (lf 1892547)) (lf 3309861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 954857689203769388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1130534358286712852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 7231952429390097743908) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490266265) (lf 3449251) (lf 13490266265) (lf 13490266265)) (node (lf 846771849111306380) (lf 117658213859356) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 1130531063107223622) (lf 7449665551) (lf 7449665551)) (node (lf 1067481769849749676) (lf 8560181064089500958776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957261) (lf 900818886352863267) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573461) (lf 7822239236948668891180) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1153055654421626892) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 1153055660998295662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118209782161559) (lf 85771570872336) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 8265105215404137693238) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 9076626829067826954262) (lf 16980353237) (lf 16980353237)) (lf 17249067233))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 13423018056) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 138001863180320) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 1153030367264423972) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 6715389554328785485864) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 1130534363923857512) (lf 6510223377) (lf 6510223377)) (node (lf 1144045712696983726) (lf 1153055657374416952) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 945853788350218387) (lf 14228414548) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772698647) (lf 9371900847131911159852) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 8707800029585975410702) (lf 135804653068439) (lf 135804653068439)) (lf 17249001717)) (node (node (lf 51129505521677) (lf 6715398548333900709904) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091053) (lf 123159664394326) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1107975676205760544) (lf 17114587351) (lf 17114587351)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 1135023664531472468) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1130537657895387172) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 8707691956389057855526) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 112163273506892) (lf 95117487743109) (lf 95117487743109)) (node (lf 385041) (lf 7379517376979811090472) (lf 385041) (lf 385041)) (node (lf 123159329734800) (lf 140754334695542) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986913395) (lf 1153051260133146692) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339658901) (lf 954873085252239432) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 7822320302841473335342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 189122443116616) (lf 6789149498030877360148) (lf 189122443116616) (lf 189122443116616)) (lf 2056315)) (node (node (lf 14966513807) (lf 138548129792016) (lf 14966513807) (lf 14966513807)) (node (lf 614467) (lf 137998775836694) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1107993268392067104) (lf 942181) (lf 942181)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3260777) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 9371720694350722990108) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 1130517868027969592) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 8560226090190170095654) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973575) (lf 963877533915988008) (lf 1140973575) (lf 1140973575)) (node (lf 1482805) (lf 9298077839840896450600) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 7305658327697637818380) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662549) (lf 8707908152260916215888) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832446984211) (lf 1144037463741677664) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639129) (lf 9371846808334429126708) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 9076897043945958047764) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 1466531) (lf 954848893110747164) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1130504671069667342) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1071986461069115424) (lf 1925283) (lf 1925283)) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1144008873553674284) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1130493676490096662) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 9002839860469435924516) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652477572) (lf 3391869) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 8707709974640019669132) (lf 7896107269240841109532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054862) (lf 1130538759688732742) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 909419) (lf 9076689898154307928120) (lf 909419) (lf 909419))) (node (node (lf 14026940557) (lf 12215148598) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839052823) (lf 140747018076174) (lf 5839052823) (lf 5839052823)) (lf 13798700558169410289718)) (node (node (lf 14429642887) (lf 6715371526736136437776) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 123158724870216) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353181) (lf 1153029266813255702) (lf 16980353181) (lf 16980353181)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 15033630816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 138004682096672) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 83572547936272) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 7895981175048344272936) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1130534364192292972) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983726) (lf 8781541999571487998020) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7379517380278345973806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 1153052356020912142) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249001657)) (node (node (lf 85837127663781805736280084) (lf 7822203192758487072784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 139653010145376) (lf 4228309039) (lf 4228309039)) (node (lf 6510338081) (lf 1044926379994693664) (lf 6510338081) (lf 6510338081)) (lf 3293453))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 12416524455) (lf 1135030261601239136) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 1130511269750145062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 1153022670817132582) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552868493) (lf 10940022812) (lf 112711552868493) (lf 112711552868493)) (node (lf 335889) (lf 112161460944936) (lf 335889) (lf 335889)) (node (lf 5839167571) (lf 9002677717688710758412) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 9002947965552190685254) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 1144024269602144328) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 7231952420594004721684) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089211)) (node (node (lf 14899724430) (lf 8265042144118633463824) (lf 14899724430) (lf 14899724430)) (node (lf 1663171) (lf 1130494775330652172) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1071965570347876384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178785))) (node (node (node (lf 11342651527) (lf 3408241) (lf 11342651527) (lf 11342651527)) (node (lf 3020251149) (lf 7822203199355556839452) (lf 3020251149) (lf 3020251149)) (node (lf 121509793800333) (lf 1130537659237564472) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 8781695105466144456742) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 9371900844932887904296) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 7305793435686459179020) (lf 7852433429) (lf 7852433429)) (node (lf 16980549845) (lf 9003074071839315427408) (lf 16980549845) (lf 16980549845))) (node (node (lf 1252047979033059346) (lf 774702708455473168) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12416524441) (lf 9371909858729212428340) (lf 12416524441) (lf 12416524441)) (node (lf 6510321693) (lf 140747554947094) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529118)) (node (node (lf 88255274414894044227608610) (lf 774711505085366312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 1130534357884059662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 140753461166112) (lf 1876069) (lf 1876069)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 954858788715397166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874311) (lf 1130512368188047382) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 7674728330355460833316) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 3154468879) (lf 9298077833243826683932) (lf 3154468879) (lf 3154468879)) (node (lf 5436448841) (lf 1130533262801600592) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 9076734934150581715000) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422740499) (lf 13422362659) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641372183) (lf 7305739393590442262542) (lf 52232641372183) (lf 52232641372183)) (lf 16577880247)) (node (node (lf 101715094462613) (lf 9371702673355143708688) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 117661435084876) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 9076734915458884042774) (lf 794719) (lf 794719)) (lf 3293443))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 963880281621315656) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249747652) (lf 17181925408) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 1153049058962374692) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136398098436) (lf 13087408144) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071961176664260750) (lf 7379481348182792060968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 1130538762238869612) (lf 6510223377) (lf 6510223377)) (node (lf 7449944145) (lf 8707800059272789360708) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182981059645553156100) (lf 15033983072) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015777091751) (lf 109962840309806) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272597) (lf 1098959680723746836) (lf 6510272597) (lf 6510272597)) (lf 16443580601)) (node (node (lf 121508719730837) (lf 100065222246416) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 9298122893429356281928) (lf 1564855) (lf 1564855)) (node (lf 141302345474257) (lf 891813885987192864) (lf 141302345474257) (lf 141302345474257)) (lf 3195157))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 128105521160357) (lf 7527028272577902870556) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082885) (lf 1130533259983028262) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 1153029267886997542) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 819747502097350696) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 138549740404776) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 882782497342226444) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 8781695123058330501190) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136283269) (lf 1008918479804039244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423445291048) (lf 112162266251316) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 2056413) (lf 8560172037099036901396) (lf 2056413) (lf 2056413)) (lf 14020088513050675347548)) (node (node (lf 1297089471455658000) (lf 9371864802941729341456) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 97926681115943860034904130) (lf 1130531059214909452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 1044949469739221024) (lf 1876163) (lf 1876163)) (lf 3178789))) (node (node (node (lf 11342585989) (lf 3277173) (lf 11342585989) (lf 11342585989)) (node (lf 59926403915789) (lf 7527091322972686172188) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 1130517868833275972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 9076870032243798425638) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 1008913530458210348) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 7895990184446622285868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 8781541968785162420236) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 1153055658985029712) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 900803498022076432) (lf 10268893331) (lf 10268893331)) (node (lf 516123) (lf 117659958689846) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 1153011674626949142) (lf 8389369933) (lf 8389369933)) (lf 141304358953199)) (node (node (lf 99517413531813) (lf 918826693161484328) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 1130493676355878932) (lf 5839069255) (lf 5839069255)) (node (lf 7047258149) (lf 6789149506826970382372) (lf 7047258149) (lf 7047258149)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 99517413499013) (lf 11543969836) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 1130517865612050452) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 9002758795676143108132) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342651537) (lf 3277175) (lf 11342651537) (lf 11342651537)) (node (lf 130304812884133) (lf 109961632350236) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 1130538759554515012) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 8560172056890246201400) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214731791) (lf 819754099167117364) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025331) (lf 9371756731943835041836) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098995421161226388) (lf 9076734909961325903884) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298262528114529304756) (lf 1153052362329145452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429659287) (lf 6346382602065745772560) (lf 14429659287) (lf 14429659287)) (node (lf 2056381) (lf 9371846809433940754486) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 7305739397988488773654) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 96218610196615) (lf 12215058486) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094345) (lf 1130538756467507222) (lf 7047094345) (lf 7047094345)) (node (lf 7047274567) (lf 8560181053094384680996) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 7449468943) (lf 9371909845535072895004) (lf 7449468943) (lf 7449468943)) (node (lf 663625) (lf 140751447654427) (lf 663625) (lf 663625)) (node (lf 140203773485231) (lf 9076870042139403075640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 13690830915) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 7896125292435443646508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 7674737325460087685134) (lf 135804116164759) (lf 135804116164759)) (lf 16577781943)) (node (node (lf 1286173) (lf 7822194185559232315408) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 123159530176596) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 891802890870751264) (lf 15101321431) (lf 15101321431)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3293529) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 1008918476918358092) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1130531060825522212) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 7305739406784581795878) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 1245251) (lf 112710479093899) (lf 112710479093899)) (node (lf 385069) (lf 7822230227550390878248) (lf 385069) (lf 385069)) (node (lf 123159329734856) (lf 1130538762775740532) (lf 123159329734856) (lf 123159329734856)) (node (lf 893009) (lf 8707908145663846449220) (lf 893009) (lf 893009))) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 138550143057966) (lf 135801968418967) (lf 135801968418967)) (node (lf 189122443133012) (lf 7674584206371291693076) (lf 189122443133012) (lf 189122443133012)) (lf 135256306679992)) (node (node (lf 120958896808076) (lf 116557896908816) (lf 120958896808076) (lf 120958896808076)) (node (lf 1597507) (lf 9371909871923351961676) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 1044942872669356064) (lf 140752589668560) (lf 140752589668560)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 140754334040102) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 9002902911963730853926) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980775231620) (lf 918841537642201128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 9298059825442386935848) (lf 16308953267) (lf 16308953267)) (node (lf 5704933445) (lf 7674584201973245181964) (lf 5704933445) (lf 5704933445)) (node (lf 13724904574675183108148) (lf 1153051260267364422) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 1008923977362178134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1153035863748902932) (lf 2056403) (lf 2056403)) (lf 141304224653533)) (node (node (lf 1351843) (lf 774704908015599644) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1130485979371716622) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 140751447654432) (lf 1892515) (lf 1892515)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 963864888458526764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1130537656821645332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 7305739405685070168100) (lf 15638241477) (lf 15638241477))) (node (node (lf 756688309946728580) (lf 3187075) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1062952877763674276) (lf 123155772080156) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054918) (lf 1130533262130511942) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1135037413930401964) (lf 8707755016679445807160) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5436088337) (lf 954862087988478004) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 7896026213243641315372) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151175) (lf 7674512145478718750734) (lf 5839151175) (lf 5839151175)) (lf 69826975031351)) (node (node (lf 12282159251) (lf 7379400270195359711248) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 112163608428616) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 1153022669743390742) (lf 14832803997) (lf 14832803997)) (lf 17249050849))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 13691453516) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 138001997414432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 8560226089090658467876) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 107212852977692) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 94569274638376) (lf 131403384971407) (lf 131403384971407)) (node (lf 663569) (lf 1130537662458789992) (lf 663569) (lf 663569)) (node (lf 131407344877742) (lf 7674737355146901635140) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 9371909854331165917228) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 9002947934765865107470) (lf 135804116066455) (lf 135804116066455)) (lf 16577896681)) (node (node (lf 33537050976269) (lf 95667175669776) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 138552827412566) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 140748494503968) (lf 1827031) (lf 1827031)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3473755) (lf 1543626759) (lf 1543626759)) (node (lf 7046897705) (lf 1144030863786229844) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 1130538757407031332) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 8781478932684030279718) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112709673787525) (lf 116561320018004) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020234769) (lf 7527091329569755938856) (lf 3020234769) (lf 3020234769)) (node (lf 123159329702032) (lf 7674485122781442850828) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577896691) (lf 1153055658179723332) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525703317) (lf 963880284506996808) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 7896107279136445759534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 7305658332095684329492) (lf 761931) (lf 761931)) (lf 1024123)) (node (node (lf 12751913102) (lf 139647641436176) (lf 12751913102) (lf 12751913102)) (node (lf 680003) (lf 138004682096667) (lf 680003) (lf 680003)) (node (lf 827459) (lf 140750642249760) (lf 827459) (lf 827459)) (lf 3473693))) (node (node (node (lf 10268844167) (lf 3309929) (lf 10268844167) (lf 10268844167)) (node (lf 11745452171) (lf 6715398554930970476572) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 1130531062167699512) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478765) (lf 8781587019075087368230) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154255887) (lf 783720904101576748) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 9371864816135868874792) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820741) (lf 1153012773467504652) (lf 6241820741) (lf 6241820741)) (node (lf 16443662517) (lf 8781695128555888640080) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832446984199) (lf 1144052856904466556) (lf 47832446984199) (lf 47832446984199)) (node (lf 101716973658265) (lf 7822338320538517733428) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 891795194289324054) (lf 6510321749) (lf 6510321749)) (lf 9445872513899808129212)) (node (node (lf 1351717) (lf 1008892088639291420) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1130511268139532302) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 1108015258624950304) (lf 1990851) (lf 1990851)) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 819750799894036526) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 1130494776001740822) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 9076626836764408348708) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652559494) (lf 3416479) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 1062952877763625100) (lf 9371846795140289593372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407022094) (lf 140750776918086) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735143) (lf 1153030368606601272) (lf 8523735143) (lf 8523735143))) (node (node (lf 114358941237388) (lf 12214362166) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667543) (lf 7674584203072756809742) (lf 7986667543) (lf 7986667543)) (lf 13798732086115580952630)) (node (node (lf 14429905047) (lf 92368640737296) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 138551887888456) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 7674737329858134196246) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 16912679036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 135247849324571) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 9076734923155465437220) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 774698305241579536) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 9371720700947792756776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448785) (lf 1130537662727225452) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 9002902928456405270596) (lf 7449976937) (lf 7449976937))) (node (node (lf 10182981046450943836164) (lf 14362894422) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 7527091332868290822190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1153055654555844622) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16577798329)) (node (node (lf 85837127663781805736280076) (lf 98965710602256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 139654889193596) (lf 8523341879) (lf 8523341879)) (node (lf 6510223393) (lf 1107976775717404704) (lf 6510223393) (lf 6510223393)) (lf 3162383))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160359) (lf 1144052854018785404) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 1130512369261789222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241449) (lf 7305793449980110340134) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369119578441187344) (lf 116559507521576) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14430150867) (lf 7674521151578461880332) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 9076734941847163109446) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 954875284275494988) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 7379517383576880857140) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 9076626827968315326484) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 122058542596238) (lf 7822338300747308433424) (lf 122058542596238) (lf 122058542596238)) (node (lf 1728707) (lf 1130504670935449612) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1098987168514752544) (lf 1892581) (lf 1892581)) (lf 3211553))) (node (node (node (lf 13490135175) (lf 3457393) (lf 13490135175) (lf 13490135175)) (node (lf 3020201997) (lf 7895990175650529263644) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 1130538758749208632) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 1153049059096592422) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956871) (lf 918841537910636588) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 9371909852132142661672) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8560172032700990390284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 9076861048134287851600) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777044238822162438) (lf 810731505474502672) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516157) (lf 109963377180726) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 7305649325995941199894) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 88255274378863047984037892) (lf 810740302104395816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1130538755930636302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 1108019656671526944) (lf 7315726437) (lf 7315726437)) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 12080840756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1130531059885998102) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041038983332) (lf 8560172045895129923620) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 1071971067906097179) (lf 6510223437) (lf 6510223437)) (node (lf 909359) (lf 1153035866164822072) (lf 909359) (lf 909359))) (node (node (lf 5570224147) (lf 13423108168) (lf 5570224147) (lf 5570224147)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9002839848374808018958) (lf 65426780905495) (lf 65426780905495)) (lf 17114783975)) (node (node (lf 12416393367) (lf 6641602564839673528336) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 1153035863883120662) (lf 8523620447) (lf 8523620447)) (lf 3318163))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 31338833174565) (lf 1008916277895102536) (lf 31338833174565) (lf 31338833174565)) (node (lf 630859) (lf 1130494776941264932) (lf 630859) (lf 630859)) (node (lf 16040911047) (lf 9076861023945032040484) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 918841536031588368) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 6715425583125804515368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085556937) (lf 140754334613612) (lf 123709085556937) (lf 123709085556937)) (node (lf 909417) (lf 8781587035567761784900) (lf 909417) (lf 909417))) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 112161863598126) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167561) (lf 1107966880112705556) (lf 5839167561) (lf 5839167561)) (lf 17248886969)) (node (node (lf 121508719730829) (lf 7379517363785671557136) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325175) (lf 9371909869724328706120) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1107986671322202144) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277077))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 7822176177757792567324) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323595) (lf 1130534359494672422) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 7674737338654227218470) (lf 16040960235) (lf 16040960235))) (node (node (lf 6346382602072256233604) (lf 11275624488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 139649252048936) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 936825693675978764) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 9003056051943247773766) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 6641530511650192507012) (lf 1135019269370642508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 171527639580712) (lf 116560312827956) (lf 171527639580712) (lf 171527639580712)) (node (lf 1827027) (lf 1153029266679037972) (lf 1827027) (lf 1827027)) (lf 14020088513050675216444)) (node (node (lf 158336117121040) (lf 9298113855443775946768) (lf 158336117121040) (lf 158336117121040)) (node (lf 97926681079912863791333380) (lf 1130533258238197772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 1062963868517138464) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 13490069637) (lf 3309941) (lf 13490069637) (lf 13490069637)) (node (lf 90673421238057828838834188) (lf 7822239228152575868956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 1130531062973005892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 9076897053841562697766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1153030365653811212) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1153056758496673872) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615582834835) (lf 918817896531591184) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 7305658333195195957270) (lf 6241755165) (lf 6241755165)) (lf 9445881521099734106334)) (node (node (lf 95119098552453) (lf 954855490180513832) (lf 95119098552453) (lf 95119098552453)) (node (lf 6912925767) (lf 1130494775867523092) (lf 6912925767) (lf 6912925767)) (node (lf 7852630117) (lf 7305658340891777351716) (lf 7852630117) (lf 7852630117)) (lf 3178809))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 900814493675225132) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 1130531059751780372) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 9076545771971115532324) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135185) (lf 3309943) (lf 13490135185) (lf 13490135185)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 140754334285892) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413930598604) (lf 1153029269094957112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5435957263) (lf 12080930868) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 100067101294636) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 9076861010750892507148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 9076897092324469669996) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 6420169578360718196752) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 7896125297933001785398) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 7674674279463350894614) (lf 15101304989) (lf 15101304989)) (lf 17249067261))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 963870386016665654) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455614661) (lf 140754333909014) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 8707755005684329529380) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820592747806859) (lf 3473791) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 9372080982320913285148) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 140754334384208) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452463) (lf 1153052358839484472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 13691805772) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 9371864818334892130348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 8560181040999756775438) (lf 135804653068487) (lf 135804653068487)) (lf 16577650871)) (node (node (lf 18143888187405) (lf 9297933711458680799248) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091061) (lf 138552693194836) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 936838887815544864) (lf 17114603743) (lf 17114603743)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3342681) (lf 13221666949) (lf 13221666949)) (node (lf 3825541157) (lf 1135019266484961356) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 1130533259848810532) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 7674674288259443916838) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835723) (lf 1597592) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154452497) (lf 9297969753449839362088) (lf 3154452497) (lf 3154452497)) (node (lf 1008921229187940496) (lf 140753863868443) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 860241) (lf 1153049061109858372) (lf 860241) (lf 860241))) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 139649654702126) (lf 135801968320663) (lf 135801968320663)) (node (lf 189121772027976) (lf 8707601874500905631764) (lf 189121772027976) (lf 189121772027976)) (lf 140753999036600)) (node (node (lf 990895282651824268) (lf 117657408552976) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 565315) (lf 9371909876321398472788) (lf 565315) (lf 565315)) (node (lf 140752589652176) (lf 1062957271447273504) (lf 140752589652176) (lf 140752589652176)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1130511270958104632) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9076689888258703278118) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582788) (lf 954855485616750627) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308920467) (lf 9371846801737359360040) (lf 16308920467) (lf 16308920467)) (node (lf 7852433491) (lf 8707601870102859120652) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101521842143284) (lf 1153052359779008582) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7822230220957885309060) (lf 1135030262339436640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107875993) (lf 7896107282434980642868) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 9076861015148939018260) (lf 2056395) (lf 2056395)) (lf 9445872513900345131228)) (node (node (lf 1368227) (lf 10470227996) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1130493675953225742) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1108013059601661984) (lf 1990891) (lf 1990891)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1008900884732313644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 1130538756333289492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 7674674287159932289060) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022584452) (lf 3219847) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 1062944631225090188) (lf 138548935098396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423588385046542) (lf 1130534361642156102) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1135037413527748780) (lf 8781541992974418231352) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731956877) (lf 954870335466537012) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 9371765739143089799212) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376054855) (lf 936826793187606542) (lf 6376054855) (lf 6376054855)) (lf 13798732086116386390102)) (node (node (lf 14429642899) (lf 7822122127965194256400) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 116561655005256) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 7305793441184017317910) (lf 16980353229) (lf 16980353229)) (lf 141304291885280))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 127005875298439) (lf 14228324436) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027399367) (lf 138002668584992) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 8707800041680603316260) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 116561319460899) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 7379472340983537303592) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 1130538761970434152) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 8560181070686570725444) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004465171) (lf 14228676692) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 98967723868206) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 9076734911060837531662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577896633)) (node (node (lf 51129237020685) (lf 7379481334988652527632) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022027194524) (lf 139652339056726) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 2089183) (lf 882796790993436704) (lf 2089183) (lf 2089183)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 11342766245) (lf 1135024764043100246) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 140754334023716) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 9002839861568947552294) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293082253) (lf 123158389784672) (lf 95118293082253) (lf 95118293082253)) (node (lf 368681) (lf 7896026211044618059816) (lf 368681) (lf 368681)) (node (lf 1008921229187940496) (lf 1152999579327774732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662515) (lf 8560226107782356140102) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 1008916280780783688) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 7896125293534955274286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 9002758786880050085908) (lf 778315) (lf 778315)) (lf 1040507)) (node (node (lf 14899396750) (lf 7527172381168909221904) (lf 14899396750) (lf 14899396750)) (node (lf 1614019) (lf 1130484879725854732) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 936857579513495584) (lf 827427) (lf 827427)) (lf 3490077))) (node (node (node (lf 11342585991) (lf 3342697) (lf 11342585991) (lf 11342585991)) (node (lf 15772016811) (lf 95667980976156) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1130533261190987832) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 9076734924254977064998) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 11544059948) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64324987412501) (lf 7896161319033439420456) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 7305739392490930634764) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576181) (lf 1153049061915164752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252030384766599174) (lf 702645114417414160) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12416622761) (lf 8265096207105371308084) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 936831191234117654) (lf 6510321741) (lf 6510321741)) (lf 9335178535360133824700)) (node (node (lf 29140078370853) (lf 1134992878205894684) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 1130512367651176462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 140753326932000) (lf 1597603) (lf 1597603)) (lf 3309863)))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 11678187566) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 1153022670682914852) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294652559492) (lf 3441021) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 12322920488879004368910) (lf 140754334302278) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 909415) (lf 8560226100085774745656) (lf 909415) (lf 909415))) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 1153011674090078222) (lf 65426781003847) (lf 65426781003847)) (lf 17114783987)) (node (node (lf 7896026202252887867526) (lf 7822176171160722800656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 139651399532616) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 8560181045397803286550) (lf 1826911) (lf 1826911)) (lf 3260675))) (node (node (node (lf 1155205) (lf 3457359) (lf 1155205) (lf 1155205)) (node (lf 8486322024707295297670) (lf 17046896766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 135248185573408) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 1153035864822644772) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 10939924496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 6715398561528040243240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 1108015258624950299) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 1153030369411907652) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981059645553156114) (lf 15033720928) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104730988573316399126) (lf 7896026214343152943150) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 882786895388737556) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248985321)) (node (node (lf 85837127663780156267462668) (lf 7379508356586416799760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 7896161336625625464904) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600452128) (lf 140748628738080) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 15637749927) (lf 6641584557038233780252) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 1130517866820010022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638012073) (lf 7674728331454972461094) (lf 15638012073) (lf 15638012073))) (node (node (lf 112710479093893) (lf 13087506460) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1153003977374351372) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1153035867104346182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 963882483530252364) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 7896026217641687826484) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 1153022669609173012) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 53328528777233) (lf 7896125277042280857616) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1107994367903711264) (lf 1925349) (lf 1925349)) (lf 3244321))) (node (node (node (lf 13490266247) (lf 3482023) (lf 13490266247) (lf 13490266247)) (node (lf 7315234853) (lf 98966515908636) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132676) (lf 140754334187576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 9076861025044543668262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 954870334929666092) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 6715398563727063498796) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 7674737324360576057356) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547861) (lf 1153051260938453072) (lf 16443547861) (lf 16443547861))) (node (node (lf 1252047979033059334) (lf 819738704729260048) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 499739) (lf 112162400469046) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 7674584207470803320854) (lf 8389369941) (lf 8389369941)) (lf 14093884496544365527102)) (node (node (lf 88255274414891845003001860) (lf 11275534376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 140754333843470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 140753863868448) (lf 7852597349) (lf 7852597349)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 900818891721736244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1130533258909286422) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 8707745998485074772004) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 7896161312436369653788) (lf 3154436111) (lf 3154436111)) (node (lf 663629) (lf 1130534362313244752) (lf 663629) (lf 663629)) (node (lf 8523735147) (lf 9076861034940148318264) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7527172396562072010796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1153022669206519822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17114783959)) (node (node (lf 12416393365) (lf 94567664025616) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 138552156323916) (lf 8389107757) (lf 8389107757)) (node (lf 778327) (lf 9076843001849941131286) (lf 778327) (lf 778327)) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1135017067461705800) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 1130504672546062372) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1153051257985663012) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 954870333050617872) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 98967321215016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724066449) (lf 1130537662861443182) (lf 114912724066449) (lf 114912724066449)) (node (lf 909393) (lf 9002947964452679057476) (lf 909393) (lf 909393))) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 116559910174766) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272585) (lf 140747420729364) (lf 6510272585) (lf 6510272585)) (lf 140753999134952)) (node (node (lf 103364630315148) (lf 7822239221555506102288) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564847) (lf 8265096220299510841420) (lf 1564847) (lf 1564847)) (node (lf 123709958095056) (lf 140749836845088) (lf 123709958095056) (lf 123709958095056)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3162467) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 6641602571436743295004) (lf 15637881001) (lf 15637881001)) (node (lf 130305886871749) (lf 1130537658029604902) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 8560181054193896308774) (lf 15906726091) (lf 15906726091))) (node (node (lf 7526974222789667537028) (lf 13087604776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 7527172394363048755240) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1107962482066194444) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 9076843028238220197958) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822122132367603810436) (lf 1144026468625399884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171527639564328) (lf 117659824472116) (lf 171527639564328) (lf 171527639564328)) (node (lf 1827019) (lf 8560181044298291658772) (lf 1827019) (lf 1827019)) (lf 14020088513050138345532)) (node (node (lf 303139) (lf 9371900831738748370960) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1130537656284774412) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1071971067906097184) (lf 1925351) (lf 1925351)) (lf 3227941))) (node (node (node (lf 11342651525) (lf 3342709) (lf 11342651525) (lf 11342651525)) (node (lf 130303739125925) (lf 7896026204447548293148) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1130533261996294212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 1153055656166457382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783705509597364358) (lf 11677491246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 98967589650476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653364932) (lf 8560226075896518934540) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 8781713156148537688168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118207768879251) (lf 954846693550620688) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 138550679928886) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7674593214670058078230) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106302)) (node (node (lf 125905692598437) (lf 963862689435271208) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839052807) (lf 1130504671472320532) (lf 5839052807) (lf 5839052807)) (node (lf 7315693637) (lf 7674593222366639472676) (lf 7315693637) (lf 7315693637)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p35126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd143a25047879e40f44619047039a074c2aa85ad0386047c0138197018a0da48268748a08f0f3c81e88c3209e0274070802708c211cc0e18127024216bc1c980ff055a411c519504f8ab615840e181d12097074c08f809d004d411e7f58a369f4f007c7d350438ac20e4a093c1270ad141060f3903f8c8608da2e3c435079e020c044808b0b8e41041bf8383075240fc2aa85810b06414c0e98f670c3640e41475041886a171c04180890b520f3c2df85870b02160c8298f670c36412a819c0ff04d2027414945c7885610dc1e7807701060224045903d1e2e0ea42e390411ece0fdc30d904301060f3c045903d1e2e022403b84370856171c82083f70c363d9c2aa83a901860a341c48267208d171e81e83a91e2e413446183cf038a070c0618027209e051408f812307ee175430985c703a214c41c583bb07861dbc82a45c7a07a0ea40e188c3038a030c013811f0b8e0e2413390328b8f40f41d485610ede16b42d788c30b8e0eec82ac7290f1e1cfa829c3cf0b02160c1fb503381fe07322e3c3a9038a030c0e180272066047c1c9856103a117162e385550b8922ae455880b86fa203c40550518b5a14ba19ac3350ff7229444587faa09f0f3c2ec84df07ee16340a28502a09b0f3c30b83f70b1a13f40e1504b851a0a5413480dea0931e2c354504781fe074a822c4f31441410e2aa8293071240bc0e8811f037d41062c68581207940fe81d903d9466075c4f3503b8b5216fa81cc09d01bd40de26b86d6a06b207c43cc88f10f140ce06181c30242009a818c77b0d5140be0f48269004d40b6196821ea0570a7c4d65029852e1ab2813c01b0be140961e480570805408e3f0887b90e221ea810c1e70c7e17c280fc2530c7e0174119501d84b20a2a3fbc8830fed406e3588866a03331cc1798c0c9073222c41c5017807a0fd2368c5f10eaa1b442b44db383be3db40fc475b8ae21d6a1eec3c707b936a6446881c9b47368c6d9823b1b51368e12482431b4540560ef81f4a02704240868cfea023016c047475b8e9a1d6a807c3c70bf210841ee500d8f5e1f7a805c1a713d5402617985fb006207da803c5f908461932802c35b0fce22343fe50038e021daa800c11f02bd3ffe0e883c3077e1aba7fec43d0ade11527fdc1851ff316b40ea4ff78b5e0f0c3c140e381c6003c0734f2587763c927fac58907c611e27f9c39f0cee1d7a7f8c7510b161bcc3b74fef8aaa074a7f6c1a309e606ca3b6c58f0ed93fae25486991df1059e3a8876b0eda1b3430885f082c3058400881669fd3079401d8619062609641074097812e003404a4fe180d23f827f3c7530e2e1e042ae86d69fcb16dc3bb8fe3913e21527d3c197013a0732003c00700023e9a7f0c3d10a5a19042074fdf87821e127eec60f04a219627edc1e7067a095411a4fd98bf607d27ebc3bd0efd1e6631c82348f271ff440087930f3222044358fd58e26172c3264fa9800e00047d44fd385ca0e4a7e8c6fb0e893f3e16e834a9f9b011c0b14fcb8fba1ffa7e4c88d10cd3f1e3cc88430a8d3f1608f81968f0b1d4c3c24fc390e220027e0c3cf03ca01240134fbf89aa15a27dec4e30a8d10a62148fae9ecf184c23883f690fb00140008f668f77223c3dd479d8f3a21f27ddcbf30ad13ee630d804907e53ede42988189ecf04e47b385469f6b21043eec88f0fb93ece28585469f6310b47d7c6371f413eb609083929f57047c3f2c0450636058a3d0c7a10fc93ea62fc864d1eca0f7a7d3c5471ed20f7a7d2c86b1f4721c4421440987a210227d0c3d108153e7e31e8645056d3e5e1e88f969e3f185434548379e3e20da7cec65d0d513e6e41988909f331d4c11b863f0c861e127cbc64508153e5632182349f27079c11b4f91897a16fa7c7c5870f9d3e361d48f0e9f17055c0a280269f1305040a880269f0f099c15d4f0f8b1a3c3a7c2c5890a013e0e1e8840e907b20f42db4f8187a219142074f7f83ce191411b4f7d8f161e1c5d84f7b89aa141a7bcc8150f5f220c3d74833914220ca3dec8710f793dde2c184789ecf3d9c3dd4f758ea21db27b9c88f10253dc632282349edf1f2442b47a58f4a20da41ec89310ad1e8e3d1883c9edb206442987e29ed7151c7b4c8131ecf223c4204f178b223c5a7b1c5931ec51dfe3a9877e9ecb204c44788689ec70eb40e24f618cba1a227afc7f91116225a7aec63b0d513d6e13382b69eb3099c34181ff05193d5e2f085e70d513d562ea85d70d513d4e3d3889a9ea3056c1f6850890eb1e9443a4f35873a3cd27a7c89f11213d363a785a30d321dca7a5c0d703893d260f481eb07253d1e13382909e8b03a40e94f438fce22344084f418ea20eac342876e9e4f1d3479347c9912a1f2279fc1fb07460a2a79ec0fd03a5049e09381d09e770f4c1ea85689e73036410282929e6f04b436c85029e6b15fc339875e9e670b74798c26707460e4a797c1a30afe06ca796c3a51e57052c0e14f29838a07041d281629e4f15fc3ae4f2583060742791c61707e93c863ed86b1911a1f9a357c6af0bbe1ac242fc79310be174a78fc877114d3c7608f80269e3713542814893912a224a44fc8a1113d1ea644f88a70f521e9444888370ebe15342494f1987460a3278bc0db0f9f0ea40e247a78f4e1f3a78acd010d72340a789c4a91e23166c2db4f0f829a070a786c43f08ed) (ReplayFast.packedGroup 6 0x95c86f8dfea1c701541e4823904ae37fc0f086310656087c3f8880d104e4386289840293a338b44e890db87a218dc218840aa1b3079c69550cd8e4e0d3a50fc19901252746716909d13a11e666ff81e70f31274671190cd143e195c32784371c3627446ff90db1c1d142670d8e0f1a8a13c486c8e350e5a38cc19182f71442141628285570a11436631883c90a220cb451c49d183ce08d41a38e350a2218b4194823313a20f2451c8d45023e00e404690d10806014468a80f3118e009a51cc4f10066151c4208845111e214c409888707be172c3894a1f9c4643344e88e0f147237fc87080930072287c39690d91c694386707823921bf425c85ec057217928e671181e704ae18e411a8093068e00f401c8e351c36351428884f1147228ec26a85010aaa14ba4e8ce0f13a243766ff90dba12e436631880570a220cb4868909493a30f240f382570c7208d41198329068e05f40c58e350c5a1444868840300a234544e88087138d27464e8894d00f203cc01350d1904a214c44390a58e261b2c85250cd9c1e388c1e48d7700aa144c8668dff0c620cac86850cda1b2388c6bb90cd0a26193c32b81e7046a208451850d99c4635dc8668513086e386c02a83c921b237fc3188403103a223441f854709de429286cd0cd010e388c6bb85130c9e195c0f382351042271a86bc11909e205d42a390d58f8a203442350cd9aee388c8668dff1c1e0cac31880550792434e28990d18806208c867c8710f8205da50fcd451c1e38cc19182f7143d433631c825703ce08d471188211aee144c5c848218e4e14d23dbc7b710410d0628585110682065a09ac02f023213c40d38134a19701441e48513080641cc41080090f6f220c3db80eea1930f3c1fa50c7a116100a862cfd71041430e2c681c0a183175c35650bf8ac6157c29750ad806613c408c83df02ea20443dfc88d0f7d173e2e785c920df0cac10f45cd88ea0fda239c3cf008611ca187c5cd0b96172428e906f065e2094856871286070c3c1818392a17b4254845902d83c240b285dc81309e2223c420854aa1730c540b050b7823205d285ac29701fd42ce1e4833120de4264845d08b104911ce23a83f288c311cc23085688a4314842b450b18e2e17c2857c50b081d42b64298886a157079c11a479d8f3a2062440c88d110142a6393840ea14f000c0ba40e5803e0392852ce330e6e38da851c32906b940b6317902c867f0cfc11a50a18cba1ab27e2c19b1f89427e3bd86aea13b1cf471b509b84de0e4a38ac1b902c91c4638a85d10e2142660f08631043d3f6e31c8fdaa12f424c71a5095879218b42888402a1271cc471b5091878616bc0e8508f86621ccc71a508d862a058a845c8530fdd42262af8476a10f17d432650858c761ca42f386b2a10736a44334341868238d2840c2a1043941fe0f086270ba541f61e3860309de0f7a80bc4ef1c6514de1e8842b202d14d629a855d0a6d3e5e0358f96a0f7135429950798d9a185c2f8507789e20f7a838d06f20e205d2791c3cf1e4541d6198905ea0e70f24201817120e33dc4411506f8c5a147420143518c82017c206434f869e0e1c1a8506d806e043c82a5065809a05c2804c1df2011417e0f08fa6a027078414f821d01de1fac7ebc8830f6d3e9e3138053043d101e1e884069ee321c43e04f2980ca102a193c20102b60c8e1938381064534be2c08d2d8b4a16fa695c06b1ee134960c285ad0a6534360a6858d0a0533de3908fd699ab047c0ae4ccd8b0216fa347c01f018a3ca2346c68f0bae1a323fac89910ee1fd22e3c1c1023e3ca20e5c6250c9906ee71b872b1c65039e3958e36813f027c2e3842b086e10d41e780770106022404580e7037616b466a81cb199a349266ac5ad118640f41bf81cd1a1a04340848cd520be33da686c3810372404a666c0830b8e039c045808900ee10d421b809f118640f41d28d2d037616b41d6837f039634ac6668fa703723432696c61b042134ae1a3834104c1343604588c3085610d4041808901c20f8c1f284750422343438286cd1a4b04340828d251a5e14445184d0d821a04146968d2b1a2a419468650138aba072c04e81bd8256009a0ddd03d11860e141bf83cf03a2074c0dd9013037a027401380e108c2049a809d03d079e07042c68f67202506ee1e7811f0376029401341bb874a0e140dd816320d713e42b440e78b8e10d4041808901cd41261bf8f158b52074a04fc5c7086a020c044809f01cf17141e7903b0b0e16042c190531ece039c2ea85d720923c52834c09d01c2419e2c1903aa0270434809506584ee13cc5054f15895a042478a423787760efc11b50638b0e40ea830c3b90691417e2898a30a0bb20ac44a8834a0b71d4c35741f583be00b413d81f4813f10dc21a83cf0106022c04f810d207a07142c68f672025415e08f8162a027042480986c31a01333608681050212333204fc5c70116415c04f505982b20c8282bc3bf209f285c826c2c31409411e04e80fe813f171c21b8435079e01dc04180890116411c309847507ee0384073858d004202741e7904f013d411e823903d118641342aa847303a6415604e80e0a09b0f3c82781c3013e0274070802707ca11840908127072616bc07f8143055208443c782610e721dba04fc1cd03a616b47a483cf0386047c0138197018a027c1b4904d0726)) (q (ReplayFast.packedGroup 6 0x104482f87ed10e21f040bb83d1110d05d66bb80e707a2025470781751bfe0784313824506563e9c3f8880d108e21bc803864d1c3617cc215853709c6151c443c50b0a2a0d4471a417582ea3e5c073417582ea0254707824d01ce19140f38d77011634ac19488871c6a188c28a90f4910f017c1e890a882eb0254707824d1aee40c43118515065e1e4c87b835b101a0bac3e290b702ea351408b803902c6138c2a38843108a21c4429886b110e3f52818ce352062039a847d0af0a8d41de0199076a0df017c80fc63d1f413f2632e86868fcf18943f38fc9039511ce30984729e670ee4799480990b620227b3c33f1c6a094c02e81e7012a38dc39c8e330d961c4c35e832921be38c2158c25300ba079c80f863f05560ac47b349d185d6058a19fc05d04a60cfa40ec80d0fe10d0614b87710d461abc718430f848a41ba073c0e7061e388c0cc8d770a26025420e86250792100c71b882510a621b40cf8e0f012a107412690e321fa38cc3958e34861f0c3c04a8e23083a18941e489d1068235dc2898403104621c43e08177211e38da1a0c9d1061e0254711841d01ce00e431283c900b6047c1a08403104a2074429888d10da20fc2a384e302c60c54719824321c5274618780951c46107431283c91c1e09144e88d770a26431c83747e783c20f243f3881d21e6087a4e8c0e7023e016c7078e23012a10741878245217a38d431283c913a243ba879c4031fbf0ca42858196861f37fc02e80951c46039c01c8649061e094c19f8093011a38d421d8511079e3f7c29a8a30a1bf18fc11a4fdf83ce0cf408f8fc50462009c2d680f11c5f0efc0e9430f9c46039c7078e2f1aee025431283c9083a144c201882510a621b412681cb061e43bc71a4e2f9c1e388c08f8fdf104a214c4368095083a189412690070396438c84386bd1c3617cc7198e2f1c620f3c27e865d1f9a1bb48104fdf80ba025420e86250792100c84a850b1c6a0d1c0cb4f67846a0ce619c839293a3219c435888d10e2207440084030a16428c0cb40e79c46039c6a289d11c6a27d63998e3693a3025420e8511212a2074446883f0a8e13cc87943f58b563f7a073ce2307ea37fc04a8e0f048a107485e8e351a8a039c71990e305ee173643585c790e220041af43f59c46171c04a8e0f083a351431283c903ce01742e68d770232144c4e884031c6a20744118643111a21c441f87c10a8e42dc27184f309e20ca47198e1b046a185c1e7803d01160fd22e6ce23012a383c126805d012a107431285cd1f2a38d42889095104a2074429888d10da221c41f864d21c6421c2a485cb1c6638bc2d88e370e1e1d8c3b8878e8b9b02543128d45083a3d9470d85c7010a022c87d90df012a10742889095104a2074429888d10da20fc7de85cc8b8f025420e8e0f0b8e37fc12290bd1c6a3d9c0738e0f1a8a38cc19182f713e93d9e04a85c70c9209822e3cd451c1e171c86f4f658066401c7b290768b8f025420e8511212a209440e8853111a21b441f854709c613cc2788e331c36185c1e7803d07ea171c6bb811913a1171e27185c7012a339612689f68b8f369c01e83cf012a189411c8089013e17348438ce51c5e069c7b385c712dd3f962ce8fe4a2030914816901ba036193287fc00f01fd3e560f383471f2927461e489d0a1fb1894197851d21e9411e1119046a1f7369c67281091381435686a81748d1f1644347433f83ce0cfa83bc3c70bf241da870c3c921c13e060358f80a0d7048c2b444fb89f641aa877c09521de193287bc62321ed0f7e1e383dea1f3078410f506f83c2189c83745cd8086173281fc06703ce0d1c81f45cd879e025431281cb210e17cc2e68e2ea1ef21bc4448fd4a063191481850f58f260d72874c1e721d143ce71987391c6d43c615990eaa1bf437c71a50ef8bee06ea840c1e1210143b604a863d21d71af471850e9867a34aa873c0a10ad143960328f82a1c717dc0e5433f8c860cfa86fc6432063025436186bd1c5e38dc718865d2061437632f8568a02f067c80b45218a4e1482432c7f10ba6203443250d788223e82869c3d100d214b420650938b12140a716c637214902568498e2d0c6e025420890a587a2017c205480390a6200a84ec6330cb1424e716909d1c4638b470790930c7218d46ff8e3500ae090419690972059424e04a84151c3638b42088e0f21a637fc02b86310482424c71a8511065a40b43f8880d11124292849d0931c59434e30682570cb1434630184f50dc91ed644687b4a12f1f9c44687fd06b9405e01c8092801300240b74805914220141be4095812a017c80b5071823213c40198138a02f38b404a909d1c460f240258e0f00b601746bb8dff065618c48694a398bce1ab24e8c51d065e41c23ccc32b2131025671690db0129142601c808e812b38b44e8909d1c46040470790170f3235dc84b8095011a10dc01c8e1b1a8a28e42848dfea12f040484b8657011d425e01b8ce50212369a3ccc10100aa438c04a808d0f3210dc01c8e1b1a8a144c86b50179c1e388c86f84370116386c80b81991a8a437451cc3c903ce18e411a8329068e38d431685111471405e71190df086e386c0458e0f1aee01542898799202e18b484b50178792100c40e90d1111a38d441f872d202e151a3ccc32906561e6286fc1011b4e437c04880370212339286fce0f0472) (ReplayFast.packedGroup 6 0x35162c381c09a5715742814d15904e207410e49ff849a090470049f98c7e08ca4fac41f08323862450c7bd00151036322840c912b18dc2064295809a0a52447c5731fd91ea63a687a8911b0154839488b809e404a442c6272201220e0f38f9881cf0f3c0734877883a438a2e7c0530b9d21c61e7907890c7015c859479980ae1e62430c1df1fb1216e3a68ff290b31d448014853893a3ff2428c5891ea106ce0d181b2909f16447a547618e9a1d820f9c1df03e507e60ef81f883e3077c0f841f783be07da0dac1a3036906de0d181b68363068c0d843db878e0f6a1f0c3c707c108860f082208433078410c44038792100a10ec1e10439086e0f0821a909b0efc79e47798e9e1de23bac74f0ee91dce3a7877290971d3479a475d8e9a1d723afc74d0ebd1dde3a78776901f108c83b47d1901e1f423f9c85b0fe520be42d8858901b216c417479f901a1e7a3cdc8530f3521164298844904b214c41247b390a61eca416c87710591fe644587f88f2f22543cb437d912a0df2415c8951055201e4508806909321c444247d990e21f62132c88304c91f5e44187d68f5b223c3d64791911a1e422e9c8630ba5210e43085d28aa721442a94819909a154a403c8490aa51fce42785528f2f212c2a9437d900e0df2132c7f304c9002e3cb800a8f2b1e5400547918f22002a3cdc79b00151e7e3cf800a9027015c84c435187a20d42401c3d11e5120063aa903683eb18040fa476d8ea21db23f8c24b20111f1631c8fdc8daf1d5436b477d8ea61df23c0c7530f011e0e3a987828467079c119444387a6110a108c1e50421083e0f2820e841b0794106423183ce08c21f8c3cf07e10fde1e783f68ccb1d5c332476b8ea21daa3b4c7510ed11d9e3a88766881b0f4420642e983d60ba2270c3d509c1082e0f2820a8edf1d443b747c387423c9a1f9c3cf07e50fbe1e783ee8f83019c7ca47938c82434a385c0671fb5102e3a98ff6846b01ac7bf4175879e3ee20b6c58f1e81039e23483f2813f0e341c4834a812b05d471180e702da015c6ff8095013e0934707833d00b608e40f382350c7e43aa04fc1751c46039c02b8dff03ce014468a816d00b6027c3c9840b1c1e0cf43e1440b8f26027c0ba8e2301ce015c6ff81e700a234540b6805b08160ca43e1440b82da05d471180e700ae37fc205850b0e16104402d809f1f2a38d404a862521e9102e0ba8e2301ce027c20587c08f8703e411847c187fe27fa3c9c70b02ea05b402d809f08160254324808d007a10ea385c09f081605d4711816d00b60254049803d1c36105c4fc409f813e1c2c2058a2a8e1705d4711841d0129027e0ba8089012a192421d840b1b4e027c4bc440b82da02540ce8e0f049a05d471180e700ae37fc0b6809500a2345402d840b011643c40f381830461102e04a81751c46039c02b8dff02da06646a28625083a3d9470d803d079e079c0288d1500b61c2c042840b02fe062c01380f304611c2e0b6805b02ea388c07380511a2a015c6ff809503323514312841d1eca386c01e83cf03ce43ec04e869382f6009a205c3ff15c505d60ba83d102da016c876840a881f03c4013423788463d920ddc6f30f1d05d60b681751bfe0d0470781bb0332047c01c8645046e02542158e1b0bf210441e8805b1fc2103c71a850b0c461a4c326879310d60d6c43882eb10863ef40b1469382ea37fc0b683411c1e093404a434184a643a20ddc1751bfe191404a842b1c3610441e8816d00b6351427890771026223c420908e82eb025431382370856386c2fc841102da05d47f08e35037600e408f8341009e3454349850b000e138c27781631c660bac18a8e0f048a1e4c1ad469382da047c01c8237012a10ac70d85f908220f4402d840f032e179401380f1011a08e43268fa910d6138c438816310020bac1b0835b1c1d0d0604a85f90486087a0ddc0950c4e10ac70d84110376351210fc62703c2406c10f4237812a10ac70d841107a205b402d8329068237fc0f3864521b23dfc11c80831fc2103c71a85290c463d946a2811f004e08dc07d81d2868310442158e1b012a05b47f08e3502ea0cb47078627065217e402d83411a8a00e408f8fc50a161a4c326886b10e2210c2a384e309de3e9a349c24301290d060b68fe11c6a10442158e1b012a17e41e383d100b613c483b88191026214c44788631082151c285870b081e41fc31e86931c6106ee1218f6482eb0254313816d033206746a28e0f048a3d920b6c34100ba35dc0ba80551c4619147d080950f82383c1a08d7702ea01547118645049a0f44002805d082210ac70d85f902da38dc207850b000e13bc719872b1c6a43dc40687c502e505b604a8d7702ea0154711842b1c3617e43e08e0f08220cbc0b68e35000e13bc0dd41758f820d0402e80e702ea191486b429582ee0d7440187c2851f0a3c1c182948f8302546bb87c1009a34541a0825303ce017402a8e230c8a43c411947c19aee0d0419f8e350a2a094c0f380e71a560ca404a862302ee1f1440688891ecd1c462158fa0868327d46bb8dff00a6025431381e10fe238d428a81770f821f14438880d0fda222411083410e2127d66bb8dff066238d43f8c9f50fe13da683e8f690a953e9e8468e32910f017c7c148098aa60df4404884e90df19047d047f19aee37fc02980e7012a383c0ba82450656))) (q (q (ReplayFast.packedGroup 6 0x5c60b78ee300be36840b58d31009a0c3c208842b085e3b2477a83c70bf2041c3db90d9065242b40b88d668f6f10ac76485f9085e3bd4208824f0f6e38f4434886b006a3dcc7d18549093a0f72187c16f1f2e3b8a0b7cda102d634c4026800b1a0e00dc289816f061e39dc02e8fb901223c0411c824f0c4a107471e84030bf64022187c513009a00dc14f8631111a3c041878823104e3dc440e8fd9217608e474f8097033e22ce84c8d66861f144c201830f082a3bd4764860d01cd2236318841d04863454201416f9b42144c698804d082205bc78086250806209c40e888d1cee090c7ec488d882236842898d31009a05bc780862508062094436805d22163bd421a8ec91f8a1ede11c900682df34c421c910882d7002c68380371b4201640b58091011a10440b78e7700a622c477185130c62100c413881d21763a7c0cf8d67023222320b7c0590016341c01b816b012227e4781816f1dc610c435e8f0082df01640b589f91e06002c68380370122104404e8da11976015428986290806207c7b987b71e0210dc89386391d9238f41198607006a0f74154844501c240e41d4828c82d7002c6838da1047205ac71e816f082222cc73b82571e0217ec8778ee300aa144c3129009080522ce20888b300a608e404e80590a2618c42018827103a43a20b7cda10016341c02c8037011e05bc74f825304be067c73b8f011ace189c08c89871dc6107488b49878d7a443a187c5130832100a0b7c059006e36840b58239013a0c3c3fe86b1130e05bc78082571cee014c85a821882df0d5402c864904c2411c0b7498780b20ca41958e771f723e4c3db8f00861f08e41ae8329061e0cac780879584ae39da187c35500b21924130816f9f261eda0b5c239013a016412c824f04ba3a7c73b8f0100a6189c187832b0fda1ac47b88867200e3b247e0811702dd002e6d0800b1a6205ac4c382390f2a0964127825d1d3e39dc7808053061e0cac84b47958f2a261c11c8059015238f4147802d04ea26844bb8ec9007a023c4ce83731d3d267601e8e3d133a3d9478382f506be3f2c0f8499d86aa38f46b3811905e626740f883230fc2185c3de90c909c604e24ebc03b051d266630390151eda0f7a4c3c0590152024401e803b1d9238f4147827512ee1e544d04977883e108c20a8ef521f63c020b5c16b11673b8c458c431085e2744780416b9b42002c698816b0f2a0fe42898535133222cc4588f00916702a421b84391d923bd423d844b13ad22c602c82431cee27e43dbc6bd1e0505ae0058d3102d61e560848dec82d7022c11c841100b236843ca8e770f6e3a7c12c825f1c7a3c04016827510c21f6c0b5888ba1de3b8a3dbc35506560d3c4bb47958152222a005c0a91b42026c081911d0822002c3ca81710472022c3db8e771117093c71e828f04ea25ca3dbc88b0c62189c77184311e0105c601c817101191e56026805f00ba3b8c73b85130c620a7c3db840282e303a403a8fc5039a39dc1df902a8017040c04d8da11ace0464015800b0116261a005c04d116222cc00587951ee23f5c0b7817101de0ca42898297053e3b8c11a8e76930f359c08180e9015201d46f68fc5039a069c73b837f077e0a7c0df8986a2533c0473b91278c72183c892d0ab0466083c799820ca247186c107512184be3a7a88ec10301d2447288fc389052144760e78f670b5a27044e4853f138d446e01e84350121446630d820ca22f144c4465115a1c2144c7e3cfc71045444e02d819d011944460738d06a21f407c781507180660f1c08c88a120e1443621284191e0238b4771510b890e34c2884c4871de9441e3ee81f6a20b017c2188090a207017c86d5101890e3b8a87ec3bb072543ee7d88ee2a1ef00f421b8090a1eb0d541a7832b159d43ce0a583a50b22070a878c2371acd43be21789d18d8e3bd2240c03507be07dc27189d088f711ec2ac84809fe71ac48768813003e3fca0b5c63100ae07841e486b11b5243b44098403013205ac3c850ed8c62015c875c6b121d342d410e4f93856618fc7c9440f823e103a4fcc2b313f1438602a90e0a1c71ba42f850df85ca200286bc8a30eed434e13785f0a18f177c34350bb84821e6285bc241217942ce37d84fea15f18cc8504f798bfe026c017827901723de41ee50a989fe058a84cc11920c9403e224900ea11f13c42a3508d9eae1ca283fc383038941e6029830ea0ef42ec40750738c7a3e0a82fc5810a0140de1e190318b5e074a80dc5f90c99404e2c18476a01336a4801c86703953ff62fc821e9fef3dcc43490069fe70ca40cb4fed828e04aa7eec5f70c993f6e30183de947b3d9c51e4fd9853e08727eac03d0c1a0fca500cf6714013f160e683bb077e08c27dec2df02553ee612b805d01213846171812a9bf71cec28149ff93fe38441218dfa9f5316440e04fa78b123e66280856308f13e562af85be9c53144c28a8e289eff0fcc1f886170a053d9e2d481ce9ecb13f47914f5180be10227a5c05f11293d0612b86390cb13cf62d781d49e6b11040534f29988615a26bcc32b065a35e2793c79b0fdd38de22583dc9c6b182432c49f593ea0252719c04f053e189c10e4e31a116204a366c7490d9a1d1a18cc31909fd389e30983f29c4718cc32c878b1ea9386e05e80269c1f228c449884a9bff0eec78a4da78f1617126bbc6c11c4d) (ReplayFast.packedGroup 6 0x17e40d4820b041a1864783907d1ee621a424581cb1e0609341218e9f1cee0c3415841a98c4a3b24683802f1bda002471e803b0016040413881a9041e1864783907d102220546d487af21c202dc6d081a5034e33546b341a99bda341c76480091c7a0e8c0d48fe906223c1c6b38505037e13d480541a999ca3a7a08ecee302363b240058087011201c40048e3d007632ec24c843b224e183c73b820f041a0e8c08e8e9f0482121c698810f1a0e11ec22589fa823b046c764800b010e002471e8fe906223c1c6b3850509ea121c698810f1bda06fc8058d06823710dc4ce8f008013002c004811b02223bd408e84370d8e3c0208ec00b0236044477a8009021e07b41478d0704ea06ac7718419035236844458aaf010a04720d5c0590856407c77a86bf1e05046e004811b1b42016c0d58ef5086a076c7718171086a3eba0edcd31001606ac77a81131a0e026c13a802d001210d408d8da11116016c01e810100a2076c7808fd5088a02e43d587b30d621f8c80a81f10b921edc7ec87950125076e2fd8861083a07663ee8869039506ae08d8da11a62002402d81ab090e12248878ee282370024698811b1dea06ac2438ee300be122488741ab885644020d4c1691dc614d428984191645047677a910d140d046e0b48d31001207b40058101022610d4683828f1bda09d403d8d67023602140cf8e9f048e2ab208dca07039e3d9c2d68a0f0a7e283203dc09b04ea00b40d380b70f621f640ec400983be002c764807b1b42046c11c82490476091c7808e771d3e01740048111022610e46988d07202e1cec026809b1ace3c1c17c9070801301ec6d08ec91bda046c11c823b1cee01741248f010c7242ac1948233052e091c74f80350c0e07b40058ef5083e0024698810f1a0e0a3c23d829504ea112c0438b1e801316d420f800b020200243e9881103b63f041ef907d034a359c2718f07033e42e2004c04d0f6a1efc00480ee823701ec6d08ec9006a181c1e381df0016040465b8cb9061e3bd408881131a62341c6f6804d013609d480a87db0fbe1ed43c887af0fae03bc08e811b016e02e40ee843d05460a6c0d581a90b662022187cec90016107c1878087010a2b42187cec9083e01ec0058295021e37b42da8a01011228f214ac4991d9207b4683828f08f609d42258a0880f73b240058101111601ec14a8d07022637b477a841f0b6a0c3c3ea81dc8f7b00d43038fc105e613f640d87a103ed0c3e44580350c0e3dcc3ee8fc107be07dc6b384e305d61edc82b4295911601ec02d80350c0e002c0808275202a1f7c3f187af1f6e25dc7e083df07ba359c271844b0332400477a81a5022202dc04d8d3080f707b4005803700f601e4683828f04ea27ca005c00b052a3b8c446830f1c7a13f4014803d007200dc7648d671a0e10542788275133113f600582951dc60c3c27e8f011c7a016c3de8411083210540478ef51d92066430690c91ace37b40738d07051e430c13a8109034e26123dec00b052a3b8c18784fd1e0238f4446805b131a17242f986070c0a3b247838437130e3d947dc90c91ace39dc27180311bda015c4e981f10fb61f8435887bd1fb204ec69881a721da027468349d39bda09c413a8d0701ce3bd4243810d0b6a34c483489d2931b13f47808e3d111a016c68a8fc5131a3b2408f80351ace3f0440d87a103ee1edc17991210119345627e8f011c7a22341758d15033206746b38e9f006205bc0fb4fc189e20f7a68ac88d00b602340478257087210dc73b8ef51d92015c3188487006a34c40fb8fc10fb52636446805b1a2a1fa440f8fc51d9200d44c6881b0f4207dc3db808d04ae39dc02b863110263f7c20147b7833206743db4fc5886e18344c389b71bda043408491111de93456446805b1ee61f744c68ec9086e261c04781f7033200c46b3498d806a0f7c27184f11ace06640b1498780b610dc87b808f04be06643dbce9f05e6359a27ece3d111a016c3248625083a17ec3db89871d3e3454326826110d2079c7b987dd0fe2359c0cc811f011e120476483cf086a009c77a898d05d60bd40b184fd1e0d26360f982751a0e027488547b7805200f401c80371d92359c68384f104ea1eda4c3c19d0bf6016c889808f04a639dc02b841d0c4a223402d899d0fce3b2408f90f0861f0a54771800b130e3c04312803b1a2a0c3c1278e76861f00ec20e888d00b6015c1878d670332047c04787e7133a17e4764430f8076189420e888d025a08dc764861b133a43246f6830f1dea039c68390c3034e04244c64fc19b523fcc28584029a2b223402d8091011a06646b382371d92267621a89d0930f00ec005888d00b6097487b860f01220234764820f087206646f68ef51ace0434278899711671bec282488d80b632ec11c888b1c7a00ec8898e9f049a0904894488b849208ec1238f011cee1c2c74f47b78492108c4cc430f884a04344e04295801622c402d816b02e3261c780416f9f960d7a0b5c05b1f5d002e6d0800b1a0e00dc0b58d31009a05bc771805f02e23c042188fb9112a024473b850b0472097c14f8e9f0656086486787ec82e305bc771805f02e2187c7d0816f11150a0e141820a82e305bc77181710a1643bc7a8417182de3b8c02f8da102d634c4026800b1a0e00dc0b88e77053e090c10e87ed1ee243bc04788b30486067c74f832b0529)) (q (ReplayFast.packedGroup 6 0x64c01351b78b3a1d3c0d185730f2d46d61e783d308ed1bfe2b7914e8ddf1bbc37f85f0a3670eec2d6819503a146c62cc859d175d46be2b981d7233146b61dd8183039946ae2d68185039d46a62d6818503a1469e1dd819103994696255859b234715cc0eb91a1a332467e7b785b6a33b035c0e3519b8ac6157c2995199873a02bc0da519791a6075c45b51958b1a1e343799193875a1daa8adc59322b546062c99180a25b0e0c1bf82252259461e2c99186a3230f0415ec71f0b561e0215cc2bd07120ae28c7c14d218545d61d29174a31b088c1a7518b829a14028c4c43d2131461e0a59180a30b03447b151838b0a169c3c485c2a3030eb40e1517f81a207028bed1590b8a160c264517b807202428bcc063046145de2d385c08f531a643d45175829606fa8b9c6150419443e096910ea2e30e7482386df0fa222748ae516f8af61d7a8b6c7fb0ef145ae17681b6a2d3212c4489167913e45961da912aa2c70e0c1bf838104460adc3bd834aa2c30ed43ba515f8ade19d4258914ea2bb19dc2bd8760a2b70eb47ba51598b4e1e2c2e0485b8af6216a8abc3ad1e1d45562628094a2a71ccc29a51518c321d128a7c43d08ad45361159060a257168c8954d3381da34ca8a5c39b0dbe1d72890c3a9019e06fc09e814900da02148179120819713042c185be817f032c05f514993f20d3a05fc0bf004d451e3938532a28b157c23e51438fe6226a8a0c671087a1d7c89fcfcb08a544f63fd8774a27710f422951398dbe0bf289bc1530a0544ce2c39132a26b169c3c485c0a2673e3c0e1803f018604f401342fd87360bf43ae5129875244a2898c4c10b7d44be26c812aa25b03dc15a512b8d321dda894c5871f25448606781bf05220a2c0a49120a24f0a2c890c615041d44763b1828ca22f07ec18f511189aa14c2887c6d906410cce10a8332a21b161482b510b887a124a884c153064144060318026a1ff0a041c982e91e9717647a550fb899217123d4c7a90eed423631d908ca1e316a479250718e9e1c3416c9070a0530efc81450ef906e1232876c5a3087a43a2875c0a90cce0a427afc6a30eed0bf67af82fca1d31ddc41b8492a19f0e3414650cb815206da85cc1590385203640688a8a16b1bd43b550998fe622a2840c6f30ed541c64558778a0d31c343ba50578b4a17027edcfdb08a9411e1cb8575016a40ae09981b6a05303e478a500b8b021702804c0f905753f7e7aa909c9fb720b43e64fd78c8242927e5c80d11353f161eb84529f27033c0e24f6b89fe3d960238e269e97179c3434f1d808a082a783c22305693c0e2c381c49e0301a42044ef58c0e0a8a771c4f100663dac1ef4ec98c1e3a7e01d820c9cef091c1514e3d9c6e10c40c580929c6f10c47a544898f560bd42444ded806a1eac7b6907c9b43018478e4d678c620872698c12105d134560318f929a0f048c0ae4ce58b5a074265dc5a70f0132e6032901e996f183c32c4a9389ea3f6a51ec49314731e9440c4a0f9b5243824fcc06313f12836313864c940f189c8034a01a05208724e9c5e114712746020820c83e30bcc0f8488d8c3622323e9c0450fa512063038480933b1b3c1744715807e1c524c6c2331e6642aa4c3c067067a42aa4c2c0450c320c6c10745298a523e0a4bbc5fb054522c630d804907ed223602490c89117181c1ee9015088a09c482a48098c1a10cc07347f7808e3d92073c04301cd1f7e22b882d10311f6630282a28faf142c7c147d58c5642023e9c25b0c1e1ede188820e885301ac21447ab85ea1eaa3d8c60707b910b631b842c8f5718140fb47958c0e38da332c43f0cc9172616e834c89133f2c1ad442d885a200a141c30d05050c3e08890ff011d0b5602c810f013a43b2151c02d04ea405214dd0eb0fb50a56029832b21f1077e30c820e83b300d420b81d903ed046e16e83b90699002600488b1023507762aa853282e317547d0411b8012017c08d8170823b0e8c7a3411ba2060022005c17f025500260048e3d00163b8c08e827103ba3c0431281df023608e41278e770536015c0808fd9053e1fac3fb82d483bf3b8c005810f02264424698411b823a002471e803b1a0e046c10783a303bd046e77181dd1e021074312811b001238f401d861b0c323b247838745005e41f44088da921c2076c6d041df823a3d1c1488ee303ba3c0420e811b001238f401d800b052a39dc0ef829b9a6204444e8429587120e3402e8231012608cc1b1834d0bc605f481741df84860a7c55d41dd82363b8c0048e3d0016097430781dd08323bd40888d310cb218cc2458f0283bb32ec0048e3d035639dc12e803b0c1e083c08d800b03ba34c402c810f0126077c74f824115a1077e6838ded023a0e8c08d8ee3001238f4188819d1ace06fc6d08535034e144c54941dd9dc632ec0048e3d035639dc318811d04ba00ec307820f0746046c0058101053e440477a81131e8e2aec86582411b423a7c0edc05b033a024a0d5c25d0076017489341a98c1e083208ec11b1dc6002471e800b023a021412e8f01083a28aa08ec11b1dc6002471e803b041608343078619023a024c1b88744823b002471e860f1e02189430d8ec9082a002c080805d00b6016473b8da11a620a7c865411b9dc6002471e803b001632ec2088089010e046c764811d1dea044408984391a62341c780802f0136) (q (ReplayFast.packedGroup 6 0x4a82981c6f904060c8a980cf3b02cd4bfe1008322a5fb19fc3b752fb87821a9c15b92f98c8649b297bc3c10b5e3cec2f892af0d4e0afa97ac5570a613d7e2d18f5ea5e70f0c2d792cea473195c3a4413b870e0e3491c41378276000c09b52f18aae158c23f52ef82a60b7c97052ed83d64a92795c3a3077e45d479580c301aa15542ad884d25b6009a975c0a90ebe4ba67a9921c823b224c3e4857f243a1d7c0548667023945162aa9144a1d7224c3e483a30afe443c90e875f071a43aa95cc75725714b9e1d182070df20c7a349c1810d254b9602c8090a537036c94d525d87864972971c2070df20c8a970c17b225d4b7e0d0805b0121343626a8d0ca5bb15fc3af52db85be3cc2968c57f07424b440d952d98ca61be43a252af81fa4aba96bc205029e0c8a96ac2cb1685499e42d8fcb24cd46760aa919ca5a7017413052d19ea61f0a967d2c722e94b361029038a597035401352c98d964342963c1d3013a4a1a962c5af1e494b0e0519286a583050c0aa8026a57f02c494e52778b1249da82cc3a520b1499e2bd867724cd4af62c48f3a9107220c0319030a183175486052bb8152487295cc26b07254ade34183e4a56b37cc6f486b51bdd4ace1c6838321a54ac61c68383063d4abe07d8026a55b04fc01352ab83a2049c0cb52a985c21b5a953c2b3206143468688a9291f70c7c1908045041923e647c88fb0be13f9e17086ed1fcd221e265888687eb1c7c1fa52a585be009a951c6f90e814a861d18f311e920b842f8529fa072074a92ac58907c6495427f529d905a499294dc591038d4a668fa8324a52f054c9285295844a03f415c50b98b220e9485c884f0386213434792938286009a948c2b7251e0aea869cf4921a60e4a947c06321554a360e281c3007e4152945c3c11f0d4a261708392a497492c1925271874649c2943c1d103a6018407f528580b240ca941c01f032d4a061688b18a4ff132c6f2527d80b21c5293dc36f24f30b4c56c4887910e10ea118c05d046149de1f18476a4eb48c48f9840aa4e712b46f25271851a49be1808392a4db16bc1e18784a4d705640e352698d4e17c291fc58d247d499e05992658942453a931c26b0cc949863e1812d0db2141292fc3a901b60a4292ec0e92061496e3528664a4b31c849185257874a42e292ac56308ed45be338916ea4a7054c28243e587ca1872928c3e30a094666425857f1ea64662927c5f1249208b41a5524d840617c2925c38d0525492638d87250be148a61d281c2a24348dc8904fe58e9e3f927a0c4391e81422e318908a83b3181c0ec5077884641da7fec4231ff91a3e007868ea44b0edc7af520f8c0a483a88bc4d523151bfe24e86fe9ef3040c7bc4a07848a281a7ecc3a3222d07c601881f08f2b00b43ca4999806a26627e0c0331f8109960278fd883c7078c13251c7873a471a834c3b520d1487e1d39228a43b0e84912514b80be48723d8c0350f61359e02b8d668aef15dc8a54a9380662a4a294c63d0a5145761cf915c9f270ea47c950b98b1a42e289ac58522690a0e02082829c67090c71951938616487a88cc04922313f562c991929d930974764440d886e3f52035c06b0819491e1e086a7044e3d6a922c56f096216da8e3c57d238d490e2d485c0a48305d4239828aa47f070c0e2809d1f1548f60ab81c6a21f0e842bf87c9112606cc88787c2a477088c83050698b4241a2858c57d216144ce1d49132a4730b7c8805237819e45d291ac0d1231d48ce1e181d2a29316bc1e1878506d6060c8a487148273026c01581389fc73f8c3ba4f0787723c1a918c5af07861e02917c43d0aea154a916c5550aba44de37d9136a457060c1dd8348a4531bd43b45227871a0e040fd828ca2030adc15d809d2201433e1d190cf063d48962bf81b4a44716440e252218d0a1db2858c0b103693cf638e90b08e2b0f0c79e44718d462d3222fc45f08e215a21bbc37906ee2062072c03f0372039438a521f8242267290ec42f23e1486e30a8285041912067b987dd0901486621b8e2ca42f00d430383de9ffb09147fe521580b6047c0cc8196a11743848458294a4271974908c63d0d51483e17c81f6a41b00347d0520b8b621e3a904c6a90e3e0d42903c4670d0d3db63038f6c89fb181c01a84fca40b034c3434f6d806a3db227eca9305f213f2500c63100ae1ac45005203806a181c80a5027803a409a7b6c3dd1eda4052900c297043947fe2fc83dca3b3109c8ec483d907a1d7a8fec46702e947ee31e86aca3eb01048fa50d18f3a43428fcc18b034147de0cc808ca3eb1854143820ca3e718ec35651f1822600dc04848a18afe0e843af4139914204e28f7c71f0a5d47b601a860723da3bd28e9c613007a10d48e951ed9eda0f728f5c42b197147a63c3876aa3cf1ba43b551e585161a328f1c9ad058a267a806d00d0171478631986a8a3bf069c52c4977849225da8eec04719a9476e32e9020a3b3184c8e945df8bbe1a2a8ebc6230c994756102828aa3a7119c1f951d18a22258255ec32d1579473e379850280f7042403d51cd8136040c05c4f7988a23de28e5c639046547261508fba90b3162c1d388589f8f14447e39094a38f02d40da51c587aa0f4429851c38c26184427f51c18b5a1c9c0ca8532a37f1d5c3318568a37b07a40f382b49167056c45951bb9ec600fc8c051b9831e) (ReplayFast.packedGroup 6 0x162c8404493887a128424953db83fa036414753d9806e037a9ebc7db0d62359a793c3c91e4d4f56256848ca7a70da41a553d188be13fa871c58f0cfe1bc43b3476d8b1e1db43b586790cfe438a9e7c6370be14f363798766a7971e1c92c52a187764a82793c0571e4e359a9e3d3c71e0d4f2636c8f1aa78f0e3491d53b787424eda9e2c4d909ae0ba29e1c3b30d3616848384335876a1c3419a90688f3f04bc098879ea2931c848a4529da35a060c94e922aa57f4afc44c53c185c60e4a9dfc60f041d4ef63758800a7771f2c14753b9a6fa158c7fa53b78f92224c79782f70f854ed61f5861ca7671bdc3759268a7630be43e153af8dee1d229d6c3990af204cc0d953ab8e2e3cf417483eb0242141289cc57f026644e29d4d2cb1ea645ba9d3c17b05d1448e31a87288f97012489142fb8f961fe417d53a580b203fa9d1cb7d06ae2d829d0c011003202329cfc6f70be11d862bf83a10ec248729cec291051a01040ef539b885e14c29ccd249216b0f541e784fe8dcf0e9c85a46e38dea163c9cb45cb8dce172c37152698d4a49a20afc00d02bd4e5e1d393390edd4e5680087f4a7270c84022831ea7230ad415d92fb20414e3e011801501b94e361d387010b161dba9c5c3ed02b63e129a3c3bf268d4e262c4847f0ac6141a9a3d34701fa016c0e64deb8d3237aa9c3c7f500760c724e8c14b13a245d208ec11d25014e162ae81d4a707121c68f538184da031479a537f89aa4df61f18f84a29b06448a6537ba4ce2e729bcc40b0e5649b29bbc6110d1108261048322a6eb019c15c537383d2079c15b47f5863a4d74106427d8fea09f29b8c70d0ef1426e3ab909aa6df13542c483e309fd4db60c8818d004d4dae9b3806705694a263aa9288a6d300fc0208322a6cf0aec15a863f215547a62c783a70dea47a27dfc5891f7d4d961e192c6a6c7003407f5361a68200dc00b80dca527164c8ad93010cba102a93ec6f50f0e3f528ced27d011d213e2c883a523391a3e92b83a50b2243cc427868f252648a29afc1e503d60c7a98ac3bb262925664ac895b004d4d5637d858d26a927469ae89d106394d7618e8619064143f616e90fca49b1c1c3a0505982b2416419182e124994d560ac8f1aa6730c7c30a88faa5ff053c97f530580b20232969c58908ed4a862d6819503a91d863e88760a53b4ce41a6413b8aca156c280411da4f20dbc1d192d524f204743a8929d0b264d543b7867b0d023f6449d82df070e07ac1339305074607ec14592d3027618cc95052d381864b4c013529f8b5e3cea94ed29d253e27b294ec11d26ba199c9aa816d24f207ec5ce857d01624a740d8812d06de0c8a9aec11d26aa4a7c93c83a30ede162c1b781fb07463f6419192b105be0a4c01f815ea6b7099c146529f951a49e41b681fb023a1bd40b68fd925ae0c8c9588b9d025a15f405881b10f9a20b494f866724c94a7e1c3811d0dea05b493c81fb07460404149929f0edd43a62d190e8a6b30b741dc8392a6af016402e82b4a6ab1bd408e5351830e45329a6c38d06120a32980c7512462102c2d7863b26014cb614381c6a64b0e8c180934ca61f0fdc458804305154c161d18205262d4bee2f185e90d514aa61d18205265906c605881b0823b04741df92a8a5d7157c06180a6a5970e8485852a9823a0f0c9878bb2a54f0e84797527b89b61c6437692a8823b4b5493d92cb023a4a9c99f411da5960d94965927b25aa099c08e863f24e349c4354411d97664b5413382bb16fa0ed408e52cb97624b5493d93050ea624dc49d92fb1e62089496592eb15194c1649b893b25aa493c96a826717662df41da811d057649ec5d892790c7e24dc49d8267074607ec9758225051a2a3432e92cb25ce4c9208ed2d517621a64256811ca4f749ec982533f88161ccc9365305a5aa099c15a8f5b126e24ec1d180fd01f64d443a9930525b6081c957828d051600fc308933ea6a324ec49b92d51eb6099c15a84ad0d222ec45d98f55023a0ed45be82dd069618ec9a8411d8b4603a449b893b074644ac87488a3087a04745ce8a8d253605540a192aea6a736dc1968dbe9be71a646f952718eae197493853519e661d543ab85f0a64b4c9481052fb84ce1d4c97d8f33131a4a3c0338714823b0e8408e534f85ba0d2293ec05b24f94b2e1c682df25954cce05493328ec322743b0534d84fe0e4a9a5c1d100c2074a9a4c3a302aa03540df5347811a4d0401c81bea68b224444f9068a68715740e85341806e0232975c1fb07460e849758fd9063a1b6409687c31ea63cba975c57f07420e349138f3f0cce4baa99fc3a306460c8410292a4a67b0e34145533b806e023a99cc64300c608ca99bc7070e854cd61838392a6671e9c90e533185ba1c841a5530f96861a6c3c7930ea65f016c0cb50eb874243aa996c03705154cae10390cea6530aec15a863f264f017485553258eaa4a82965cf3f01864b2a991c4110c994c86130805d20814c7e01c8322a63b4ae42f8924904520d2a982c3c126094c6e2778e86a6330efc798531781aa0a2a98ac727032a0d32935c58d24d5493e16e92e71e661d5492748838b5e0f0c441531385be047c18e529f8aaa4a7a988c5a124494c3e3578df2a49f0b7479983b90eae493a986c4cb1d394c2e0c281a0a6131bec0a98322a60f18ec394529da53a1f32982c6a70d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec78b8f8d1e562e742658ba516c215ec21e8ca509a6450c8f34475a5aa4a0491084ad126e24ec8b183bf2352168c1338101151a04149d591ad21fe4ea407d838112ce11d29d5c69917562df48b288a3114e224c3d287c3092a1b641fd923917254ea60c1886321fe088c1a78f5508ea492432e93daa6a716440a49352a2c748848b1903ca7231bec884537984c64f0a94dc3a9253548869109278a47b16341d480d524794dc61da8172a44308e4910535381ae070298ec2e324754c3e8dd92ae90cb0784432821aa6031c6426d852e8da3190436852b584c60e5c1be52478d46124a91dc369247548860bb92212502491c945cfd5075a164c3a892d5077e099c1c99193038549ce8c091bb02c5491e0bb92212502456c7ea86110b2619ec49b893b110e0da492485f10ca21d1a910d16302ed479e1d4839b22de15dc5ce8ba5029a4a6a8cec2570e8d45b6449916ea2c74a045d88bb302021a642568f17173a25a626586711df2200677b8f551f910f961d5922082ef49e41f281771efa05dc96a928110020f924b3c1fd27c9200608e8b61151a2e2c7a98b9d174a24dc49d924704ce40dc4b386a50ef64ecc4b485f110020e0417392af1b6307f45b7496983fe195434193b492cf24ec49b8a3312ce16bc936928b26f24a5407d8db100fe3e24970802692cf0f0411188630e420da49e9916305ca3d6493448878756479a1f2d2d5250205dc08e810122da1d4c1e0896708161a9491885af248e099c92c82bd12d240dc9a581d11e7a0acc0ff865504c20dcc397932f002246741f286830c26221a4b3cf490756259a4b4c96927d2484e1d58392a2db05dc96a840b0d4a48c4940811d02022d84546893b126e12b47a98b8b174a2e746f28f3d276613340ff8655256d43fe11183672455435e84985631ae53fee0528d729e5f4ec47974d738b1211fc6b9847c9fdf0a2c32e8efd8c2a1a1a6b7c3c30ea63d246b78f749ddf007c00c80fe9be71c7c83d4def8e421e126d8c5890ea64f149d5843f0ad135ce1f184cc9adf19ec9804ce58cce0a3a5c5c3a127512dbe06c828a82ef2ecc0bb8ad894a70b941a5486384460ee47ad43e583fe0a3c04783e520711b5e217808e89bf137c36b4765876a45b419b4289899a37920bbd2d5250205dc1d58381077e099c14481fd0eca09645be83b514a63e1c15a8691044e09447ab886294a74b54940817707560e0414481fd0eca096452992d5250227b40fe83bf1eb64bec7ab8b7d01f61e3c6db8dbf26a60cac6fc8d730c7646e43944a53850a0eac3c782b304a24ad23b2c9ed077e099c11183691e0e48ec7ad92fb031a4aba144d28125aa05dc14483bf04ce0a3c9c8928125aa05dc144828f07561e3c1df82970eca3d6c32e92130d5219446db8ce11b5a37a46ec93d712ed1d961598df285130eac144876493db0efc2f285eb0d524dca431c78f10c63fec394874690c704746df81d313da294c2d690d68ecb1e3c0808def0cae1334939425b8d723be20bbd2d5077e4a04133825b0ea20e4c7a481771e8e0a2c33d81fd08ea1d947c3931d05691d9608e83bf04ce1d441c993e90d0219ec3428f49020203ec9578443099612b49b88129024a17c411386511eb6484c31d88630eca15a42d68db11b9e35bc6f1851d06622e2a431d0811dfa39c46ce8eef1dae4c3c43184171d8511d61df826704463c1c17193e71eb505de08e83bf04ce43fc0bb8f87056a089c23a867b0d5111d613383bf0ea20e4c23a8fef0edd11d623a899c82ef040487f83bf04ce1d441c9811d02ee3d6c7ab82e9002204940909039244205b439c81a1146505de08e83bf04ce1d441c993e91e9204041138ce526b61a1433d8681099612b481c85f102ee0254021803f0daa4fb43b285071a7237845b78dc2a7db420477d8ec31aca2dbe27a82f916dd43fe1df87511e92099c1c982231e0e0b8c7ad803727cd096e49d825b25024b541338f47077e43fc9c8cf87056a197498ec2270d5143fe94092d504ce0a2c0ff8f47077e43fc343865d049e3d6a87fc267077e07940fe92af26e21e3c0ff93ed0cfa3d6c9f885f084b74a0496a931d04b5339607e80fb077e099c0ff81fd01be009c9b893ec84b724dc49d878f25aa0efc9408267023a096c6728f87056a3d5c7aa91db049e4d6a672c3bf020240e426584ad002207f465390ff26b5096e96a83bf2502099c7ac80d9018e096c7c382b51eae08949c88027213611d609281cc84b74b54940826701b23d643c783bf255e4dc49f68f5b27de049412d865d242611d435486510c7637a46fc8db71ae637646e6841710c5096e96a83bf25023d6c3c7935b27e2339412d8def9bd21b0c6f74ce58f1e3394394825d0e8d4fc6328863b04b21d1a9f7c3bf18760e4a9f6c267044e0acc2f8867d0cc94dc63aa82e707254c761df826704463c1c7ad80fb12764c747a3828b0cba07940ff81fd06d24dc298ec2671e0e03f407d83bf04463d6c080803720723d6497d8f57263a4fae2f285eb0d514c761b4802705c64c729f4c5ed004a0ba29f3d2fb255d4f969ec828aa6e349249b6918c8d9f04940e841778d9e26749c88011207105ce2d09370800b05dc0028172a7c71bcc0b653c99e5e1f0c09693c8a7c30e6c8b74f53a75a3d4c2bb53df8b5a41ea86bcb6117564edc2d090d6a7bb07940f38260a103) (ReplayFast.packedGroup 6 0x39632a86090c1e194c3968731042e2e54568915b243e4b548b1876921c62a145ac8b8f16222e3409981ef016a19d46a380e519cd085e32a860d0c12183c32987350e5a18d439894510bb217cc5ac82170e42175c2f9891b172e3d5434c8e4105ea3c2a48dcb97123e246c7438eab1d42385c36d86710cd21ec4408885f0d2a1aa47534217923e2b445ac891b16ea0d5c7438eab1d42385c98d86db0ce219a45c78b8d0f62162440884ff10be135410b87292062394aa28ca2b26122e3ca288673219e2c42a37c7c928db215c789546b8b06456298dd31b1d5551a620a9464a8cf18343078e37289551968528e94a8c7160427f5461825a1412779c5630ab213fa2dec55d0b793aee77984ef1d755146a288f08a8bb00d411e945d1cfe1f8c277945f9f6e0f82a2ec1f9047a0bd473f545ba89639a411e8e94a83f1674a0f54598b1213fa6d9c03509de0bd46d95457812a3b0c77d9455006a13bc6d9cdb307c1273e25b84bb139d515604a8efb05ea3a72a29cea11c7e08f473c4f6989de3da20afc01902bd51462778ecaa89b1604a26544fa046172aa26c4ff0aba1702a25ce2b082a3882925c3a303f6492a86ed1c30d0e1d5c86e510985ba0d8c8845449877e16bc81b81d102f64abaa10c6f52841511e2b9898a8eff0f043bf54458c9e10ea332c6790cc91bf633f86fd0edd22ae3a7826311564892a21c39903654cb6992855b26594cc61b29330836315f40d8523986e648e28c5c58d2315458e1d59162a5ff0db497f52e182824b8292dc26f24b53d7e1db8f5ea41f160492144df8062483a173c2e709bd14a603485288fcf015c3f34ff380c23fca445c035111544069b99100a0e30ed483850f582d243d2207c061081d42b61e390ac907b15c441e5441874a4b049768324a87f28ac2a08a2ea87b0ed4598532b8c164caaa1dc7270a5d50e6568853f15ad50de18f94358fee0c72a19c39f0eb920860c58820929b50cc4a6853b12954c261b89308a86714fc2a08960801704fc00554318c2e0fdaa17c8570b6d50b629d8b90a85719142f854298a762d02a13cba70a762eb24c0c98112f54eae3e0852e87e34eac1f8532d87460c4499654258ac6156428154238f26073aa10c3a70edd507e7f185b6a83b2e5c2a08ba8a8370e1c1bf831ea833007c00880e0a8230794a0852cd87460a349668290a82f164c3b75415a6d240e2051c0a30725504e1c682dd252133fe6b081a719fd1fd600882df028e1fd2935c3a524d53fb626c8feca82307a4146540f911a11ea82ad36920a9260629f898080171374005540d94c60b0c537540b8c16183c18f513d8ae215b45d34337a27a0cdaa04c1d71375501e5488ba101622732a02ca2f0a7628c2a01ca4b0a76293a54bc5730ade15b454b53ab80924eaa9a6c3a3269950061d386ef0edd4ffe2c78476a7fb0e949768321063e079496053fb87e6004c2f853f9819a009a7f6c2df1fd94fde30a8e9e80170b7c00553f5a232141a9f9c703063d2a6e2b885730ade2a6a9f8cb3d14de42c44d653ef9382075c54253ed932a075c52c53e9a4da0f0c9f3c79303a14f962b885730ada2a823c2c37f0f094f5e1c3812aa55b00fc95653d38c260fba9e6c039255a024a58fc451163d06f60cf819d03794f1602f803b012149be01d92e4861b0c3493753c3833207429dac5b1276340f44bc53ab8746010c023924aa7530614298539f8ae215bc5cf52a59e924a941c9530fa7524c3c9cf8aaca7532be455c82cd1359488e0689222a747090c6b3433387660cca9cfc2c1058626529b1c5710ade15b45e053178aae04aa941c01725054c3e16382c1133d3e4e2c68f92a5bb1bac9cf52d58b164f321a2c34503a933961d087c91126487496e80a919c94a0691292799e9e45ba913c2d92569450e0f78b60830f061c115834ea22f163488b46a58b1a07121a2c345072505de0bb9278845f4e8c56c4177845e0f0c2d781d1206e05dc945840b24621d4c96a92810d4a0ab41d48f171e920e4c1a281252692489c8a185db0d0d4c0e1b79302a52707f498b528b87861d4c1d68f4925251b4e06a8149037d0d161a286d282ef49e41178177078616bc0e8903d127624dc0bd903700fe4abc96a417782ee08e493c5247801e4d8a910c19d03a147ce9d0932ea3cf00ec04651638d021bc43b45143a55e47ca818c3c3251e40c2369c12508eb1b4c174422f845e2eca140c5a301da491a117c4752502450c117928a82e70ed438681730ff60cca117d281228611d47b180c3126e24ec8dd9181050204f4013915b0cf63f543088593030e0dac44392490be208bc1a74281a50211d48a1915b1ec60a041d587511faa46048b1919307260efc96a51638ea20eec1c982e305ba4204939514388ea4a041f28b9d096a0eac3a79221207a2a340d180b10afa450c5be83b525aa0efc8d485a30d3210f45d58173114620ac3cb845709a6199c5d2858b1ee929161cc8a44a28746b479280e90aaa165c7ba86670d32499482e8492a057460409e930f235929162bc902a92cf162c27f447597624b543a781010b4612b423a8a4512ce4a02522c475095a1a640809281148a3c5c4b44475a44211d48a1903c948b4a0478b8a44a2870dcc93c447588ea2ec2652c6110e0911d696a91630b464a043a78101095a259c23a927892cf0efc8d48bab126e)) (q (ReplayFast.packedGroup 6 0x1cb41518d1f02de08e42088415054e1e4c32a8ee904ba180c277944b006a0bd43d587db0fc21f8c358887b1f6e1b941f085d1088a0994694811109910a9e68f840704ba0a9a203c7310e5a0a8c68f816f0e6a096c20a8ee90ed23bea153c7310546347c0b78415047213bc153944b1b320bd421442a7882218d4852425b8472104424c865504ba095c71b87930a16096c20f8ecd1c423a9c6c987fd0656014c3df90a70911096e20f8e5a82df347c39882a702de096c20c921904ae39a212dc2571ce105be20382a71a3e08e420882a3042e1cd439686350e62486401e825d081a4324271816f1df60254a2a8ed708ca13e42148d9d0a4e1c7c29584fb08be10fc77b86a904b5149e90a83291c2d119677d8d571ac905be39892191a3e097411c82a30e5a10642088e2b1dd20bd4302816f03e639dc13b8cfd08e63b92214c32b06b61ff421486b10b9d10a63ff87fd10f21ac470f4407854e0f3c20882a3042e1cd439686350e620e143aa87571992329c2f8841903ca079c9af8c97189e319471b879305ea1c9c613832b12090a9e1e78411042e18d43988809133210b4214840707160e143aa83910eae2fdc90485f127f6330c0f281e708ce0a4c6278c65057e32f413d82a711d9101e2088999080e26642088635241910a64cc88090e6211942148cec88cb202439882a3082226643c98cd70e5a342c5f18d1f04720cac20380290092122467444078a4e085c396863521920fcc232845b09f6101a293c52706a126664048d1f04720a8c396873104ae09748e9828f1332342c67e8ce91a1233b417a86050c6209dc0f987db0d62359c1328ccf02220b2c4cf4999a3a6347c12e87310e5a0a8c12b8239133239fc7048e7905ea05bc0fa49999012474c68f825d051e08e4151873114be00b401589991c7e352413c8db31af606645024a5f881a111440491d31a3e097414787310e5a0a8c11c8a5f1a2e3ba4784863104f607d43f587db1a6a1ac40888d671bee0a5c08491e29a2f0bd40b787aa94bf085c208803d2192103423284451012474c68f825d051e08e4151872d0e6226647218e3f0c6209e43f58db31a2e35ec02c8111011e4c240cc8d49038236b417b81a714bd1fae13291cd0f5e1faa70bd005102536ce289879906561fb47b880049aaf05bc26f4d1f8822085c678c6350cb1195632a8ed7083e3ada4dbc4f3158919561fc84190ca9266690c8e2a8547085c31a82a30822196415189990e6a1cc410b803d082243241f982392432097412b8e951c2e394c20c86311d3a474c404845b1d4233c40fa87db0d62099468f8111241e35ca151c9990e6a1cb43988eab042e18d401e840d086e48648648e951d0e36cc6c6805b1e8608e412e82571c2e394c30289b7011e355c08f902319e20a8c3ed86b11b52204c72083290a164cba811d2191d2a202408793831d39355e2c48eab1aae424c78d84df09b2065c3ed83290d62204a4dbce17010a06649848d5705f226da7a1c4370cb136ce39887351332486474a82170e5a3aac21b8db30c6a196412b8e530c624452785c059011d3a1e39887351332486474a82170e5a3aac21b8db3007a04047dc8e530c623a1c88a8d8c9d0f040410b89990e621cd401e843721921cb4755805b21ee023c12e81991c2e4c246ab82f916b102e613c80b8880f3c6c2034db389c613cc86480471aad266639a873113323a746d985b51b7d390631890249b671cc439687351d563a1c6d98e4119e200bc7b44e418e621cd44cc8e9d1b661cb47438e411d423aac7858e17006a36fc2da8f689e1709748fa4e418e621cd44cc86c51d39266610b8635087219646d987310e5a1cd498d8e870472097470b899904e209dc13a8ea119e211bc089868d1faa038a6d9c7350e623a1c31a841128d1339e74484151d05195676184151dad085e10b860d0c12183c39a872d0e6219543ff87dd1b663a8471f8ecb19ce3c226d9c6350e621cb439a85f30ca6183c304860d01ca085c32a87ff0fba3c2c2eb8e411b663882785cd47289636cc20a80351d2a1eac7744db39d0e3b3417a827703e51956072860d0c121cc46d986551a8f3b2c20a8ee48cab36cc10b80e50c1a183c2f987350e5a1cc4a258d47082a00d474a8ee90f56195427787e30ce2517a6a3ce871a8e3b32753ce871d9a38846c98ea71cb539063b392090d723902753c32b05ea0d6a70fc6e50ba20a526d9c6350ca642926a3c2f506bd339e01a87aa8ecf09dc9014655806a13bc17a944f0f55088681181f6842f339c306860f0e62085c1238e20842f085c6a386730ce2339c07286550c1a183c32985f30e6a1cb431a8731083e1054a2b8db30e4e4c9ca2d945d1c121e4c02f914b085a407c3b38ce91a2e35ec0298e41005e0cac153862b07c23d0c1104db3882a17cc71b94671b663ba26a3c0e50caa1834304860f0e6a18d43988ecb28a6105402e90ab1dca1c9c71b4ce781ca1cc439a860d1d0e1054329863528c9085e10b80e50c12183c39a872d0e620b4c16789cb1636433c1478b6301a62e7c257811328a9246e01a81f88ed3017c7d847679c4213bc721421781ca1834304860f0ca61cb4398921f25aa458c87187670b0a085c58a85411631085e10b8b5d173207bc33a8e3e842f085c33a8b5b173a07bc25b9154842f085c1ec85411739085e70f85412285) (q (ReplayFast.packedGroup 6 0x31c452f909518d11ed611c865b0d621f546d483850ac20e2c2ad902d17ea330452f8c39192639042859215181e070c2fe808b010a2a1496381a717c117f66d48e410a1608e47f9808914550266440824f0cb636a404c8c55143e17f43ab87531eb917f684a8c608133093c12c88810472196c2fa886b1f4621a47b987b500760e2c1c781e50bfa0d2c5c285d501322ff411b8c53085614dc2718fb31e01026631e8c5d07a2016c90a81992372101404c808f020203c45f482a501dd2e1612783d100761d5c3aa855b0aca07943eb85f118a618641018c5f152633b45fe45fd87a21d5c2b385610ab6079432087930da21f5c21786150c32314c62b8c5b0bfa317a440c8811fc222040008239049e09642fa88691ee61d5c3a98b8500ae30b461482a119e328546474c2d87220e2c15b863b0fae31e42fc83df09c6203c83e8c03192206647d54b85849e22043ab839107161d4c5c28f5d056d2e162b0838b170a33c45158089185a25e2678c5610716022c04289c1185b04249638bd298532cec0458a16910308e412782590bea21ac7e18881145208e42b087530aca30a4630835d185a022c51b870d0a5e28c2616cb9714561c340c28b909853015c649832d06b92e166168057185128a6634805718a126ae62b8057191122061278259007622044d58902943f1af462e49ab871626ac5148a1e94bf09641e8825d0eae1d540f2863d22a217c2514c38b135628a43638c6a94530cb43638ca29357016c088842f011e46a478049038ac20e2c0e94881871e0e2c12782590696000432d86b10eae0e443a98881056a240c4d58e3305421acc5f949ab8eae1d4c5f482a50d663172481c23904362ccc5f4842f0112315c08389aa91030f441c7838b049e09641a582390cb617d44348f730d621d5c1c8875503ca220410d8903056e18f465c91eb0be210bc629861518ae403c62d490392062cca440c24f0eae1d4c14b888118c20a8466086b38c7a1aca440c38f0716093c12c834b0ea622044818cb9170a1a8c62e49038ac2156c045842f18ae30a42df85b51451220612782590cb60a8414b838f07160d2c02d88811206022c04483d10eae1d543a981e501fe4a0c28584050e2617c435986cb0c3232fa481c24f04b20a841c7838b069603a41fc8753170a168c7af88a70f4a1b1c24a465b90ce204412c824f04ba08e42fa8c6d18b2196c64590bd04ba093c11c825910ce17d462c88110cb6322c3188057007607946578a5f043a1fbc4128e410a16342c31d87d718fa33c44814d0b87220e2c15b8cab091612145f88c9900b2044407f809d19fb2f6c61881091359240e40887570eaa0e2c2ad8753071e1ca42f8834919621cac9cc8cad152613bc603894b0332022401283910716156c1c786d90c062a4c277907d216a301c1ed802f1206058c2228bdb056a3f6482a4cf184ba08e4127825910ce17d463e8c591022196c645863100ae297c10e87ef104a39042858caf00761d541c5855b0ea60e3c2b285d50c32080c3948cad06922a4c6038ced8332047c8544a5f84ba32bc1278c590eae1d4c14b82a11956285631d86b28faf1d5c3aa81e5079e186c2f845fd8bfa13bc22483da8cb709741278c5904b21d5c1c885670ac20e2c2ad856503ca0f4452f8c7d0cb632bc36885f30c2a18640ff84ff195232b4277907d07b600bc222844917b63264836842f056a2fc414f8b4a8cb70974127825914be31f41e383d118b231b411c87570eaa0e2c3a9838f03ca1c1c317832d069628542f885f30c2a18646548cad0d96196c65587d710cb0a5c35947d798b20cb4317805f0472086c3f688490fae1c4a32dc2a10cb6219250acc59065a0e441c5863d056e32ac1508b330116285252fc3d118b231b43ab83910ace1d542b0838b0ab60e3c0f2861b08561b442f88caf069618f419682b719560a8459945f580761d5c3aa81e50bea0f4452f861b0be218f436186bd0d8e32cc8ec8c9e94bf0f443ab875503ca297c2f8861f0c7a406c66bc6bd1901297e30a861914be189c3618c5a94bf1b0c7ee8cb48beb297c2fa8ced19ae33c45038c7899e317443ab87530d5218ec85e8c8499db31a42e88c6699d318943138c5499af31542e88c528beb1d5c3aa81e5079e186c2f8863b0bea1b0c62d91d3143f1b1c62b45f58bea1b0c3638a1f217a32348e98c88943f00248e98ca28beb31d48eb85f50d8e287a52fca5f199f1af46474a5f8d7a1b0c65985d11902474c3638c9e943f31bc8e98c6a93b317e42fb8c829333223425e88b0920b18c411d82651e42480a476c05d04a6024214dc29b2405223e13b901490f3017401d824f01211eae258867110791da633a867313b117462fc84170395173e27786030dc9171e288862d0e250c1e1838d308a570bdc86845278d363f92244c39f0ce620f2072c0e519e111963e48893111e1f0a22fc0310c0a07e2203c23d21150a9e1d18f3125721ab212dc05b0072287a0b7c2a30e5a1cc468f823902de096c12e82571cb639fc70480351a2d096e398872d0e6a0a8c68f816f054e096c76184071a460a7c766825d1c420bd411c845f0ed23ada22fcd670b8e1fb2203cecd047210442168eb704ba0164088944b05ea101c047845f1c2e0cac6c9445f9d9a066428283231aba13cc5ae44079d9a00e403f8505064641146ae42a78e62) (ReplayFast.packedGroup 6 0x16c01d8099070a156c0cc91e72002044c0e24abb89de0fe42b0856502d2144c2988ba282f3180c08b8311180e3f0440b8fa302f23074289908e800f15942ad84ff0076045c04c8391071618944ec8007190630548708c23157635ec1218c5e9577001c55d4c15822e207c7b98fc1181a0c4455dc24d18e50c4604c82bf06222aec30a8be51e39001e0038c15022e18941218c5309de445260ac007182a3096121824d18a130560bc8243182905e601d80990ac20e2c32d9112800f189408b809902f2001c87088231092309427784f3190a300436585c706520cbc9938c670baa0afa612c1172229001e4ec81790076045c04c83910716355c6bd8c25183213bc28880071f8d35ee02e9113067a04449b382309aaf05e4072874482f3189408b8099067e1f040bc90e11aad05e604c8643264e0ca419f8117103e208c7b98f711af601546c9907d000605e26c9c24d18cd35ee04c87c1067e355e1268c1682f3144c0bc4c5d8652142c90a4c2195ca2b8436f8ac0957700ec188819f2742058a442c05711091ede088926e857f01143db413995ce1a6c55d40e58ac20e2c32d809900764efc21c926f012e024402d856107f20264307909d022e0e441c5856501ca1f1415f83710a7204e25f2c391070a2f925f9c64f0be12fae3ab87510d0d11de04c85670ab611e48fa847697cb044c1484865890a2fca08bc38b022e01642b0817180b6075209cc38b071e0d4c09c8c2109162f9209cc17117d22fac09c8bf482e305c46288c6118ba147419782a5166d05c62458c71198204e6120851d21e9045e01d81710132045c2088091079e21946ab41178822026401d80910722159c08b81391af507861958ac8827347c408880a6822f026401d8411012602440b88391070a0e2c1c7856503ca009c08b8d7b23e2044410582eb279a04ac0ce817d270e4d9c148823123a6364c62a8bd917de31e460181e1009e0f1c09c4d93882a2f5c5f68c531802319c015809b03c20a7c1208f269af7104404c803b012605c42ad85651aae1f2c89b888c9acb109420c8c8a9aaf355c20f84151911355e63c841918f505c620880990076017c04993c507a20e442b381e502e2452c08880a7004e082c0058f50841702641c883850416083c30a829082e310440b88ced0bea10440b88ced0fae18f43638a5e99db02649e28d3507220e1463e91190fae05d431e80d319560a448e98cec9a93069c61840e781ce0a420b8c4230822017c0b880991a6a104402f803b278a0f440f28d23041e31646a4841f193135260f082eb078e0e442b3811102262fc45ed80a7009e009c9e68117180e04e627881389a6b07943078cd69a531b0c64d452b995a31f46578c070d9614aa691c7570eaa0f44a154d1f8ea61aa268bcbaf0d462d02685ccaf0e5632c267ec7570ea2421c36386bd193e481c65943478eaa1d4c32183470e5119ae33583da99e31b0c64646b38eae1d4c3594ced8d7e3262674ce311c81335e3ab875507a24f3a616c75325f530a622883dc979b1d5c5c2c7532421287e3868c7518c20cac61246d1883a31a22fac423084a31ea04cc2f1143e026420886d10f260f442fa825904ba1d5c3aa81e50e8a18642f8863d0846335a50fc3910da21f5c31e8099082200ec30d853704b21e4c2fa825d070a109452f91d301ce0a4450f4a5f8d7a327a50fcfd104211b461278259013217d436887250fae15842b287b58e4614ba368c6d10f692206440841b084231e2440cc89082e31ea432c5610716196a3dac38f07160d2c2088391070a1c9430d841d18d23154649832d084a32248e980e7191a0a445ec8279160d1b4639286d10fad1c9620e842318f11b46208803b07220e142ad85650baa107421184250e4a31e46449215111a474c073850305221bec10845fd8d7a330a2fac09904b2093c12e823907220e2c6368c590bea322c2fe832d195e1b442ea863b056e32ac1508411090a122c20a8c9917e231f408880e719f917f62fe8c6c8da31f5c20a8c7c8cb704440e945fd98b2322c84b88128beb09741278c590132104412c85f50bfa0a8414f8cab19722fc22fecc5918da3074195838f07160d2420883910bfa32e432d45fd98b231b460e832b071e0e2c1a48391056a2cc22fac5f504ba093c62c825918da02642088793195e0cb41c7838b06960e442fe865b856e2cc22fac25d049e316415085fd1955026612e80990bea1b4464545f58132097411c865b0d620964636824f18b217d460e8da90ea6015c3188d67102639043ea8265052e0ca43da850b210a32aa368c25d049e096404c83d10472196c3588c6d18b217d460e87570ace15842ad81e50bfa32ac31582a10436219419686d1195d219665586150d7232a22fecfe114bd17d63ab875300a60a5419587d50c3e08644328caa81330264178c5610716074204cc239049e09642fa88691ee6026430f8627170a33a204cc239049e096432d85f510d63f0c35887550ea6220404c8e33043a43e414b83290f6a0bc4320852d0e510bc66d482390d621f5487c8329143e087414c82971c66159c3aa85610ab61d4c2b28c29242a1ca431d8c8f179a3eec6058e410b3e17f41af808b05e241c45cb4c298eae1d4c285840319e1287e3aa875318e218ec394850b0a5a100c63447b5865208e432d86b10faa36a412c87b518ea)))) (q (q (ReplayFast.packedGroup 6 0x10209cc2970d65039635b8041800e010409c8667041605c40728c8a82e310e47648be502e10f6e02d91f684170104361813882e300ec04c856107164b940b880908273001c0728c79191a04e46458ccf01324fdc13891f517b200bc09c8c8b0bf2045c295844523fe20547b987af10d247345f789f918aa090c50641398c2a045c04c839107161d4c21c8f41213a315464782b70272090464b873d18d105e67fb907c81cb02642b0838b085e196c9e240418eae1d4423b83db000e322469a887c800f001c0728179008219ac64c880f1942204c08b809923ea1854126824318d6315c01d833f057e082c65183dd1809204e0208007193619ac43e480f849a3fa4635466b800e11dc3078beb0082001c64d866b0d72327a335c7570c66347a020c7570ea619ac8f0800708ee14ac02087098d8a32a2020c00708ee14ac335809907220e143a9850f008202a4148803b1eaa0832287c75707220e2c3a986a90d5e18fc15a404181ca001c1fc809913f21c240208059021e143a384c24317a519ae242800708ee14ac3628cb287bb0bac9644179800e11dc3ab875107ba31f4307817907ba31f40038c7b0eae1d4c35b91e11901143e21d809087bb001c63d80e5013212142438c8117da27e41218c5282f31a1c63f413b98f61b1c63e40e5800e039423b87570ea204ec77e8c7e8277001c0728c7b02761b0463e413b8c1e001c0728c7b0eae1d540f286b7190218cc61685f081cb001c23b811701321d5c3aa81e502f20f7430780e50892239c56f40e587ba183c0bc80e5025a001c23b811701320794287813b0eaa1d44382872d05d6328c27883588a1f04b43ab87550ab61d442b285071942221427a88e70ce22bc21eec17901ca04b400384770132156c3a8856507ba1864283850f0d82328427a880e8a1f3264656844909ea2ba21eec1790bfe0394019800708ee0f2408b80990eae1d543a8875303ca143c64c844915d623944718aed07ba19a42f888110d6e187c3588cab10be408431d8c59195e1c24409450f8d8605e600384770eae1d440bc83db9dfa326a0bcc0e5025a001c1fc811701321d5c3aa81e502760f6c30c84f115c223a40bc43db81ca04b409d800707f2045c04c83db0c9210ec2788ae087b70394096813b000e11dc1fc811701320f6c47584f515c210ec295866a87b704b404c83850ab602a422581c715d2296c27a8133195a2b0c4fd83710a1d039604c855b0aca03944c284ff07b523ae04c8cb523ea2f7a473c8e517e522162778ae090fb1b0c64c43db87b6039400384770a56326c04c898519421d44277880f95e219c4574474b805e30a2295c7570ea23bf21edc09901ca261400384770eae1d441ed84490a56183c343866b8c1e02643ab875503ca32d433585f10c661214659466b89de23a2295c52b013215841c585cd84b60742295c00707f210ea287cc73013223943ab875507160e3c0f2860f0be218e431a834b18be33141968acc87b70264003847711ca045c56f83f90eae1d540f2843b0c1e2fca072c00708ee026460283db0276039457484ef1fd230321edc0990892112c60491f5179d0c463618c0881cb001c1fc811701320e143a8838f03ca04ec07286190c1e4d74606843b184103961fc87570eaa15842b280e50a5e303c28888eb15c605e6a2285f081cb30143ab8753090a3d746054007822e02643aa8751000e039431281790c32261409d870506260c442fc823717fe0f6c607872b18210f6e1fc87570eaa15843a985650e0e1444442852f11d62bd45fe90210d32302a188c1790c321d543a88099130a04ec3828313070a045c0038c0118ce0bac07286250ab6070c1888c7f0b9a421a188cc2b013247d48ef8bd682f303943128007022e156c2b284ff13b205e4641864d10ce36a48708c19062213cc60a8c008623320c2b2855b09fe02641c2838f182a3004188880f18cd0c460ce89fc82f315942ad84ff01ca18940038117013205e401d831107b621dc4348867046e3dcc6d4907d21c200bc5fc8bcf0226444a1edc6250a1d05e607280070aca156c27f8625022e05e427784f1181a30548038c23141e219a0bcc0e513b215942ad84ff0c4a001c08b8099070a1d441c788e715e200ec0bc8c150642083c562861507b6143e11b8c0c87b718941e488770db621a4433823710be3dcc3358c0882f31d4c579875115e218941fc874b0ac215942988aef0a22144c287850d18462f2c7ee88691ee60f6c2bd843d0f2e228c7a640e5800e03941fc80990ac2156c2b28c7d0a5613fc65684ef02f221f460a8531183a144c577487d98da32b41c2838f180e203e19082f7158914ae072811701321d543a88619130a04ec38282eb0a55001e0728117013200ec00389851fd2077c175852b10fa203c1268bfe90fb026408b80e50076001c4c28fe903be0bac6c9852a901f026408b80e50076001c4c286191fd2077c175852b0276203c27888111b5221f44b0872b18ed25861fc87570eaa15843a985650a5e31d4288909512c22f1c51490210d3231c243ec1170132039401d8007130a077c175824d0a5731f460384f11a160d66288887d1f8d001e01d80e5022e02643aa83850ab61d4c1c7856509fe001c63e8cad0c0605e46368abb183a30541908c070a56083c7e08ee305ee175440b850b0e523f0c1948358982b) (ReplayFast.packedGroup 6 0x1d643a685e90bb60f442268761087a1a1c8b7867111223b442868806857f03ac2cb88e30b4625ac15f840187a20f548f742bf8b3e2592075c4490afe3c4447388c10fae112419d83c5079e215442b88330f92224c4b092a7243a1f0c450812d01520afc36c86671022206c9c4847b115e12fc45f91990cd202ac2cd88f701d61b6c487924b05a623a2075c60321a2217c3cf869701d6100424a48e78fae239c42b87c91126487422888a091cf11242bf8f10918311242bf88e70b6e165c46048e78fae0f3c42b896112962552460c3d107aa16dc2cc859d12ae47bc4af48bd804a007400a8023129a25623ebc94f08921f5c19d83a10afe009400e8015079e008c4c688bd1296215c788895b12b2230421e90b101623f6a45ec98d11ce11243eb88bd12c5263647384490fae0cec2bf83d5131a1f0c44d87a7105e4a9c096937d1e22258a4c6c3cf1b9a11243eb88e70db2283c4b1833b13b2253c2bf8f1310ae12fc45f919911ee06942f1801d079e233404589fd11d2243c1b883a3221e0e3c4c683711b7236bc21c82451b89283e2c490b493fb0bac2f185db07a2007400a83cf0116083c4fe836b0e6642ac6e08dcb1b5e015c7e349fd85d6009400a83cf13fa286417a8c41141e350a50cc025002a0f3c6a98c67141f4af40b249fd85ee0be470548e7929e11243eb833b0afe3d4c47384bf13fa2442473c4e308921f5c2bf81a50eb2165447389fd8b3616dc42b87c911264a9c27987c293b311242bf85550b2e239c2db88570f92224c95387c309e60f4c1e78597089215fc2aa88e70b6e215c44988a10cce1f2490e80a908fe252c45ec8bd12a9239e4a784490fae0cec1e783d512b624447a9896311ce42d245ec3a10afe1eac8b786710a9e44fa3ebc8bd0fae0f3c2dc85bb18563cea4adc3a10afe009400e8015004612fc8a08958929f112445ec3cf1b8521f625e887c8893112419d444d92c61d844ad44498952126422688cf089221f62c1887c88931d642f485db0d0e0e8422487d1113a45bc4654449a43a02a422488ca889b12642548087089a21f42c189111ea61d844b1444d834a1d642f485db002a008c34380df117a1126224844c929b2e2c460491191820474488444d879e25342268dc6929b0f3c66d48bd895a22f24a5c7c91126498495348858cae023219dc94d129e15fc442894b0676215c2cd85b709321d8424e89489357239c27f44498896112440949618f92224c95384f50f8522164a6894f095222124a6c94d0b062524471894b0eb217a42ed83cf0d0e19c44078dc6929b17a42f1915912a61aa434c8c3311d716a479d48e3879e0f542c088e311cf1404472c6d9025a4b42471c3cf07aa518a464c7530b4e3cea442c4e30ae20cec4a68857119216dc2cb8185238921f61e983cf236a11e433388658152204e97488a0901f13bc27892d08faf0f3c6e6476187a60f3c1ea858909fe4b4c23c86d90cce02a43b0433b91261f241e787c3254e1b6409684f30a0a252a09bc1a7026d0ce619d83388e97044c9a046e58cba198415d45df8baa177a35dc32d0542086a110c605006a08842e746b780ba405a359c19d265d17fe1cf86730ae21d7a2a5c46f1db10c4e22591ec857f17fc3a54117822e35b428a8dd6822f144c2888d7081cf039c69b84ef1a75039e27984f11b9103962438d10813313649eb4041806a0f7a003c7550eae045c00383cf0c361f5c02080e7013231ac07284e3057e3264189902114bd0c4e29b8c57049a322485e86bd194618ec64f42bf81ce0104003809918d61f5c08b8d350c6a18e46448ca3216e315a072c0e70082001c3eb811701ca326469a86350c720afa072c0e70082001c3eb811701ca327c31e863f0c760afe64489ab1f8e328a072c04101ce026463580070fae187c30d81170ea21d4c348824d19fa21ac7d1854b0b621e3c65340998082039c04c80070f960bac3eb861b022e0c4c15f8ca1180a13cc3598c990bee297c31e863f0c7632244d580e519451ace04c80070f960c4c30d82bf0ab61594281888d0c9e1f5a335c6430e8918668708c1681cf001c21a8099000e0e1430d9119072247f4073452b8d6a32f223bc4050a5d0f7628880088417323c2888cc080831b1c02040e58d96425481a86e480831b1400387d701321f2c30d91190ac20e2c2ad856507ba039421b8ca9191647d45ed80411fd20afc9968cad0a06301c27981710c7632bc29785111a922a7a0b8c6bf1955010600380e5086e0f7464587d70c360f3c08b87570eaa31b423b8c5920420102072c3dd000e1f5c04c87cb00922234072820b0a56054c04980590a1e05c2295c385071e1bec1904477848242f42428caf0c7632aa072c007111a05d404c861b0aca3fa407243dd800e0f5c2158cec8417322c31986bf191d05c6243886481cb0afc8494041890a32aa003c00701ca34d4020849908ee1b142958c8c81cb010400380e519160f743608c8c81cb03940b8820b07ba1d5c5c28cb287bb010424c84770a55082e35d804082e303941e88041093211dc08b80990eae0e443aa838b03ca32a463e91f50c2a2f6c69185f10896316431e810b19560adc1508b491362021c50c40e587a2010424c84770eae1d542ad856503ca03940b88c7d1956112431e85f10c3232b427f84ef093215842ad8c310b7e16d45df41718d82)) (q (ReplayFast.packedGroup 6 0x16a42f485db00461a1c00a85e30d5201ec00e83d307aa17042b480af021a07c621c8952821b001c1c8869919660a340864023802a17a42f186a900f600742ed83d3079e0f542c184bd0cb2254c11c86990b5217042b487370e7a001c6408cbf18e237b46244015a0ce07c44b68699079e04d42f485e30d52176c00a80230d0e257424f8ef11d7a1144681906301be021c46841f1a07604d42e2807b0bd2176c2aa85810b061a1c0f880870e621cdc4658671093e0f441e78ed11d761e7a0f8c65711be0b4c45d407b803a24840f885e90bb60f4400a83cf004610ec25e82110d0e22ec49389410ce20ab43a988c90442161c06f807b11ad0ab62f485e30d52251c34c8f0519660882108c5850ea223aa0f8c3d1079e04d4261843a826b007449041198e0a1d22086c6710ce623d2057c385044101ee0588d08804b1694298401d821a0f3c00e893b0a7e150449a892f118e445c45e88d7128203ac0eb88bb022246aa00ec01d015e0f44012810d079e01ec2dd85850b06250449386711a8d01ee1ea83d1003a0464297841d082a0f4c1e783d503e1009600e841d082a04341e883d3079e0f54012807b023204d449a852f03e305bc63e8568826b0fec00e41198b4a02be1fd893480f717a42ed846b101d009649d853f0a8224d44978401117a21f43c788e8803b043403d801d004a02bc43e40258bb6007401285e90d0e249c45e85ee815f17a42f183d108de11ac26088c911761aa44a3869919f604246e9401d803a23cc03d84110bc6176c1688659026a22ea00ec01500f6104408680af051e044c7dc801d011e009445d854b023211b449d81f1059624020f8d35b06fe3d6c46492fa815f01ec2ed85e30822097432c4025804a01ec09a88be804b043403d88f707a20f3c7408411003a0054048808f1f7208e412e8e19004a363c0cc8d5905e60d7c3ff87dd03e209dc13a8eb1055a33ca012c3d1079e395463c832b00a60d743fe86b10faa0864759829f004a348203dc3cf07a201ec05788bb1b820424679810d079e0f4403d80af18f2046440d893a823322ec00a8411003a023c1e780230a7e150449a892f222e22f446b93d91282075c22440af879e0f447578c790bc6176c00e8015026a02bc70c91251caa090c46f40af8492237a03dc8c707a2108c64585e30bb6007400a807b1d1602bc11c8247048238948928e5e815f0f4421183e11c4a046421184110bb60f4400a8879078a084445d88f30b8e43cc9c788d7015e33e22e3c8f311760f4400a8023124e03840598cf8878b0f442118e5f07a2108c45d85c7078a33e22e3c8bb07a2108c03d8e8b079e0f542a580db0b8e357c7c284f1125d171e46b83d1033237446cb81d7065624ec87889168a9700541e783d50046249c06f83d9231624ba1f0c3d10846322c08680150046181c01a81191176171c67c854b04e2480c3f18fb707c2249c06f83d91f1a24ba1f0c44508da0f8479d85410b5224ea2a5c3d1002a008c47982770a9603822e3c3d1078b04246e84119810a237a03dc423021a104400e801506e602441e88dd10222044c042807b1a4d04361e8810d11ce1054211841f1d9d04360868415083e22fc12e88c104be0f3c1e88ce70472171a086c4110bc6176c32c8119021a04d604288c6821b0f3c1e88ead1b82043445d41198caa0f3c20c83d108221cf467385e30bb6196439b823904ba095c3988ebf1182395c76082f5115d01ee1e88cf9013600bc2ed83c5003a005404981db202e365c6af8135009a04640d3807b0f7238943c8820f22ea22b247bc25f117d23a61e788e9082a107476348e987a20f3c75b84231dc1223e300888e8cab0f441e7865491cf0f441e788e71d5e109475648e7883a106475c48e3a4021aaa467c72b081523361df91a8855b11bc15645ef87b224ba2f6c55503850ab62ed8beb099e088487d40258bde17a42f185db004a007400a85ed0046133426480ff0d52160c15692f691830f441e789f4917f10442f185db0cb122f637983cf07aa259a200c5ab080122be1968e1690fb0f5449d88c70a7e24d40b78d249037088475b480f8b0a1a1a3ebc3d107aa50ea3cfc3d107aa14bc8e880088d2f12146f8433b8d32377a110c3d307aa16e42dd856881d703ac1e883cf04420cec6e0841d1b890cee075841501d60f4411084231ba1088620885e30bb60f4419d86971bb2196439b823902de1cf46ea8dd71b761b2c12e8da505ea088234bc415067710442f185db07a20f3c6e68dc10cb21cdc11c816f0e7a37246e58db90d9618b412b8daf00ae0cb419d90f88b8f0f441e78ead08463b3c32a873702de3b4c76a82f50d96088219dc7ed1092171a15fc57f227e2282075c33b01d60afc34b89631ea6244404388ce8ec3130c81d4697857e0cec34b80870fae203c46646978fae203c19d887d057e25545c588be857f238c15f444d877e074215fc0eb057e11342c48015004a008c00e895912d61d642f485db25f61a1c3388dea857f03ac2268555057e10044b2444d879e0f544d542bf889203ac15f88bc88930f3c1ea8f8511ca283a15fc3cf01d6112419d83a10afe1d642f485e30bb6009400e80150bda008c15f84bf12b21a1c21e916f0ce2226444d882d0f4e115c95391c7015204b447c85050df6233c04581df051d0afe07582bf09c611241d0857f0346) (q (ReplayFast.packedGroup 6 0x2eec39f86f90db24b7430b8b67176e321c27684f105fa304416c88df17060da4571421b883a001c62785fb047e015c10d8ccb23ae420c84a421b80ae001c627823f083a18942fd8a0d043e219c1948da904350c5604b87fd046101ae0038c4f00d60c54658823f080d0c5603588df182214746658139000e313c1c2855b0ea20e3c2b286370e76332419282f9062a321c28384f516e2243466b8609197a1b2c30285cf10fe1e84339891a862b00546088007189e332417c838f070a0c943ab87550ab6159430685f10a0613cc486412782264cea035c51d199615841c5838f0aca0d046438127184e14cc28a806b18ca0d4c1988b83084638dc658412786821474665812702d632c2093c007189e321c303803502721d543a88623084605e411b9007199230444348315023e066c7b98481008200fc2718ca5024d0d061a086370c7a17f465843418a3a332c0038c4f0ac2159429c8cb10bf614ac8eb88670d620d04613853320ea01ac63243418a3a332c29c8cb1000e313c2fd852b23ae219c35888690fba01a409c8007189e00f41a0819d18ca023c719897717ee043c5f1452b8a7232c42128ca700be14aa29cc7570eaa18348138fa08a3b15841c593e6880f3e5c632413998ee001c62783910ac20e2c1c78565048e04e402c805d00be016c5fb82b518ca325c6138349053e0cac4808ccb0a72147459b4139827231947cb801503ce001c62783850eae0e443aa85610aca325c1ad82f1080e14bc32187c10be2095c3a48611197a0a3413b8b10880f325c1ad82f1000e313c63b8247068e332c288919d15c50d6e00a81e70eae1d5420e84151962321c31c860d0be104e60038c4f18ee091c09c8c2706b6325c85d84070fd21f7448b435b802a309c0298c7706560e2c1c7821306921d5c3aa835b0c82182c0b78217123217c2305c213000e313c63b82470eae32c413087491ffa236c4388c8686b7309c1098007189e31dc12385610aca332c2998515112a098487a4139842631dc1c5838f02721fb4424835b0f26332c1a5862f065a1d1c00a87570eaa225431b850b0e261b2c664860b122617c21adcc7702721fbc41287ed1f861fa43ee8213000e313c123838b0722325c1ad86bb19860adc1508b3b122f001c6278419083a10546538cb1190e20248e98be303ea32f2480c007156e2ccc0b7932086b7084c63b8007189e15841c5838f0aca332c1a5852f065a485460882f306b51aee02b8631000e313c12390a3043718ec3aa87530e52142c201841d02de32c209cc007189e091c3ab87530272325c02b8d670faa40b414b8cc3142a332a09cc007189e091c3c98ccb0c5e0cb435d821b0272330a295d01f23a614ac66148f38072016c0cc808e91bf001c62788df048e31da46fc239000e313c11d827b8d6e3192093cc87197a001c62783910ace0e142ad8be3052611fc13d8b1e8247048c093837f0385235e2558f10918f135427f48bd871a0e0c18e487d802a03049fc47d7802a032470d43d5802a00e401383cf817a05721afd405146504d600a861523b500761b1811a802b231c09a808b11be005400e82cf059223cc487890081d703e48d6401581d6231c1e783d5002a24ec8c5892f06be14ec49a40eb91ae03ac3eb887c81d7005449d80eb118e0d7c49a853b117a24ba075c0eb11ad244644f8f5e921f03e41df8f8691f3147466548f7877e402247ac5ad0ffd1df62d3877c91d712146f148e98b3a4892473c3b70a4d033e067828a83e316740f848d18e6e13fa465c9ff048e092411d8e4891570edc45548c9833a14d2460cef10d7a3baa45fc3b70d4603b487448bb800e31042778c4a915f001c13b80948f730e443dc48ad9e9e216a43ec015127521e607c92a0903738ec1218e08901f0ed47f247ff81f238ba3fec0f926cd1f5e0eb88ba8f73001c14645e986ea45ba2f1c3750ebd00762f485e3003a1aa23cfc0f9206d0f461b4918c803b00741e8410d821a102a3c8c5990f551d6e25889ce8cab0fec24645ef8aaa141a15ec3c3057903ae07589408bb7001c89245c78776060c2e4454b8df6494a1e8c753253d0d7e1e883d506bd01ee81b807b081511b624f914e88d70f646e144518b2203440e34449875a071a200c3c323510f862c8917e87bb1bd41e9c3a706410f161e1928686bf16b49d4435d86de07ec19142ad912615da110c3bd266102be1b880ae84231e3c3a141f1896616da057c14b261501ee07c86ac803b005449d801d1282162c497855507a20f5429d88c7275224d200ec015127615542f485db079e0f543ac807b015e249c3438671003a084449a853b125e231c8c588d711422244792889f122e41a40f88946842300542aa893b015e249c33885e90bb61d6434383d1079e0f54200852f0fae1e3c4a38707122e3b2c2ce83b50eea228c449875b114213bc46b858d125d07c600a893b079e0f5420089350a7624bc463918b11ae03ac0eb9037022222ea086c73124d9007600e8921002a0f441e7843b1da23bdc3c784010e620f7449a40af802a24ec00e89210b22235c07581d71176021c463407b802a12a449d402384ba083a00ac211002a369c00a946b0046130c09a402380f610e4264401580f6007400a802308722542011c5e90bb6008c34380150bc61aa403d801d015e16ec0f886991e0a19c421c8948815f) (ReplayFast.packedGroup 6 0x7842b285610a660e3c1c5834d000e087c14d8c13187a38a46bc8b7a843f15942b08533071e0e2c1a68c1718a231d4198821e853715942b0853305ea308c62f8cc50656087e28a8b7a8437001c10d8c3f18960bdc5fd421ba0320bd417c8bfe83c318e412b932682e3001c62682f3181d04ee025806b027605c40f08015180e001c1c78385063a4f742b0838b0ab630c40e18a77143a069c042807f17b626d40828bf1013a1a4c0e841e182e2001c09d82610ac20e2c9e1838b007201742b0808f03c2196c63e8385000e31141c885670ab63264481810f17b60a2c23c827508962c4a0f0c385000e31141c781bd0fee0c7c57f81e104ee0c520b8c007188a31b409d93dd04c2017417582f302e2301a0f0c007188a0e441c28bdb051609d4502417180720e142b0838b0ab6074408f819919aa023c3eb81c48277001c6228c6d048e15841c5813b18fa05c40f08ac105e6173460341e1800e0e142b0838b071e173418e413b800e31146368247070a0e3c0f09437027507860038c4505ea0bcc65687f7180d05c60b88415191505c60038c4518da091c1c5838f043605c41798c0704b630747cb8c590692078210dc007188a31b4123838507160e3c18e825b183a3e5c62c934f03c105c60038c4518da091c09d8f9702e21cac63e855b0aca32b427f84ef158905c662c8c6d07160e3c657834b157904ee0038c45037a2aa413b827506a502de04e81d28097086c09d804b016e322c2b0838b120648840888059000e311404b8127011e08e41298bdb001e00f462c827518fa18c402b829a816f012c10d813b02e22fc405b8105186102de025821b027605c45f88bcd1956001c622849907220e2c7cb82b7067e087c62c82a50c5609943f487dd0f5a001c6228391070a1d445ed828b005a026c13a91cd0d723bd421e80b7057e2bf20b8c5610aca200c3208f510a6606740b8830e86a72f6c18ac4731951012e18a813b00960e441c58bcd056e0bc4481819d061f017c18743418d7a1b0c659842323a63202152c05f22960dcc093404b8276012c39291d3083a33c2025c315027601ac1a980070ac20e2c39c873306820a9443488670fba1ac40258c61189a324c71993a312ee2fd414b8be102224b1a025c04b06a7001c12482431879012e2b285610a5e001c152886910ce1f74358804b188631544bb8e3320ea2f645f78c1b022600dc02c819d011d012e6d480070a2242545718e4100960dcc61e812712ee2f4a19ec43d057d0c562b0838b03a20174129839107160cf40ce83148683001c2fd85f718950a96506864d0c46318210fc2a5043e2fa219fc24904763162150cc5918aa106c62b42559aca095213dc55b0aca3dfa10fc5670ac2156c2b2829f239104ee10d821f027509564578c9a843f087c12a87091931095610f86c71a51066e00382550336311a12ac27704ea2f7210fc1bd0eae1d443098688837b001c1c88385051611cc3dc413b8436095464c8c7d02760e441c28007051609c46228607006a087c62c823b202a1f6c3f18fb704f6322c0de819f180e107c7e0427b890e0b545f841bd806e15841c5805f011e043c0e9413b8436095463e8c99083e04ea0b8c391071632e415b8645100504ee10d82550276001c62282390476316435b8c0718fa156c2b2850109e20b3c590413b8436095463e8c99027605c464c8007188a0c4c5ed87511ec217740de42558276001c36380950492297c63d8007012a09543ab838b0ea2416c0de85dd237a3d843438cb904e211144408f6c84ab001c1c88567070a156c3a88254837b09ec2878015006e0e3c2b2810f013a06f4047427b80b2143a12ac47923c9087e00a8037071e15940f382530d6e017447681db025602fa09dc21b0276086c035821f0d861b1464c421f800e326c6238ca90492108439c80151952001c3ab87550c3a32d410f861f0c4e17c40f38c5a843f001c623803502f1086e39e806a833709e45e84139956e2aac1508007189209dc659406b800e313c09c806b192e066c658821b11be304412a8c870c0e10547e088111b5209ec632821f1c8109ee09c806b192e066c658821b11be304412a8c87082a13c42b2855b0a021c2c13d833f184e23e45db4255833632c4306821b11be04e42ad8565007a37ec864421b833632c40358c97027215842b2821b0e6a087c2978255082a321c12f803d03b509566138ccb07160e3c1ad8c6506a6097c1988ace8437066c658806b192e04e410d821f8e6a1444665421b833632c40358c970272086c10f8cc30c520954413881d04f6319402b87d484f715842b2870b0a610956720840318ca01543858c26843f00540cd8cb100d6325c09c8007189e1d5c3aa87510c66087c4708ae50e7617c466485f30c1a321c27e8c1104aa207c720827a84ab00d47b987dd00821b7c0fb421f8c661d5c3a9825518ca18c402b8e41104e2074471421b833632c409c825f15c5066e0358c970ac21d4c2b2841d0436330c0cd8ccb0a5e144434c8bbc833704e40038c4f033608fc10f419b8436330c0358c97027210743128007189e17ec397864d199221a443387dd1b52137c870848b1822309c5fb819b023e01843f3821f867e319210dc06b192e04e410d8c65067e00543aa875700d6325c10d8c65204218fc0f3841d0c9204e41aa85610ea21594665852f0a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c30ec37f038918662c285a9075a070c78191bb1e2a074404e80148c170eac44391631eea19ec0b841678c763dd432e81668bfb099c7ad837f051917d63198e348be7197431e81708be3160c26085c28b9b34ac80540a18cbe02842214015802a36822a1c015289114e600a93fc8a570054a20451d802a5002287c01525d913f600a92a489eb005495644ed802a4b0226fc01525b9120600a936c88e300543494429802a1db220dc0152055103e00a9268880f00549d943cf802a1a3a1adc01520b10d4e00a90b886a30054957434b802a434a1a4c01525650d1e00a8f2a86830054927433f802a48fa19bc01522010c5600a8f3c862300548ed430f802a44ca178c01524910b6e00a91b884f700547c44255802a1bba114c0151f1502fe00a80be844f0054890421f802a103a0fbc015205d059e00a816682e300542f84027802a009a09dc05b00b2073a05bc11125c9012e02f8710804700ec0114001800204ec02580b68273001c634824b188502de003824d049230fa000c1391f2e0002020cc2305ea305a000c0150082087c09c81e70276192402580070eae159c3aa85610ab615940008f290c4a01ac05b81710c8617c443885f30436072c02388671b5243842018c1300a240fc08f92af17cd05c600a85650ace001c2b0855b1e5201ac0f387570eaa1d4c2978ae3177a1d1430b90210be231241138470816f04e400085650ace001c2b0855b1e5201ac025813b0082087c3248385071e02dc383852f16ce50d43a240b7802a04e400085650ace001c2b0855b1e5201ac09d86250792012c020821f03ce084c3ab8755070a1d443a9838f189a190c2f888710be6184c18f81cb188e242c5b48b6b16ce219c2d185310e4e05a481f8b5526b60ed458083370cda0b6c42f406b800e142c2888513189a0d1c6094001802a012c09d81390082087c0f380070eae1d541c285610ea60e3c2b285fb00d6185c3fb85f1063a187c321864d0a5e21a43ee800115822dac5b381f7045200c45aa870d181d000600a813b0bf6012c09c821f0eaa1d5c0f3804100d6185c2f8861f0c9a21ac7d188671b5221a43ee8751000e0e3c1c287f7063a1c1427185650ac2190c29786d90ea602dc0b890950a2200045718bbd1776150c43082270ae250cc5a681d9922222420b8cc6905e6300a05bc17118e901ae00a813b009604e402081e70c921d5c3aa806b0c2619ac2f8406b809604ec2fd8139043e19240358c6f191a32d431281cb05ea21a443387dd1b521d140fb90e10002307c201850b068d01ae00a8007071e0e14025831f027617ec09c8041043e079c2b0838b00d60a9410d86250396011c43488670fba36a40fa90e1016e2f5460b8067209502de00a81e705ea2f7c6118067023e066401383cf011d01ae003838f070a012c18f821f00d61ee4580406b843e1d443398b688083005410f813903ce04ec025806b0ac20e2c12a827b0bf601046338c79049618940e5886910ce1f746d487f121c2300460c803900ce047c0138977016e2f5a020c04118d2092431285fb039608dc434886717fe0a846d486188083092c6f685fb008232440ec886923ae1cac64941d98f7a0bc4601404184961ef46f685fb0eaa1d440ec81cb05d621a47b9804109c60bc460687050c220c42178c56107160744150c11f033200e4240427b800e159c2b0855b0aca310479486250bf2001c61f824d039608dc4338bfb1b5243846098199145509567cb8138843f04e409d821f027604e420e84251f2e32248e98cf0843f3e5c392419b88ce3d9209cc13b0c92012c0358007184a09841878ad107160e3c10f8349000e19241308c250ac215940cd872b027206f67eb853082730e3c0de838b06921d5c3aa87510ea60d4439485d50c761a241a0839107160adc368838f0692001c3248261184a0a8409c832b05e2304a0cdc6490e8a15942b08533007a06f432480070eae0e143a8838f0fee4ddc18e827b1ea21b4418a819b08d2095218ac75315562ad45598aa90e1a05c2187c04b00d604ec10f80070c920984612830f0e560c5439285f5179a0d0218ac75315ce0e2c1c78349159615842b28533143e2b8a187c04b07160e3c035813b043e0d24003864904c230941c2855b0ea2159418f84ff061e2b2c6108c7318be0cac611430f809604ec324872500be0c3a10fc0070c92098461283850ab60e3c2b2825b063a0c54280833f04362b0456287250f26087a19fc00707220e143a88755071e096c18e85650ab60c5428087050c220a342ea805b0ac21d4c3c785bf23e23e840cd8725155d0c5612d805b0ac2156c3a88753007a09ec04891310f1d0c3e437874485e315842b2853107160e3c1a48007070a0c7c368824b05e210746488c55183610a4195853d16ad0bc620e82a599220bd4634421f871e0e2c1a58007070a0c7c45d82a509de31cc62f821f19890a961c7838b0696319c629821f19090a6e11e8ac4843f08f455e413b8276012c0358007070a0e3c10f8737063d087e035804b02760bc402d8737070a156c2b2821f0c1a00f420690c90a060664047922319a9087e398805b0e6e087c2b2855b09fe2d745ac85610aca3ebc297853d16bd087e1758737043600e41c2855b0aca1cc410f805b0332047c66a808f02c6488c20684fe843f1cdc1c58561071e15941a685331c6e) (ReplayFast.packedGroup 6 0x379a0f9c23b090e344402c826519be00dc16a810f0fb620444458dcb086e11cc87b800904be180444782771b7a00c40f98d3d05ea1fdc6fa4265890a37c43638de70c6608ec36280091bf2197439b8a011bea1f6c3ec402d8c6208ec089811119be344413a802d04ca1fac48287e9088a372c3ee840d10c2379a3b3c4850916378c0888d108a37146c3de8d3c8a3718c402b82a10fd2207c87c8c5d1c8112866eb823b0942097c28cc535022e2b8a250cd710c0e08ec1098c35186e36f41a7879906561fa467489bd1ee61f7428c851b242e1ec43b38e7709421f7a38dd0e11ae10b9638d82e50699240610b93ae91f315ec21e855288c316ac26a8461222d05be3a1816f0e9123861d694168c3b073c0e685550c39231e008800d032d21c609681b68da30ee41c082e305ca02fc368422b8772099c15a822b0ea20eac43893c1017d21c61d587510772099c7e986d090bf51bc9d6465b800e196a152c2a511c120961b588708dfb162c42f43db80720f6a377c5ad0ddd186641286188d6f1604463460f84a61ada231c58f0df9117e303891a85f30be422f42a387120a8a0d5c0070355028623180a08047183c01148ef8cfa498a471c42f20dd23860038c429197001c609489d800e311243fd34b25550d4e87983528f53168c3d44873872e4de2409c3991e5d1aae10990f487e34f4c1f84687870e504a325c00726490d061b283408bbb16bc9f443918c124caa186c00706190d261b8939085db0eac6b742a387220d2214ec78721010a660a6929a83d71414239844882cf1364280410ba61244642a5407b8f12059a009c6ab00f6004c477810b11fa244c4f6410b874623f448588e30be224d445b407b91de079c0f481e503d6042c06788d303461aac480893d072a0e8c3a6857f120e01ec14780a901a6248c47c86711122226c73c8e3f0f4e0a6414e81b705da201203dc6ab12020e8c49e81e503d2033c46986671142224444f85f1126e01ec474894283d707ac085c297021507ae3558901074617c43558901052e230c2f585e503ce07941d583a30f1e1ab404281eb267e49b446e887f0546232a085c8e1116d036e3a892128027004c46188fd11c20b2432588b6802723bc0f481e51186004c06788d301b6240c069893d051633942bf83a310ae3c4c2f8893681b7036c2f585dd03d20794085828b07561a1a085c1e503d2033c46980db0cce02a440986ab1279036e0f281e9019e234ca08828f1e320eac05480d3127a48743e8889d11f1004e0f481e5116e004c49e80db28223c641d488d319ca15fc42b85f111ae24da06dc8b70cce004c49e85eb0bba079c0f481e50d0e0b4c46e80db05160dfc1d482b711a61a4467288a110e6226c3d3921d02161b24324837327b9036e05480db1026234a4a4c3c10725033e1d480ce928f24dc1b785f0928300b480690148d571aac476881b8c96230a355c6ab1186179411c85dd1036196404388ec9037079c40d823b049239d2355c787128223b42f585e503ca1cf448586ab128e08ec121892b1c71251e2f585e50d56079c4a38249125639ca4a3c5eb0bca1aac0f381e51c061af4700494191da17942ee823903ca079c4658659010e230a03dc5eb0bca01ea235c4af08d523b645b8013802623b441240138202004a49dc6f502d924d649b8101232d24be2b991a0924f0e64858487f90fe241a009c0130042249c46d890301bd24ae47e869b1285249e0f481e511b60eac14545278976149a490c58520751f9e1b087e6923b15c446b41eb83ce07ac1b5922a9223242c488491984f209dc66c490b83ce07a41df890a922f16743bb49138ea60f0c7a444498b26112246dc8db116d244647e82c511dd2436218852e921703e415a481b83ce079440d49038d0a0eaca0843f387e61402480c5eb0bba07a40f29411240a0a2a46fc583098240ea2f8c8c311be0b4c2f848f9920e4f8449148ed877e238246fc8df11b9238e2f585dd1e2e0ea4343941091bf17c408088df11c30b2c47e48df93da022c3c5917c91b70b4447745f1916e17c4325c08511b917c645b8849127a241c11c85eb0bca17740f280870cb2247432588db0f16169c32f85c5201617c446981131256248c3439171051e23ba46dc5eb0bba250c46d84c127d6248c34386990ce23bfa46dc91d12864fac34c84a51dd922ee2c09158915f1e2c15e489599ca228a440c78d248521fe1ab891290e3062c86647df8aea10f43ef486f915244aa435c78d2219217e3798f1a90931e342c29242904f16ac6f948258ea20eb47a447fd897a418a3f7c49f22151fb61a890368fcf088c7e747698ed2268c33889a68f73132c266843308fd0c4615d8311056917ce0b885f30c6610ea3d6c2bb26e60d423c9c54b02ea4c223c1c24f264d1c4600b800d0e211e06342925e8edb0efc78a476b8b3e129c1fd84948ccb09bc3324735877e03e40e643c58b5e0f12392c3bf0cd91c4e3c685c08e2316a423880f5039d1c260e9934b067d1bbe26e818f0a6504d613381348da3099c7c38135856a3d1c09a828a8d771f2444993c88d27140c8ee84fe8d1f16a4426466d8b523c5400a81d08cd71f2444992a71e6e1d720b3c5a70b0a1e040b387828cbf161c8bb465b84fe0a141c9464d810201d4013463b8ed615543c08f49062918be01783de8c53027401f80148c3f)) (q (ReplayFast.packedGroup 6 0xac6e584851bc61d2c0ce84ef222a35c2024c0930066379c02a8dd70c4a01246da802b1b96027c12782531b5636f43de85d11a7a21a443382a11b521c6a04fc0930066379c02a8dd70c4a00ac6e5851904b608dc69e40938066379c049809b849236aa049c23900aa01246da80331bce00ac01d824d1b7a3fa40ed860f022e14140738535176d01560fa80498066379c121802b1b9600cc6f380491a2217e471986b110ce2832024c049001200cc6f3802b1b9600b46d5804f1bc600ec05b811104b213246de844508de337c01791ff1ee621a4503404f80660992024c0330171011e2f3868a8067011c6da8251009e440c6eb8ec903ca01540238db50056372c0198d3d0fa6261404f8df50a1614d430184ef1c82016c08f83db103e02fc7b980e48067012401986331be2013c8818dd700aa00ac6e584f1008e36d431891151ae2024c02d812d1d92008c1d1803b1bea0c84301850f1dc6142c051848b012203c46884093809e440c6eb803b03b610e44754033809e440c6eb802305d63b24138803b00aa011c6da802b1b9630d461b80930872378c04d87d31fd234f46fa80e700662a4c4088815102e36a43d7887b1c82121c08b859f0a1a120c6889113021e040466f844b017606bc0d687f311360b542e5409b8126026c02791031bae3b240f28055008e36d40158dcb0146142c29a8e41103e208c7b98fa3211e34f44c2811f07b637d405f860309de03963178cde814710e46f180550056372c04f8d3d006601246fa84a91ed1027e0238db5009e440c6eb86311d92008c1d180550056372c61c89851bea13bc88a8d71242a027c87e409b8872378c8818dd700b20392049c04f196d01560158dcb082210547168dd6809f011c12f8db4809b0184051404784ae00ac6e580471a7a00cc31c81ab1b56013466f804f1a2201546888cdf1bc600ac6e5844b04ea47343d78815083e1e5202ac4391c6a002402a8dd711c61ae46f840558056372c20a8f78809f017431c89f91be201546f184391c6a013a02ac485020d01360158dcb035636ac303805d239618e499383b90652011c69e8037012601344fc82a9021e0cdc8828fb9011a375c208817d1ae2015404d4093887247c2026cd1100ba378c049804d020f436c6eb404d9ae201340158dcb035636ac3038639264e0ca40238d3d07f2104c04dc1172159024e01b802b1b9606ac6d58639264e01740238d3d0e1636f471e8dd7082600ac6e582470f79011e31c81e7005630e4023850b00ba4c9c01c8e3723960ee408b811f03320f6c1a18027043e074c136855d0aaa157c1c980a703720f5418c9000808f011c39e8df880931cdc6fc404783ce017401c91cb008e096c08f83db087210c401380f31bc603946eb404780ba472c31c9327077206ac6d580391b7a079c0158dcb02360d341718027008e104421c84311bc6375c2438d11013a337c1238312808f00e40f3805d0c724c9c1718027239606ac6d5802b1b963ee407986d101360fe420a853515c62d9c0f78b22805700ac02380491bae041c6f3860d086e1fdc6fa82791b6a18e40d58f410c1e017412b8233264e36ac6f18dbd0126096c00e882105ea106408b8b6684f3012401581071bce10dc13c825b022e14d46b8802d1b561f4c6de82410d5509e60838de704bf097412841cb8396375a024d2190091012e8fa804a84a300b46d541f59f2e36d20e4c6c11bc5049e7f48dbc814703fc0e480a2805700ac6f381078096474c0f940b98d86379a04dcf971bad012e36180088093379c025863d020d00ae01592191bad00ae0248d111a7a097c6f1880919be00ac20681271b6a202466f809b020610cc306844508ce002405c87b30fc6122c6f8909d047209440fa8daa824f202466f84330c1a18c40168dab23fa05d4004844504f21fac11c812684bf01240724127a13a122c6f8404f8d720022024c04f1b56012412e843725ca48646eb84370c1a1d9c84e8df0809f00b46da804f1bc610cc12b803d016d013e0168db504ae48644fc86971bad00b60168dd7009e372c90c8de703e600b46eb804f1b964864093421d91c6041a027c04f043a378a027c04f1a2200b46eb86bf1be232e42188264843b013c688802d1bae10b4093c8e31bce041e35e8df0809f00b46eb805f009e041c6f188e31be23ec435e8de6809f00d40168dd700be013c6f186c721b6379a027c21d19be013c14f80e907ae00b46eb805f0476084c21788e3024e044c6f882b90faa26bc3f487dd111e480c004827108de26c407183d91366445c7a8421d809e181c0168dd7047609d477a810301361f6c4a086b108961f546f188e31be107ce3638de2805b07cc01684151b9500b60f9821d005a097a16ac6c50ebd08760f9821d04bf10646f1421d85aa07cc208863100ae08ec8e988090012337c0fa87db0d621f5410e8df1052e1abc266878b246107ce16a863100ae08ec0f681f31bc600b421c825f1b96474c4048009051e337c48c81f513421f6c35882cb0439097e16a81f31bc610e401683f90476128428d8dbd04be067404b42d59bce11cc35e823b186a30dc0f98de305aa25dc3ed87e30d861ac46d48fb7001238cc72091d30b3e372c8f69217089e111c3f7879989a628e2239c41d1bcd0b566f3841d19be17ec11d900304ef1ac416a8e331a2107ce0f982658d8e) (q (ReplayFast.packedGroup 6 0x69417688b90b5240a447f840f128a0d4449281d906a5103e17688b907b3130c6d343d38db21d7c333925485db0bb41e99183127e103c46a85a706a20f64492440f85da418a1e9c3d305da24fc4a2840f0827418c46a440f8b461d340d1857f061e20d4203c5a307920f2c34c93d487b30f1c1e584b5057d0f562d485870b850f4e49082ed893212f417683d307920f2c4a289250e9e168c34c848d106a1e9445383d50afa235430c83b122550f5641583c707960c3c22a81a301523d8c46a43d3878e0f241e5893f128a24942bd86710d32168c229905d09190bb625e849905da0f1c1e483cb127e24942bd867108a620a4419903701d2123c2cf88af12650bb62d383c707920f2c2c28789124a4a2c1e1840b05da235434888f10afa19d4229882910663d1424843cf8d3212b487443918d3243ba1adc8c5125a455c46a4359879a0f24386851e86a70d1c46a43518b063e421a3c67111410afe33882be86831fcc437433f8b5a444219cc1e503a9028e0518a16866f4e34380929883d71bcc470925103d50cc616e83d2865f028c2a688be863302dc18acf6f124d07c62bd81f0861f0f2c1e6879685ef0e8441e42f18b124b443e1812d11364ccc7cc425b84ea41fc0534241827a09d211dc5a9046607420edc65103f63c641c890cf04d61bb40674123824615a205bc56f03e1024e46381da80af05b43c74009816e0c6439b873d062a193c31a86390c66015c0048e4f1a96393427986bf0d72391c7258b8f23a61412004c2c90012091c0498d4104b63812049c0231d920e8c19083871eb62cea004ce7b1ca2354473e86bf0d720b2412384f31cde00240498e0680af02dc39b873d062a193c31a86390c66015c1648241047635547528ea91c2a13cc35f86b91d360024049c09323fa0ae42828b4a80af0c6402b80b70e6e1cf418a864f0c661754178823b05ee3a8c70986bf1d32024c2458d1c85ef425440f8f7305ee3f1c27184f309de43246a942f7805241f401d803d1c150bc6120831484b713cc17b8358816f0c54197824106620cbc18c873d062a193c32886350c7218cc31b825b069e14d418782f1042a362428886bf016e361a198c32f06321cf418a864f0ca218d431c86330c6e090475282c90d7e3a6c12d80b70a26362a197c319062a193c32886350c7218cc31b832f1cf61afc1648e6f016e096c2898d82865f0c6439e83150c9e194431a86390c6618dc198825b069e0c3c19782c91b021afc28880b71afd0cc672682c90a221afc72380b784b600e429a80b705722d320aec02702ba058c06186a486331cdc39e83150ca218d431c86330c6e0cc47228e651cc6399c12386cb0d7e1ae46fe8e5d1cc2008c8e991f505d6395418c8cea8663090411d8e8f1d223a4c70686bf0d721b2c0118e891d1a0bac8e991f51d0233bc18cc60309de173c3ce862e862b19443278ad0862703e415c430f8c9e2dd2178c3310a2a2e0a12ec10f2681024e12e87b68027004c0494033802600ca115c01304550b6e009862885ab004c38842b180261932157c0130be50a86009860a8507004c392427b802619b203dc01300f509e600987ec84ef004c384427580261f5a132c01310f90056009801484bf004c2a14257802614aa12ac0130a39094600984f48487004c27642378026137a119c013090108a60098470843f004c214421d8026106a0fac013081d07ce009840683df004c1e741e980260d6a0f3c01306a5079600983508397004c1a341c980260d020d7c013067d06b600983148357004c178417d80260b6a0b8c01304f5049e0098254823f004c11440bf802602fa083c013061d033e0098170804f004c013401b837e07041bf855503a1004e00d82cf0025006e00d810703d20794067891082371c7c9364107802609c446d40bb8b0e34b200dc8c30036237404288ed11a622dc49e91990025006e46e881b03ce07948cb88b7118624dc2d480bb04c217c407287370e5a48c44f6801a81cb506c9e183228177465c4a340b9874a488a051c3b70a4d027e25d8488804312ac6f2401b8bd6179435688fd00360084205892b01fe34ca04dc3bf01b5024e26f858d04523c6a02ed0d9275501562c7876e809f0814287403381fa03ec0138481263900b601d8260805700cc6f3802b1b9600b42108de3082e08746eb404ba83249ca024c5ed03a100b602a80490066379c0158dcb009636d40168dab009e378c2178dd700ba21dc50381271be90176024804f1bc610bc6eb80331bce012c6da862700aa00ac6e5886700ba09dc0178cde809701240198de7009618946eb842f03e5012e02a802b1b9600cc6f385f900961af43638df11bc6238c0e5805d8056372c0198de70bf221a47b983df09c6219c6d48055009210bc6eb81791f8243846fa8d3d1ae20664150811f0fca36aa025c02b1b9600cc6f3802f19be00d46d5824f009501560198de701360154004809f1b6a01740498df1047200cc6f38c390c2a00ec9fb820f0bb6486c13f824d0c8a36f46eb864b0672122c11882af1a21027e01982431bcd024e11c80331bce30e41218249049a36d46d58dbd0076486c1584055847200cc6f3802b1b96090c124824d1b6a36ac6de805519be3de435c8d1113f237c202acfe91bea017402480331bce30e414182b11be201546eb842f039101560198de70c42) (ReplayFast.packedGroup 6 0x5bc2ee8b1682df2eac4e384bb0ae228c478b8a8b02de0dc45af859b11ae3d4c17b88571746199c3e48893243a4a9c3e180a9025a1b6486b416f9e2e2a2c5d589c7097615c40d6878f175e46c42db88570f92224c90e92a70f8602ac09686d903c62d7c2bb8ba324a205bc5c841e38ae216dc42b88930f86215444f82f70cd219bc42e83a1034609c449882970e9a07241d18b7b221e0ed440782d70eea202c34a86cb018906b678b8a8b1756271c25d85710b36235c17b88570cce1f24449925b243a4a9c3e180a9025a1b640d68b5f0aee435c5d141ad84ce0efc1d1928925c607d40d641cb938e2e6c5d58b8b151612cc51884cb0b3618a43d581cb07362d7a062c1e3018918a634686291bb918b6356926c8c5319c43398b248507161c141461d9ebe2a9230cc3a30521031606288428ba703142e943cf818a1e6a1bac7ef079e20d41ba916c8bd319c42bd9265105220b444f88990bd244aa307cf171735182e35087730c5a1232303c1e5270117ce96d8f33032d17c614088371ebd17b642b891c8bd702a46b94345a5720d1477782e88bcb0e6c3d545dd8b36027a2edc4ab065d0f4e1e9875c8ba30efc3b681d102f6079211dc5871e06070c01f83bb0476027478a42dba3020b6c7b145c39f961bfa2dac6a3093a43b203dc3ab00f516ce3338fc4835b06b4936451d81d21fba28dc3e5037605b21a1c3430a330494279c067032d125e339839f095220f21e6c2670f010f2e32084f2879303a48d540c5818a0f244a243598b361eaa176c6fb26dd031628c80c50ae60bb41e683cb236e51b2176c0c50a32075c45c80c50a3215cc0d183c9128a0d6417688fe86b30f341e58519018a46dc41d859d118a1cd447a80eb02d224cc1ac8914879314642cd80c50ae6068c1e683c9079640dc074851b081648c4348871d092e1e9440c82bd09e6325228dc5190b361dc4062857303460f341e5851d127e12a43a68a390a3513ce7c18fe100ca1c52243c7230e32033a230c78705791166340876e8373061441341578372055c2a682db035e019419f41d98b5a05f40ea40c583b224e406288d488ab1bec94b435b83ca074a062c8c506b61744062893f230204f48dd8f632356027402c8026878f12a4a17435b89c603141ad893e86ef0f8c25f8ef308f1031606288c481af11cc29740c581ae03141bb8461231e25144929353246a121a1bbc5b50b66176a06bc0c509e60ddc2e186d9125a15c41e383cb1f1a463c05485dd113220b422c84550cee12cc06b45dda2ba23c22e1c377125a3c3c68683950f2224ca279c0c509c611821bbc37708c31744200894486ef3e34787918f070a251449288f108c248d449988b90b32027a062c5c3018a24942b8859d093a0dda06bcf8d1e1e463c27988b4818b24cc29d80c51f5224b40a688c4818b24cc29f88c5018a035c11485d11e1e053448f837f26864df21c8c3e101a216441c845db8ae20dde33883c7079a0f2c229882d11320ddc3af45d1926614ec49645c3918a170c2e5cf0f06fe46a22e1c8c50b3a24b40c291a92356006c1bf83b1077e02bc2e5806501fe02740e285570b8634922e5c59d0a6a170e38387751146224c2bb89088a87027402c8037004d006e2a1801a8a9b16b426a858d039e074c30f817d0716439a00dc185235246ac00d838706fe03d40e1931704e914ae2d684b5039e14ac30f4543829204f425a91aa8a5702f40be414389ba063c0a18fbc8a4f1d4426a86f327a23fc228ec7871289146e1e483cb0b36123a28cc1d9127113d6787918f09e70e041bf80c9017a4b8425a8229039913b625a861c87234d4c09e81c506fe12d40e6861f03020e4411444b581ea12d226fd1ad090212d6078802689433c3c9a9918f070203149708229004e0dfc02c81cc89170efc0f281cc890f031412f83c4890b08a4848448389020eec2c681cd03a606342af827504b61082240c0f5234d11c61a090368843047c86144078f1e05da1c8c55f04b50d0607a847086630d94198430fa1220afe7b1918105b640da0ecc2bf061e076448f853d12650afe15f8945117624b215fc341125a23548ca893f0b52418c24c88c51e1e463c15f837f2092027449281d126a608a21a0c92d061e24cc0d18341127e15fc210891521e223121a0c58111010afe33882bf068223547c688f0861f169418785870b7e12642e08481124a101c45c912911e219d41a0878d127d0d061e383cb0af644fc42d430f861e22bc4a2430f8b4a1204241830f03460dec1c888d8861f1a642d1874f07920f2c1878341106a0ec47a28496890723542be8924890316942c185bf098222e4203d1b3122a22bc4a283b5080d11ce81b8cb90bb911c6078811f07c111be0b8802707da1402227c0010ad1112e320880285db1d3c1e683cb05d90a0e1d48f8f0186070c06a8282888f132483144339a4a14c43918802885b00f402f808e87230f241e5849f0b460e4489544298f16102a210c74f079a0f2c2d0909920d10d063a783cd0796168c1a042bf878e0f2c15f441b8f924aea209c2dd2629101e8958837080d0bc61f182f10db24954779866710ca3fd2207c0a927710d4e24f90e885db3d7c2d1909883b30bb445c84c308260bb445c84c30b523334496902911fe0f341e581a30af2076449f8585230634b44a289330e9e168484c931083b3)))) (q (q (ReplayFast.packedGroup 6 0x198c33382f688fb1004a1f409b84ce026a06cc16d0d0a163c02b919b27fe11f406c8f228edf249ca21813317311cb65d08b65124e2a42377cb99174e07c4544466396ba2e9c544921d1026198a35ecb8f150a2d647a98b9488b32ea45b284591521198e04a80a9281d11667a98bb4886300f4713430b82e2140a0dcc43103720614185878e8863135406b878f03760c2e1d5872481af1c7c06b41bb8f1e06ec2c58692838f0eac399873903ba14cc3b784db0c99015e38f872b00ad058e1d586f108b105761d5864f0e6e19343b7414d8e5a031c01341458ea6099c4a4406380c60ea40b1858d247a209c0a2814d0d7a030c0e34145904e1c7c2d584d50a5e01a42c69355247a0ea40fb814502b907de1d481c28043132c010416382c61004031416380c61c7c2d5926d02c607dc38d8193203e1eba0fbc6630a69058e03183a921221c6c0df80630e3e16ac84887b103260ea438f86ef07861d4c218803903ee058c181839306161d123d8c71b0f5f1ebc2974663a4da32e438a44438cc60294221441390423e5c41242c786ca104a031c7b11e2e018c8d481cb23560ec407482c68f63018c4bc41dd8aae07723d7c5570f9d19f6341867d019d1cb639680268c2703b45a343f787ee22c430992848f3b235c42a879b913e3d323cac7810f111e4600393348f1316747f188d68f030edca1e477f83ee029a38dc0c30e351d9e3278653019d0ce61df83388e97136c2994725a7be1c947f8473ba37e23ba397c4d5046e121c1f5c3eb28b11cb60fb8f348e4b1a0433d84868e3703540be46d78ab2029a369c26707524a4a00ec18b00391af60c486bc8697030c1a546398ada1b4a235c2e301b50a1e02f86d683bf133c235406383be3c5c02285b109761c6c0ab85ad0b2646047b191bb01861c240be81d1039e1abc07f863900ca018c93d86f50dce5084340867b050e033ca0d87230e7a191a38dc78f24fd1c461c4934b03ed1c262d683bf03a607440c781e483bf072c0ef46d38ade2f0a368c0cf0d5e23ba35ec17f004d1a9624e89da854307dc1c940458b5a46cc35283a91e2e0a841df826703a6074407d82db02fa03549a481bf0f9e01142ad829307263d2c69846ad876e16d2150c6ad054225e20abc3a90b1a1f3c0ab81c28d63030c05385590f9d1ab615086118596285a17ec5f114590a863528f17054246ac07491a907621004163c9ad139a16d44e142a18d4a077e16382d7235610042d881df0e664c2c02c813d004e02747b1878e83bf0b1c38c82d70d5a02bc8d581850b960ea42d682a12616016409e8027013a3d8c3e785570a6244143a481df0e0a184481942c785ae46ac0c285350dde34940328557004e02743e742a185ae46ac8d986ad22f206142d682c70b2646047b18fd51ffe0a8409e80c30e5e1cec3238065004d0b1e1aa91ab23661ab48bc80af0b96100478b9363058e2ed45a38ba117022ea456e8b650e9a0b6436f8577042a166c21e82fd1122318c35e42c786aa1ab405791a90712172c78b83a923661ac4163872f273a349430884db0e090b1e9b182c70da20b642f88b30858f2cf41638ad28da31b442f88b448da316743a785f1167e10f436f8577198e0bf444886bd89d2201a358cb5b0be22cba356c2d7235606142d683732616016409e808b004e02743e785570a623f5c29946a58b621a941df91a927611a9635293b50d5a075c04593ef0d56150454446ada76a1a9404593ef0d5615044e246ab830a16b48888fd720f51a969f686a503ae0b2453746a5a7da1a5e16489ac8d2b22f488e83228cdb07ec79f828f0ec64ac2320c393008f464c69888e10bb2011a31cc019001a058a10fc593043d0afe15f884902dd183e1d5908089d7146415a42bf857e2eaa1a5c0d5004d0afe518816f138e0afc0eb8a8b06962d040e5864086970c3c3078bae857f271c25d82bf09d605bc4e38a8b236215cc49785b7162e215c1d587c906962e6c342816d1fe21bd45d193ad16bd0d2e2758a8b138e0d2c0b744eb938e190451881cb0c71115e3c3840b2462438c33643798f0e458c205866d24610afe4e382bf15160de48d28b16889319d422b4379857e0de431c434b8ae6235c42a88570f9220ac1a5437982de2a2c2b989c711ae215442b87c910560d2c5cd858f0d2d0d2e2cd8573034602c4858892703621bfc429843d06f22d7c3338807271a13ac5d1421f8d2e0f041d6875124fa1e1c10f8fd522b61ba437885df03ea0d2c67b919305d25064224421f875a1e1c7ea90e3043e1ba434a46978f0e458c15088870d2b07d438e877e8cdb1c5c0fa464d8d0219ec06742bf8b5e0f0c0b782bf03a1192e2cd80ed0c8b1a743f7416f82de2eb2320c2d1162d05be31c816f1462271c3b685a9077e074407d822900fe0b4c56b46398c72271a0f8c1d725963dbc0f841cb877e099c1d482d70092122c0f2822925d6074a024c17b027a01220b7c9c705a22c5c320863917562a2c0eb816f0395190651889c70c723c5c16b84cb04be101c3c784ab1bca04245cd85e9175d18e61658b408c6b0e640da45b98b0616e425e844e8c63199c978462f85b244e2314c3a10afe19c495f916e8c1f0b0c2f8860f162d17760a881a08ba7122c2ae813d1c210f460c191490e420f421e7c3e708f50b5e1d486d283c70f3c2e941ad8452122a0b7cbab138e) (ReplayFast.packedGroup 6 0x10ce24e89c287ef074c1c486d70c3d0fd600e91e287e702c458943f184c200ec04743ef87421eaa1acc4b711cd0a8623a82a0865f1c8c323428d82ea490414642ef8b36442a12ad1e71b45081e2aa9088840b00f401c850083f3016c02f911083bf40fc29841c783f61a520ddc469051d05ae01e943082bb05ac29741198baa431a06bc8c1018b1ae43618eec81471bdc1f94063846a410429a40578ae215bc52340458d9a0462014c2690d6100861cd8399151d007600e80c50052216403180450042262c4e580570a6e0a2202bc98b07420d644e140218052015c0104029803a00a48c880c500c601140519447139a12a434c880f058e26ea051c02100520814062404d874206ea014c01d00c6011401483e5009a262c4d689c513960e8405189cd037623a2051c01d057901362d8804500c6031400e8029057a0f949f286af11de028c24383f0805300741974021808a00742d88020803b007402680c50b62035c0ae401d8052018c4c59447009a099c06283a3008a16c493d801d12761e3c4e583f50d4e07d4789867d040e215c20d8292803b00a402680c50746018c02285b11386071c0ef89cd0f1e167437a9245003a21548b389ba83bf031493d83f50e3e07d496c837112f1071e01489c3138a031402285b113820fbc0ef4029838e013406285b10f1e1d643a8893b0dea00a4005837125ae16b40c28338805316c42658063152e12ec06280451bc212ec17582710b5a0efc98c81d326961c2407d804f0052025430281f90fc221ec37086cb0f3a28da0e3c04d07821d4c3b88267018a0114138850b24f60fd438f81f5040e1be40e3865325b200ac95b85b10976132c04a8de11bb60c0c36586231a721c3c17c87a11111071e062804d07ea49ec0fa86f9040e099c1d180450b6212ac2668095038e1a0c14641c78e3e0bac13883ef005637846e186cb08be1f8443d85ce8377119445140a3814628da02bc433018901362d880c5037624ec3c785ab0ea6015c02641bb80c601140dd9447131626b44e184b111ce27343c389cb07420d620ddc0c500c601142d884bb05de1e3c0ae86f5152e071c1fb86f506e2123c134927b235606140dd872304a90fde2d884cf07de37846e1941d09de198a0e3c5b1018a0bbc0ae8063152e01148d981c70e0e1e5451b41c7818a16c4177878f0dea011425d815d287e132c6f085ad24f600ac36583f70a6a06ec20281c687ef031437a8045097616c42658de10822018c54b83a305d6110c923900107ee34e48688dc28887343c051861285231bd414883dc85df100425180c50b620bbc38f8753018a0e8c03185b10996110a251c401018a16c4177943e891f002c158430987463ce2102c2670746081200ec2dd0e4e0ee41b2801d0b920c061908291a7264002144c5b109520a22026c3a3206e0f0c848926d009a4b1c1c683a305160a441808309215e1d120aec15d0f1d0cbe02285b1099612a46f242ef8b5a0cbc177878e888716b481b909124da11840309247088616541fb85690a46221421d448786e2015c24386f9042e1d221f8cd2509b6061429a837112761e3c3a187470df218dc36843ef87de185c1f841bb83ba06ea1f5c70307d511de26a852f00d241ea0aed27b10b24e34397858b0dfa19340ae815b0e4610147e8853506de444a219c5ad0df613549b790930b125164428800109f61cec35e40d7877e16b426a8753206e4b6c0f280d707d222ca197d27b09aa4e34397864d080a1ed2177c5ad09aa0e8c3a988270e3e40dc1e1926d0a5e18f402692c721420e3430c42058e1208145b742558c9a4b320ddc15d0e8903662c78254818b018c02280d9018a511c4da898b10be271478988570f92510c096937f138626d409689c50b360e6437e87ab139506d62cd843d093a123a062c0d9018a13543928063008a12ac2cd81b50ae6235c42a8857113e20cc3e48927288604b49bf8a2d1a4a1c1c8e084a316ee458439641b581b203143928063008a166c2d881bb151e11dc48e839b10ae224c3ae86d926de1eac54340c5808a018c392859b095609c42d887af034615cc1cc88d710aa215c41987c91126510c9d6876f036a04b44948a2f015202ac25184c708662e9c197875d0db21b6c36e82ef018a2de4393836b042103163a783b5101e201434f86a101891ebe02280630e4a2a242b688d710aa215c44f88930aee2a3c8d9846114f245945484725808a018c53b84ab0ae6166c2db88551066227c3928b65236645945a947258946287229bd36f11ca4dfa0ddc461075613548408725030a06ea23bc56b0b5a4f9454d84d526de1cec22c8477046d131e0c286fd0d0a163c1f2816d02c61cac69285350a6e4bc2251d03701d2061438f926d0a6a1a441fc849481b3018c02285b101b2511c4e089b51316128c2cd85b710ae1f249d689c5288604b444983990e5e272c409875d0d761b642c48505098e05d404a472f89aa162c1d586f30dfa3fc40b68f6a8ddf15c42b98a8e8d7b11040be847da7be1166391872e88672ea45b293ad152106e60c285ad0865036625585b1099a16b4031804501b206e46f240d9808a018c2d884cd09561164230943f030a0364466847c81b303641f2447d952e11f42a08ba90cc7239c59f447d972e0cbc59d4459a7ca1af423e84590b3a16dc42b85410f92224c3778ba71512)) (q (ReplayFast.packedGroup 6 0x16b437d847d09aa0bb422c815d0e7d1e9e25a932f03a91e6637d862d89b2051c849461d8c3a22b454c45e18a964c24042911884a33cb48ba80c9017a0942270c0790f310f16848817b206e10042d787530b2212841e280a50ad213842f085e70e2e18b22e3c3a306e20eec16e85c725ce4ae40d5434986e21bec1a491090e921d0c170912281ab052c8ba922901aa030c2aa8229274a073a3d0c9df20d226fa1fbc3c307ed1b9e2c786e68cef00e466a427d8afe1d341cb80b504fa216c448889b100a1e9c8b5446f8b1211ba13ec677016a09f442d4341a14217547b04155868205523cec38102551de64e990c10e0901c603e8071004d1d8e4638cd4873f1d8c1cf893b01a61a140b686f1146602141478079041d0cce16c87790ff60cca3ccd1ab001612d2128c2290aae15540e881cf070e03d425a825102551e561718141225d1d8e58c876314651e4e26d88a322c908ce1f682328ec702143b145278b5a149a234c3650dea0b740d5846881b319fc06c476fa6e220dc24d41b9837246aa396c38d0b870b84188439f973a14ac39685c317620e7c8b78891113e168c9408b43119a03ac5d5906916f90e7e1cd83a1073e2d84546923716311a9e0a481c08b871cb43b8852b0d4e1dbc2e1879195b20b245a1476f96321d8e1678ad88d4f021429541b7825a1a9c0db47478e9e134c84c93708e771d8c99c472f81d20d4a396cbb30e5a2b64164879f16851cb6295870317651c963e88a448e4319147cd93e08c0b099c07583bf010a18121dec3bd1bdd1c0e81b909101ea03c40bd87028e2701b4013470f893e44ea2e1c735077e03e40bd81810b851c0e03f80268dc3021c3c946dd827e053c01346618b3e28f232dc12d219516ce1d0839f13c914ae5168a330b6616a429589790dba28d4314865b13cd14ae51985b30b5240a48948a1713ce198451b85a30dba14ac51a46dd8b0a1c4a330d12913ce15f40d19029142e16a481b83c30f1622bc074807b201628c451a8a2f0b3e10f43a6866086a710f434c83528b6728cc37086dd0eb216cc51646e1946640a41ff46dd909228d236bc6f30fa221c42814655858a281224dc59f087a126c32a46d388da20b444c88a08da30ee411183690356294a335c3a10cd5036e27580da87ff0ffc50246cda69a4e72235c267077211aa365c9e7145e04cc50e46c3942e1af616589788d770b244fb46b18d6202cc05889e48d6325bc05a89728d4f1f34416846c8cc31e6432241458752051232dc2830c2116ce2d98a0487ff0b1450b43fd897626c20f1c3fd07fe078a153c72124da088431f82dd077a1d4c1534483a71a1c04330831f0cb63c7a210c26d004d06be240848301e206bc210811f0702032413a8233225d1a9637d874888bf117c8f146a1878613ac38a44f387861d4c13392db01f23ccc38a84f305691a7e2d783c3258640da34ac4cb0f0e37921fbc3a30ea61e1c37a921f22c619ec1fb468385922652331c15b028e08cc25a87148c8f09b49ac463b83ca0c4231bc38d07060c82309c0b710aa215c44f88330c25188e4cf91c713151866369803308e90cc637a83308c2f177c7ce433b8d5e0cea309c56f06f71d3c21e86991e9a44ac246851706f61e5a302c0f926d61cd22e7d0691ebe29b22e6c4bb23451726504897d234627a22e1cf87017e0eac7ab81348b6b02cc66e40298b6a00a416889788b6b00a400e8a048b6725e49338a348b2b132c77b40298b5a1ffc014446988d24e5a07bc0f301ee009a2c6ca6110b62a020abc1571521153613786a88a67203437f452b87424a0227dc0e90d5913b642d84e98cee02d42e144e78d46377a26dc3b70e9e489a267d01f0a5d0826381815b0411131e33886751421077e0ef852e886712ac21943778b120dda18cc1d70631024e0ce8092866f0e9c19b41db86de076a251c74d11f1031636280c4862f0c5c3c844978b36125a247c1d71715121e00e82be885b10ac216425d80b2097223ac2671e0d11a61dc87e688cb0e8435d43f78f0e18ea157c65d055d0fd61df87ac85df16042e64179884605e2121c4ab0d4905f6255897c805312a40144157a38e2c72050c5730ade29c2025cb7f10b62c1a014c0a100960fd4091802882ab16342d6854d0192187a014ca2d146a00a450e859b023640dc1cd869101d245bc7cd87ee824716b40a18123019202f425a817d039d048e2d6814302aa13b40be84b507ed00a68d985ad145a285c5128a35146e0ecc21e859b0d461ddc45f85b5114625e4074889303a6073c42d837f031e064c502827502ae00a40df8a2f048615dc50e40a18096028408d90370d2203a45168a3513ce0bbc1d0916d106902860258a2d142e28d451b89e71ebe0e8493c404b8ea216b423485931ec646ec02583f5017a14ac0be812309ba0284470872b0a65012e7b183ad0b2611943739081003a012a234d1b30b5a11845168a17144a28dc4f3856f076610f42cd86a31ebe16d445188a701d220ac8db87a503a6073c268848d070e0dfc1c483f90a5e11a439587330d5e11d42c58ff10b6613fa23aca2f0522139c27481611ad111a6516856f13ce420451784e509d2214c89d80a9016a199c502921f052605844588d5c82ab0e940aa81be88cb16b43a8915b0b263d8c8dd80a1024614aa1fac3f5003a413a22fc2cb05a22be2221c56f283d) (q (ReplayFast.packedGroup 6 0xd7a041c2890106076e0ed82be8107020c384432583a6073468985ad2506231c06e8ce1020625e2027c01518760bac057804f07a603e405c832487a70bac057801518760f4c027c3bf04ce0e8c79892db08f203ec07e81e5009e2dba23cc3bf26510f4e6df83fd049a091c6f48ec91b590c961df81d3039a16b49b5838309c10b9e07c83bf06260ad4319854c83b303e41df8ff90326063c0ec82e184ca0f4a166c2a711f60e34170930705750ace1c68383049d0a461c683832725093ea0588fa81cf42343a1401585d602bc2d8801503920b741b2914d03de039c3c785af206e088415983bc81cf0d9416e83a70dc60a4491d401585d602bc07387530b5e1e7c81b9091109a0b3400a836f0e7a122412a83fc802b039c17580af022e0c9417580af022e40dc07d85af109a079c84883bf0b86080413c80150a1e0c8c190824f07060adc3bd82e703e90c9617580af0f3e16bc42685e101190b361df801d0be5045e37c86ed0e56123a073c0e70b620bac057878f0dea0dbc100870906bd039e17580af0b62039c39a87ff017204d447a88c70aaa400408b87390f1e0e9ca109173064a0b7c35941178f1e1bd4a1091730645039e17580af077e16c431887390e661e3c0b6858f01ce07340e880fd0abe16b40f782bf26c24c1404b803d08f210bc08b40e782da195498283db007a0ff407389c5059a2c5232ac2eb015e0efc0e985ad23e518c62d882eb015e1e3c37a83bf0b1e508449d83a70e7619fc39680fd05be07942f0d1e7263d170e9818039200116ce3de8a368403080498f41db8a1614eca0189eb03b625fa1b0c20d0e764ac42e1419183220d822a5c0e30b921ac466e442188424d9a27dd3430a0d0fde4f189fb238e27ca1b0c361278d0646783819106c2063413684fb004d0ae67c083f70571120e24185b31469120e02b84a90b6e215c4498a3522de125c5044301874e120c180417d896205f2286c38d05ba1a8227dc201007222f2275c99320d2266a093c3bf2136049c19044e1918e4e5425cc38d09d5123e0fa926c89130acc97c928e883711040ec43fd92e20b444f943f7856a3d5c7aa863d054504d607c83bf04ce0e8c48780d3251204d21e9c26d1e690ba626a938a82870efc0a1884f03ca4e040ec42a78bb21754394426ba7ea0c8a11ac0790e25077e11a81de824712c41fe40d58ae615b453940af824609ac0578b2f09c22d0429f8087167502be091826b165e0a9c4d68b3d0ade12cc1748b47015e00742e380d5057e2cc43c08a6f0e1a075ca0f40af85d22d1c2ce89ad054e2cf42598af9015e468c53740af874a3c3c0578b3f068b14ec15f42e9854e2cf44d692f314de117c1fb848f16890a9e87989ad14de15cc0eb82a7168e0ba45a283a1234a2be42e3848716621e043869069283e228c02684990972224c59f83d316750ba65a3859d1276173457c42a786e226b48798a6f03ae15cc8f48b4505d2121c2cc82a685d326b48d28af884d7285c091c26b068a048c174870305922afa174c26b02460d141628aff044e0ba4091826b068a0b1457f86af11de12245af853f083512260c2847d16ba150420dc08716b10d160918a1c85d32d945ad8a770b360a845af82d79ebe1a8c21e849d1146229c8db87a50a190a8627d91aa84d7048c16589b4837f0b5c1d480491e4a4d2c9b28711054206fc1c9926d13a634c20a9c6d505d1052e3a9927504d60d12091c12302961ebc0a943cb879641cc936415388be048c0a582cb0836054c37d835d0d05106e20082bf06e203541fb913d0b3214ec54489c5174e075c153c4ab21d650ba0a5c1230caa1aec1538883029510362b884bb05ee16dc333885708364bc2101c20327e50a0690e88a1015218c20edd1991415057625b8488829707ec1b78261021a42bc0ed41238246052c0ae84e1175e0a043708250850316c414087b70f1d0a065d787ad04a314ec5d4415d89c246c4128815d0dc210342a588e91146229c3d286a30501152e270815d0dc22e8c2a08087172105762d8815d0f1e138449d85e1098b115429d82c5162911561628b1682bb1abc25484e10f5a057435185b11df2021c262415d8d46115477c84bf02b911565d18ef9097e15045c8440d951614ec54442818a762e6424e86bc8297048c0a582cb1399052e22f801d057e052c2b9828111d2228c41586af095214ec29f89c513821bec2a5929707ae103421a89c3018a44ea140c1d70bb5052e0a58a9113161f4c00e85c7151629e483488a70f4a11541408a8688ab171c53c9069114e1e9435180ed0a761dac544845515091f4e1618a628297052c9148555074a3c3c057918702de0dc406a92cf070e274417ec53b0a7e022c5c7404b80962dda0aec53b0a7e2e3a091c15d05fa279c92b85b102460d7a17ec15d13ce28dc4bc82fd12f23c5c826415d82ba28dc7af88a70f4a228c351859b09521f4c0148a2d14621af621e86bc8fa724ec32a47b7858a1eda35ed1b70a1b1434246415d8d7a28dc7af88a3112628d41d0859b0b621e3c35792811fd6212c51684bf140a50fc51588ef0a7e057451847bda0d228923dbc93b16391ed629d8a4c8f6714fc1788a408f633c5c32a47afa06e4244078807904511eb62f087ab87460d2239fc4bf27710f3e25f82f081eb12fc07a84b504ca0f3a22cc18d1fd909a61348f3482bb) (ReplayFast.packedGroup 6 0x232005c3bf002a002c8799175027f3cb42aa8127a0da074a005c0150016015616e818306c64d448d680fb0dba0682005c00b002a16c402a808b024d015600a813f077e46a415f83710016042c9f280dd0df2056474f8dbf1b5a14ec02a824b047a37a40f08db6827f04fc0a7819909150566005920a824f1e3c14440f383a609b482140dd864600ec10681a9054e1d12037cb8920d22f2202ac99711ae215c3e48855113e13ac06e8ab0801700543a883a700160b740c1836326a243f4830826d045a1b74093400b802a1bd4005805501e64bfc0a3808b0eb601bc15f40f389520afc00a810b00df14ec07940558dea005402a92ff00de051e1df92ef245a0d6a037c6f502b201561d386f500aa01bc00a8371077e1b8c16f872d01f603f40f286dd028d056e5d0906916ed056600a800b05fa0afa079c599152e16dc42a8857113e1f245bc906901e5002e1b885ad030a002c19c8157829e051e01d832281e7055c5d040e78c46270a06ed1af14b103662c68a7a81831ed452840a784da03cc22080c1014d024e86c93270c8614d2037c5d50bae036202bc2cf133d005617580af002a015c0378042810719c4236404380520efc13385b1008603e4279890f056a18fc93881c9077e0e8c1339289260e1bec0ed8210808700a40e483a304ce1bec1df808301f603f4049830d0516010c91e8256808740e40ad88c7008607442ae85ee812703f407d8093247a14e2049c3a304ce50548ea80dc81070724049836f0105024e01481c90df6024a037c2eb015e015c09a8015003a0efc37d81c900de099c06e836f08f218b40f240dd8746099c1df809301f603f40f284fd1fda001c989409384ce0efc0e6847909723f62037c58907da056c7bd8507118e4d0a02bc06f05d602bc06e801524ae07bc2cc80f9077e024c38a84a901ce0d941b7936b07060a7402b85b710ae1f241fb8117859e2812073c06f05d602bc1df80150df6037492b80f901261c54014850d01ce015c2d781ef0b3212a42db88571056224c08b84c70dfe44ec05483d70a0a22cc779814702b208841de86630556029a0acc3bf0f4d039e3a883a706020e4a049c06f05d602bc06e801524ae07bc2cc80f90df60efc241938d0b161b942ef868b1f3a185447b831325620dbc4c39385238501be06e82eb015e1e7c17580af002a03740378365077e056407c82b901ce0dbc049873481cf0f8c25f843b03c20b9a037c2eb015e005406e815901f21bec1df85b103b207ac03787150a1a4a0c07381d5081648c47f3890103e907561df86fb01f207640ea8799004d07568969295040607d43bd93bc81cf0bac057936b07061fd4997406f877e1bec07c81d903d6079c0ac878f01ce01bc1c682df09720ad40ea82250abe009c13280a680df0efc37d80f903b207ac0ac806f028e4944191832107060ad415d87c5040d01be07c806f225a07a2037c3bf06420c7c037831683d703e416e8459229a07a6170802681cf039c47b838d070607aa0f3c3bf0df603e40ec8751074e21649c684630f321cb41b0839300df09b4037802683b316241f6815b04120a440f4850709ae0c420acc2e903b103760ac80dd005205f40b7859903ce495c00a40dd802a495c06e4207a11a1d020f5c8fb049e0a9c95140dd82b2005437d82eb015e0efc2d881eb06ca0dbc316885109160794103928303a611e406e855d0abe09bc1f586891ae507ae0ac80150df60bac05783bf0b6207ac12a82dd08b2453424581e504f2009c3c7826d04ba0ad43e0874284ab16c400a81eb0b12056437d82eb015e09541c1826b04ba1e3c316827884d711e40f284d9028e09aa12ac2eb015e00542d881eb040e056412a825d0f1e1e6413c425d8512195c35242558df60efc3fa848b03ca09e425c82cd0f1e23ec12792a2840f1bec1df85ad05da18b400081e508363efa0f5c6fb10a107a61f6815b26d24e220acc3a7002a0a749c686fb05d602bc103926b02b207ac2ef94191f3a09541b7832703d209bc1fa42558d0e0cda0f5c15903d5081e2d8820702fa132c2cd854a840f00542c5938d074e1bec17580af08c619e4234820704aa1e6412e86e310a2444c245425d8df60dbc19383dd242a122a12ac3a708c6162c9c683bf05be1cb407e81e5032e0fb40ad84fa840f162c29341ef805228c2046c6f90119079e02b85b710ae20ac2e486b1098e1bfa0edc3bf056a18fc3a883a70726146428681d50d5215543729420822f2824523884b13d1023608b81f50815020e1338478802b0054027c0292809005617580af009e16bc3ff8015009e0bac05783bf1fce102c0fa82bd24b216bc84881e7109a231c2e1808c809f013c1639404809f005417580af009e0dbc041813513ee23d43ff873503b637a438582e683b709246d6809327ee446425f82068107013c1b7801505d602bc14481db01060e949a341db88220dbc61d82eb015e0efc13882671e624b6c00e830d06060c146d68d3f1bee0be43f18fb7152637341f391f30915020e00a82eb015e0a24027836f0dce0efc19283fd0106076c329864f06de0efc93d870907ce1d9c15192910cba097421c847a810703f41df8de904aa0924154830d1b59013e00a8c3b05d602bc373804f07a6020c05c81ef00ee0a221e9c3bf04ce0e8c0fd8db11eb24b6c944863b26b5020e2d8808311ea))))) (q (q (q (ReplayFast.packedGroup 6 0x23d45cd8207016a19d4299424f8382006c27a8203151507a600580af11ea2d7a03ec1c1003601f41018b2c80fb0b1400581c100fa07a2101c0870d5507a605788f516e5070602a801b09ea070410190691146229c3d281e914c62c4c351849d045b166435e4203963a07a600d84f5058a07060a78af9029e29bc0e09069029e228c4158055167a02d48af41c180fa070205cc36b017101f65a3805500362c7403e87ff152215cc1cb85550aba07645d08bb5106202d436b41d9974202d433a846c8383002c5b2417386ae05ca02ac01b00aa46b4240818301e21e5403c802680ab006c02a80af0722021c0e086ab16822dec2cd82d9175e2c5c545839703d1070600d8055015e0e440e081d90a7e2dd20ecc1d90a7e2c420ecc53f150a2e5c0d188728383006c02a806f8a7e2cea02ac7ff0e6a029c2ae818102f611ba00dc05500de100400d830f0382080c5d38b9903b227120e0c39100920f12037c22d00de080c0e0422d80de080c00d89a5058a26ca0e0cb3f05862c52037c20300aa012400d88cd057e002c10e822d00de093c0e0825504ae097483488a311264f8212ed2671615076693381d884af01245cc406f84aa006c10180550016087446682bf165201245e080b3087a12ac9b181c100de228c415844884ab006c10180550092002c10e88cd057e26944ea89dd10b6224444f81c10f41093e4dc8b0316da499c5b8422d93be2f24595926717850876024821c8407006c22f801b119a0d120e0cf25040615540a48037038101269a9804902f6181c1144049877e122c0e8813d009215743ce421d877e1d448c091bb1ec608741d680e104da1902101cf250306174a00dc01b162a015400d82c500fa2cfa00dc0550a76080c00d8454840701f400d8b4080fb1ffc39a80f90aaa157c0c0817b04ea096c353802680ab080c02a807d234a2c5203ec05500fa2712101ca8900ab01f402a856d0406217c00589b5234a2bfa108c7c9078d080e101807d044908361b3918c8407233403e834482872a448348a7880fb050c03e879f0421050e03e805502861e7c05781f5a75a1f2442b856d1e25050e0a1807c81730eec05c4147893a507a03ec14f028e01f20c8c079096901f60a7807c80ab01540fa824f00aa06440fac1f5080208320fac20300aa07d4116824f83ae2712116c2d1131d0896a06898a841b0d1402ac0550f3e0834108422184c60ecc13e4211962a0b1459f420d80aa1e7c200853b162e0b145a041438802050a02ac055040608345d48b99174646ac46680e90d5a2cfa106c2030a7e021c5c7420380aa2a5c101853b041a1d3c2ce8221042246b48d980e917361ab45a04211801608440d18225045a2c5c1508af8845b1e042ce81a3208e1f1c3e8889f0eea245c383859d0e9e345c91784d11a4908965bb8b130f262cf2110c00b0422068c4668b9b162e02d4823843d0f8e1f34403882d09ca214a108c0af119a2d7a106c53b175e23340abc157168d080e03e88cd028714ec545405580aa050c0eb89c500aa050c0eb8203080214ec4e342038286075c02a89c503ae068c005853b138e46cc46689bb0412267c4da8793135907ae8d982be832303744c7414380aa050c4c782d114cd050e02a853b057e233403e411786d6033e172918d069e0d344fc822d0702199406786f125f902e6042929d00f20b8c26f405580aa02e408b8143080213120a1c055028e02e208bcb3f022e1004a144117822e46cc0a14147822e46cc2628143a8522cfa08bc59b015e068c08b814723520ec40ab86a30eee228c0a182c5010e15045884157858a2c720a3c4c5022d050e58a84db16f1045e1cc81a3168e2cc457c8b3f0e9e1e0416c916511461f241be8273148902e602a807d94c60b145374055801623343cf873501d6029c0b4822900fa021402a8b5d15aa2ea45d18b7905b20d5c19a40558a8250b2005c1170ae615b42b78055001627a492b8a42801701540059257022e15cc4f3400b80aa002c08b81470172050a0a3c56d0ae627aa08bc11700aa002c0a18029057e4ed492b812682874ed492b82eb015e050c15f81278a7628ba08bc05505d602bc07c81270322045c4fb412785d6015405787ff0aaa157409384a90f3e00a45188a2d140a16cc21e8675114614ec4158a2f08a60f5c859412785d6015405787ff0aaa157447a94052166042c1f18a2a821714fc518405585d601540a780ae80ab015487991751e5a155417580af077e049a02ac37105d602bc0858055011a055c12f410b8df6042c97f814681bb075c544405580160bac05783bf2352015406e82bf040607ac29d8aa082b314fc9f740dd85d6002c05781590dea0e9c1df91a9057e0dc429f93ef0116083407d80fd0dba0372106c3bf059a11e41598744841327340eb8a90840f0ed434c891684071d640b782030eb205bc2cc85ff1122227c29d87a10b9a2a8c8348a7c840714ec0faca6703ae26920f5c1d70a762772005c2eb001602ba0f4c1a31155079e1da835283b717fc5da41d9962a14ec58b415986e20e9c3a88159066107563b387448393469453c41a98cd6215a0acc2dd26a2191c36e406180c24dd2005c0150016053e39a818102f603ac07c83bf00f20214210400b877e0054005837107a2023481b80fb01fa1b7419186371d921d143a4871d0ef61e0c15b408d8dda) (ReplayFast.packedGroup 6 0x4d4005404f808601bc02a85af00c23c5c23887ff0a76013a030c0550f3e018429d80db80de28ba038c589078616bc3a9942510fd018602a909100860bac285806f00c21d8c50b82c50a7e281451580d30e7d018602a9091206e03c4037818d0a7e01c4515405580c21d6429d81530ffe1cd42af804300de16c43c784a9145e015406d8f551eae14a476b83fb14560f8c157927682a70184357875901b701bc2d88a370f1e01547f540cd80de279a033c06f14690186021806f00c2461451a406185d6010c0378a350b1e142ca02853f0de628ac1bb83e324a2033468384fe80ab01bc02184bf0a7e28aa023d1850087010c023404f94360b14505404780de013a021c05500de1e7c02380431f2606bc51a8a050bfe224444f81ee808701bc0308a1d0086002a030c06f0ffe011c0a98a2d0aaa157439a82eb0cee1a4c28086f70dd60f5c03084c713ce0cf451a406185d61cd40b487ff0b2e03e41df879f00de099c48782b506221a4410980670456063423a80bf2775011e3ff855f0aaa157439a80f9077e1e7c037802901b6002c13181af04420eb48c08047023e426c0308f550d163fc2131c06f0cee473a02ac0af00de098c81b80e90b36285c51680550e4228d2131c26300de3e4c1ff426380de00a4518806f142e28dc0a98a2d13ce1a8c13141ef8b6607ba115ca3703de289438682d90ec9036e133822b01b509a65d381f516c509960578f53167d028e2b1855901465092037c01b0c0a01ba0c8c53b167d01be043819100de06441648085287101be0378b4084c74c4445188a70f4a08b20c8c1b9235613740c8425d8f022d1c1d98b8083132ed41f78ba082ff2ea459f86ad173105ce16c8172816b1d4c2d584d5104e05fc0c480b484b70e343664221802e088212bc5d90da105f60be852a82a712a429541298252054a12ac0c704d1093e17580ae838f0e8c0e342258b46182a110c01f04b507ce24c85b710ae1f2444981f2835310340d441f3850219aa0f4c1112651076e259919e83b302bc9d68b3e83a7115c34a40b3896602ca0e4cf1309aa06a20e0c4f71eda0bfa025d06b02c9006e025845f038203f400d80fb02e2003412f803d0a0a06de0db81f324d9070681b800c836f07cc46741b5a5e23e120a8c5890a06141426c83ed0671038e0c193a681b301f412f40b58b1215a4220846e801b006c006804b057e16b40c2907b0b9606dc05a815101b206d42558a9b0e0e1c9c07141b581b2006c006804b057e172c0eb88cd0449038ea0f83b503922c1a06cc1b7009610cc0db801b001a012c15f85ad030a41ec38384d50a620fe405a859d235603a48d488cd07621dd445387a5092a1a8c0da89b0816b012c0db800d057e006c12185cb016a166c06c8a6a816b012c0db800d057e006c2e580e302a2469405a41518096003415f8185003616b437e815102820ce422f41b78036003402582bf01cf16242d6818509aa14c483d847d0eae10fc29040e38096273206cc573001626a45938b0503ae02ce18a85b6801b012c00d85b1001a02cc8ab868d0f1e036426584bb1dee038c58986711635038e25d8ef70cea12ec77b8673173d0366059801b0b62455c3c7800d0096006c8ab87690d1a16c44e184b10b2902d65358a9d24ce2a9a059c00d009612a42d884cb01c6166405980b503ae468c1f98cdc816b02cc2b9800d009612a42cc80b50b6e215c3e480e6816b12a42d884cb01c608244e1899f016a19d40db40b3801a012c25485b10996038c4c580d9150e298c33a80b3036f1a6468086171a050366071820914d616d454e400d803612840db800d0b32012c06c89bb0b9a2c1a0dbc00d14f203660c1804b003616c41b580d901d6117a006c04b001a117a079cd9b0a263b52075c48b0282068206cc15107da020426680371f4d003600d83290096002c06c86f3075e0034075848b003205040d084d906e64df404840eb877e05ec11481e5133a03ca006c00b00361bcc1d786f7077e003c008800d07da11bc4ce909b0d1200dc97840d980360ca4285807d01b2122c0a084d9212503661df817b242a0794849855d03a501f60a883ed0a09012e3d7804a80ab1e1c20592750cba4b52025c04b036e01f402a801b040613d405c8b87161a13b453f404b81b201f402580af073616640db8055017203ac0e084ed25022bda0e0cb35058a2c22075cb0f058a2ce206cc07d009606dc02a801b0eb213d405c8a8301b2224444f85ce8097070407581b700fa1d6402a804b160e13a45bb41c181d606dc0e0801a836f006c101805500fa07640db80af09ea076c0f4859d07360884592928115f508861da859d034602bc1cd82d90442216c448889f1a2e1dda110c8ab169d07a60d18b2d178a08845a841db94d2187453a41b783b201f42b8875900aa006c10184f5151606dc12a8b1683b301f40a780af03b241a44518893076a0b649f0807d0e9a02bc00d84f500aa224c0ed81a316264ad459e41dba7c217fc53241d980fa15c43ac8055003606de27a8a91163a076c7e581d880fb02e403e8b0700aa01f40f48573003602e40db82c5166106de1ce80b90ffe15742aa8b7f16ee1bcc33a80b5036e140a0f4c01b0172070627a8a78817303ac05c407d8036070403e8203162d01f60e0807d0b3a07a416c801b072e093c0d182551156080c5a0425580aa)) (q (ReplayFast.packedGroup 6 0x2952075c1830bba03aa0bec0291315054e0098982824700a40c980b2823f00a40388599023d03560098029152102ae01489e6813f00a400989f08053035405581230b3a054c014809f146900a678b802882a7003406a80ab00520f3413a402981560354080817d01aa040401482bf0246167405586131459048e05580f481ab048c06a806f001a23d45184123809e03564bc80ab801a02860e5801a801b02ac0068a1700e3006c0378486801b01c4050804f015600344d640a1815602841368a16814301c402784a90b62132c009833a80e302ac0098b46801b035405080ab001a064c057859d14de2d1403884bb0b6e0bdc42b86670f9214fc0da400d8026003450b40a18156028409140d5815603542ce84bb0b6e215c3e48152824704042ce80ab015e048c2db88570f92098a0acc9ef275a292a055c0ab0bb602bc0558159076e0bac0d7897913ce1a8c7af80430ae63f94451835909321f2451594430c6a04b420786ca835f0edc0378181288e262c35183591fca270424c843305e2063a0cbcb9906322a220c9c0130b62146a0c7c06f0036272c9f1818180de006c0bdc26b090d056605585db02b201bc3d8804282ab28c47af815511460ab4517415982b2004c35780ab0b62132c25484e682b309b44bc414b890e04be8d28a12815703d409780ab002602bc5488759031d047e0098043023e2732097c013025e28dc098801b00264f8c5da413180de006c243801304a104be05780ab026202ce0978013008600a44f88a49130607b40594131808602bc00d84870b32047c08d412f802615cc2b78a9c823f004c0218a91280e2e842b981db0c69046e00989cc81eb004c51b40ab802602ac07a8a36815702ac0098f17001a28da055c0130c72010c01482bf0b32090c2db88551066004c0218ba10c962732009c0130ea602ac08d800b0b5e0f0c0579091206e21343cf92db1e66079400e819706e2023496b411b8026046c3cf80ae8237004c08d811f0036287208fc013015e0f0c2d7801d0752072c15f82770a76288208dca7703ae26d2055c0ab0236002c00a8371011a088208dc0ab0b5e1ffc009811b16c602ac4da84bb023e166c48e849710ae2bfc3e48893090e04bc53b82f7243a1f0c9538667015204b436c80130b6214ec86b8b5c825f004c08d8b63015626d408f84971e2e2bfa08fc01316b628745c5801b039629da08dc0ab002628741bc801a8157004c05740718ae208ac51a401380261d4c2d78071206e02ac9da80430ffe013c518871f023611848d98d15025e047c512412f9f7e10fc8fd90be823f0b644f38a3505d61b2c51781610ef21b7c89c8d6b065a353a055c01300e201bc175801b029602ac20082bf0b5e0f0c9a59037023e075c29d89c5095204bc07d825f036e05c403e850513860f5c338833c825f01bc038811f03ae100415f8013135a14fc9f782c901164fb208fc01300e201bc20082bf0b5e0f0c9a59037131614ec06e810d01f6097c0db81710a0a0fa40ac410d931603661658a6e81572a3c0eb89ca80e302ac00989e70ae60e64086897901b2424481b84bb023e03ec0fa8a350b362474517883d04fa09c442b81b70cce00743e494430c6a04b40549389046601c2086c0130156279c2d78043009e28c438f811b08c228d47a98a2f104e14dc26a8193099d036636180ab80de006c00982eb029605ec0c0818f02f6006c03784870b3217940d780ab036e0362055c18100de006c243817b0a76004c175814b00421bbc2cc801d04d624a4255891d107a215442b866f0cd220cc3e48893276e510c31a875d026204bc05586db03c640dc07480fd092a0f2c34886b5267e043474541af80360f440c0806f090e05ec29d801305d6052c37785990b6212a42658b9916ee16dc0db82d910ae1f2444993b72886204c09680950a0a05d404581ae831f008437781d300de006c24385990b6209a42c484a9031d09a6037801b090e16642f2826f04cb0b2c59e41d380de006c243826b059609920c0c06f0036121c0bd853b00260bac0a580210dde16642d884a91512179441e85b7150e199c42b81bf11261d7436c807d090905ee00982eb003601bc0a586ef0b5e2a3c4e588d704d2215c3e49443124e04b45cf82cb168a06dc0a8807d030205ec0f2814c82970f0c3c393cb07560de49188717029506fe12a809d1ff5063e789883d10ae199c3e4866b0c6a158c2f5411f8b6212a40e940f59f1a006a009c2eb037e01bc02180d10b220a042d5871f00260c3c3ff9091206e046c78b83e1031e0d047e680f508fe11cc85f40138e3e16ac3a984d51f7e14bc21f844108ee004c08f863d0f0a1142140c1bf008601bc2d8847106bd09f624b8a04837f06fc00e801b04f106fe2d783c3037e501413b83a904f325e413ac2d11409027e04f8a0484e70b4458d41bf878616bc17587530036072c0df4271945a179451a426f939617944e1426d9e2e006a135c53b138906d65378b3b0ae6510c31a83e3025a02a40da426394de0e649f840298052007400d422ba73e44f414c86ee829716bc0a54221a5ae097a109c37125ae09e20f7c01512e907b62cc859d14a107667798d72835f0e6417581ed0f96518417d944280cb102478080650399063611481ce82a707645374135942e28749138a0480c31544246404f80de013c0578a1d0086) (q (ReplayFast.packedGroup 6 0xed40828352809b0b2c0064047820246ec023804d057e1c24308404d808e09d428583ad237646047b187510596285c1df826701363eb41a581e50916469c25c40478012040400d8f8d1e2e007415f80a1020a00a6009853b02fd00561bf81d0801b0034066898a801b003403389ca801b011c4bc804700363e340bd400b8012002c08080130412002c0808013146e006c7c6801d068a2ea2005c013176a046c009804703c5002602a8009002a01c400985b101121d642b8878f005201340a68055005202242d880130012002c00a800d0eb21e3c02681f10ae2099c03783bf0b8e01c42cc83a316ee12ec17b85b70cce215442b8309113e1f24449921d0f8602a436c8293000e0c3496d81e504aa08a419c85550abe45147a687b924990136004800b002a01bc00e85c700e20e8c00989bb20d201341a489c4805302242b880550012002c00a806f0b8e01c40148a79029a262a044c0550012002c00a85c700e202242b9809f015605345bf40ab813e02242b980550012002c00a85c700e21664009893b097616dc42a8857113e20cc1bd815a813f02242b980550012002c00a806f0b8e01c44e589bb12760ed438681471385022602a80090016005403785c700e200a45478a79131624ec1da870d0976110c543405580aa15c43ac800900160054006826700de0efc0388599074600a400985b1152227340c484bb05ee16dc333885706121f2490e80a90526001c96d81e504aa08a419c855f0a7635cc5d4405581aa15cc004800b002a01bc038859900262ed44e6893b09762e842db88570f9206c409686f506ba0b4c56e400980aa01bc004800d009e23d451140558012287402a8089016602ac0f880710b3215c404f8009097616dc5ad88570f92224c95387c3025a1b64928853f16b102ce0048a1d0112002402a80ab16c601c42cc8573013e12ec2db885510ae20cc44f80710b32006c2b98009032612ec1bd8b5a813f002402a859d013e0222055c0091369027e5ae80090a7601c424381ef0b9a280a044c009005229da02ac00900262d92004c0b3001215cc04f804300aa16241e781c900de042c037804f1475015605980091ea6036c04f40098166027c004857300de00340098a550b3a022451f853f096e293c2db8855113e459443c80548113010c2b9806f01d61624271801314aa104425f83e30112013c527854726fe4dbc05588410952261411b8f730d320254786865d242e3af2075c06f005251bc0ac40b383a6027a055c4052889027e00480eb013e02cc0558a35022e047c0b781270b1211942f64127823e121c7a991a51415047e29f859d024e28ac2c485730251045e055800901d6027c0598a351ea6167408b848702de3d4c4bf89730a6e05744bd41178ae6142c4c0812f12fd02ae07580aa8167027c07580090b3a09c204fc0eb0012004c059809f035e045c0a585730026166429f87b50f6629042c4849907c606a42db411782a603ae00480eb022e047c00d801d026205f400985b10f1e0e642b980710a7e166400681630b12050c25d85b710aa215c44f88930cd641a43ae855d081a13e45ba81830db205420b1c57300e216640b184bb06d616dc42a8857113e4edc0c18d8d0a2a3d320bec57300e216640069427097616dc42a889f20d203045bf413180e214fc0c781810286270208fc00901d6045c098811f002616c43c783190ae601c42cc80130b6212ec2db885510ae227c9db815b06d64c32098c00900e21664137411f93960c645cf4117822e047c07580710a7e004c0988b97028716242b980710b3204a2097c58902530f8c0f982f0822f00240da40eb80120354075817d002616c43c7839b0ae201c42cc8029002612ec2db885510ae227c44981430eba0dac36c93371e9903ae0148a8e81830dac07540b3805202ca05bc69308f9002605b806f001203042ce802913ce15cc1cc804f022e04a409786fc825301bc51841178ae601bc01486cb03661f1c44f9165144902de00480c10b3a02dc2b98129030e121c08b4187944a05344bc41298182002405b83990ae61674006801b02c6162c379809b025207b20b1c0710a762de40c0814d876a1c343c440b78052262c4f380290026006c038853b02862a2445493e3105e02dc5434009801201bc006804f03b5002600481630182167408b80c10b3a058c004814d032628b418c8978829b16c41af801d022f25e42e68a048013030400d836b00e214fc1d58009001a006c1b580710a7e14ec23583b9005227140cb8b8f0b1e0f940b6872b030e060c08b80810299058e01480cd03d600a44f3853f0a7600a400d812386d6048a004c58b0c1e1bcc7f881630cf606ac86f874500121932091c3ab1512075454240c1818201bc07a40c1802603040388a368183004c51b853b0b32030406a83990ae6003400d809b0252048c2c586f303db140c097c12d042206ca091c0131751030600980c100e246cc52840c183da004c28585990a7614fc0fa89830182048c09741f583da15cc006801300360eac13384a90b6e215c3e486350152047c2c781930d0a058c5dc82930102022c10741ed8052004c4f880290026006c03883ab0a7614fc5518a9506d607563798ff10d0219ec0d590df03a90156037801300aa23d451341e380de27c20edc8791461074e03780aa836b004c5da41af8026) (ReplayFast.packedGroup 6 0x40a459e4143a1e240a459887af20521abc34c849f076a050c814814716821cbc8d54147887a168c2ba876f0e8e2cec2618c9c82871ebc878902911be050c2c082030ec22cc459e8b470d322cec3b78b40828740a459f41418afe41a402188a30db21f244388322827f1cc44864135871e001c18e413185a6036a06bc0cf042a042a062c0c501ae1afc3638efe825f0e0499e412d886e00f4864400980121e42094c009073d049e004852a82470024117411d8012047208fc00920ed046e0048f7c822f00242a2410d80121522085c00916f9041e0048ba481fb00245d540f9801228ca07ac009176103b60048b9c81d700245c940e380122d8206ec0091631036e0048ad881ab002454640cf80122d0a066c0091765032e03585130496305a060cc1d0a26322a05cc3a107362622057c0af08ea088c1b48657005a00ca057c0b910c602bc1c090ff08ea099c06080f907724d5c04740c190c602e40fe828f04463f243048369005902e630c84750167027408793d8815f099c7f78f4680cf02e40578bad0166019a05cc009176216a40658b9f20522d140578bad01662e542c0869d09361e94453931122b22ed2057ca3500122ec42d280af0b82155c05981b8815f02bc26880b3037228d2057c009176216940658b9f087a0304547857d034602bc0048bb10e9e168c3cb88a31ebe02e2060c009176244a458d82c5017340a45a240b380122ec405985a506a22e7c0048bb10986369c00480b31762130c696849f176a1a642ab85a5205246cc5a281df0d5e2dfc736829f03cd02ce0048bad17620f640598bb4816f15f424f843d091a145c2a940b3801216843a78bb1098616a4059903b2052237c6668a8f0ad62d145cf8ba703460edc34d84d323121dda059c00920c62ec2057c78b176902ae16582d3157102861e08cba813f0dfc88f4089801207ec1b685c7011216bc0bb80e503f6023439b888304c1022600481770112171c04f81fb06da040402386f5038e19b449d941b282a48540e6409f801246a41b681fb2836100437a840681130404027407180120e7c5d88a8d01722df4038879f0c0a1ffc5d98b190b2e1a641da8e0f0eed01c600480b916fa2a341cf8bb10afe2d841cc87af00122d0c1cf8bb117562ecc3c7869b008605cc36c8ad924721abc5c98f5107f63b9a024c42f1041011e00484068027011c00981cb21e645d41df813e808f004c0248047088e011c009808100df16a42e84067972a14f45d3404d801205da023c009009e27240238013009200249bd8b18808f00240238771009a101c4f0404f8396004a023c0470025013600981cb0439011e0048bb1043e2eca021d3450eb900765989069168d004e009845e80373d9c0e8837f2519004e00980091686002416589c88027418c0838f8f0186004c00c82b080273c5c264400d80122722005c00902ee2722004c00b0012006c026400b8036002c0d280af0012013c51891b3144a0b6450b801d0b3a093c021800d0742068c00988e91156228c50288930f8615dc36c8a2f0d5e13542c488ef016d0076009801b146d002600d8009008e002a00dc00900ce002c0eb806f003600744e3800d034a004c2d8820900e20224a0482070a76228c4e2889311421f0c33386d9037e01f411480288113002400581d700de019c00d801d138e030413540718012002c0eb8013034a082434c84a90b6200343ac878f12d2270a033c0090016075c037801b003a271c006853b0b320e842b981a5002616c410489ad138a23a4940853f1146270c9f787c911260f8c45087c30cce1b640ec865b24a10036005800d00ce0134005800d00ce013c1278043034a068c0098a35142e28dc51883b70d4623a43a784a90d5e46cc4518a25026a064c3658161287e12fc6b140678012011e0d293b4801b0034004800b03ae01bc4e5806f0012002c0eb81a50026082400d801d138e12a434c80472812081c29d88a3114e27143d2822d0326270a023c009034a01bc0eb801b003a271c8d6846b03ca14fc04093ee801b002400581d700de272c4d68009001601bc0eb801b003a271c00689c3032609aa006c0090026002c0d2806f0412075c00d801d138e166416b400b801600344f3400b808e0034005804d91ea013c518400b801a25e40058f1704e9002e00684a90b62004c00587590f1e28dc51684cb0ce220047f54047809a011c02180af001a002c0278155142d013602380431e2e004c0ab4047801a03d400580af0736011c78b845e808f1674006800b145a4a0450b4029877e07340e880fb01fa15742aa830a801b01bc0058759003600740b785710012004c2d8878f001a2a444c58029008e01347a6853b114614fc06e889327de1eac1f18a7700421d7c3ae86670db206fc282807d028206b2026c00b001a01bc3ac801b003a05bc4c580131522002401487070e1a29e40c1820d05a64fb2023c01315221a644c584bb0b62002c3ac878f12d22a1a014c06f00160434006c01b0396006c78b800d1f1a01bc3ac801d02de00a40768190801b006c7c6806f0eb20074135816e801700340058a8f146a040400d801d1f1a509a005c00d0202002402393b50036013453783bf0136002c543858f12760f940b6872b0dd21ce407181a1039a033c698400b801a040400493b50036007415f800b0a7614fc0918a7900ab)))) (q (q (ReplayFast.packedGroup 6 0x296455f810100f223341df82d105a62ab413380b1057e167c00585a903a205a4037876d01f61a3c084884915b6036c06b84d302ba2b4c1a8814481b743c456482d90b52333445d817101022b7404d926f23e20cd467182f319a1035e1698ad481a7207442340cda1aa043205fc09d0e1203fa053c08b003d02360468024814714d4217814e813302646e8812d1b89026609e80431b81021e2ab81dd1fae0092038c5a50b8a170421792f480db169488d842b029a14c202ace25025a3872023c5a5029a06f40a7401f803e06740cf80550026067c0ce801f00aa16a40e88f6700da4b941a8903900e20dc4023407981561a5c4ca4071833a007c0cf80550b5207441df930e80db067c0ce801f00aa16a40e883bf248e3d9a02ac5a903a20e1c7b38079022212d40a6812a808f0e241bf8046803f0dac098800d00aa042c113806d00f2021c06d819d06aa0dc40718099046201c406780d7009a0ecc06685a30d460ccc3838535003e440c80f85d51ce6083c1248e0281330dc4098800d0252019c02a8227033a067c1aa81070132034c0538589046a059c89787cb025d0266133806d00f2021c0ce819f0146026405f912f07020e1c14693670a0a043c7f4812e8133099c0ce819f022602640f440558262003402a80db01ba0b04067410d882204320aac41107bd052e20884028087108c0214149894a010a0a2c53d008504f620e8042826b10640214133882e010a096c41500850496212804281fb055407e40b19f3e02c2041c57b0105048e09e81488243179c12b406780ce272a08ec385026903d6306812c809b22bc02640d5883e010a05ac4950a9e1242026c159009a004c07c404d81aa05640068177009a03d407c8133016a05ca083c0e30216041c31780d482371c643a540fd9b2e145476f40f7894e010a076d0531a5903ae6ff932e817f02fc07b811481cf12bc02140df800e05d4446845b1f7d02c67c090e50569026e1fd80428113231c808404381d6010c5cb878b01d6010c5cb85a7246603a40588a85023a2e542bf874d0346102c348946b248617145c6858109322e3c21e807d02362e4203ec4d30cc1010e02186d901d6026c0a589c1145602245ca80ed00fa01bc06f404380862e54044c0eb0112026a021c0ed01ce2e440588a850afe0e840218b7501d643c451540e78136039c51540ed8162052c4e08b8d0c522a1204dc0eb01622a145c7857901da2e4408e8b95074228ac8788b75008628ac0758b8f023a2e5436f8b5906e21b6407e8b1125ae01bc04d40fd81d628ac8788b75023a03f45ca411d909203aa08dc0eb1456490c2ab81b881fb02c48b48a8481db052c4e08a2b119a037e1658b3a816f160c92140b18296270405882d11e2e2c42058c0eb0162026e59d82cb013502c65c680b1172a026c1419267162102c63c6814b09920f52026c7870099026e0a589c0811b155c2de40898f1a1bcc96a82ef289a066c2e24055a0520562023d127013d00a62c38d4503864cec02c9048803f021c85288c88017056400f80470eb2046c005401f803e056c06e8047013605640058029127605b49f1899d0e721cac02a91b306bd01560b686850756026c0c1918d04b500a606680ed005202c406a8159001a0224046903d0306015408540b18052056c06e80470136099c1df81cb0b261f3c16d871b06860ad2014c0ed019a007c02380292376122a014c15b01ba056400680d501620224014903d011b047449380e2805300a407186f506e24b5c245408983461a642d1874f02b200343e387d1113e20cc8b287730926042c05b80e9254203f2014ca45020e1bcc014401f82b60374023809b02b2002c006801f002211ac0908125021612b404485af0b5a033407e86990e1a03e400980d5011a03b426580df016234148468d02811b05b439c81a081130efc0ad80dd008e1b3c04d404782b603740ac808d01aa00340238089028a16bc848884d0f9e04941a5408d82b20034023875302b603741df81a50246047496d808d042640f2091c159024505760d180b10e4a128a091c0f9001a004c06a80e301ea011c31483d104be03b408582d902ba041c89c807f024505760db807c826704740ae408981f200340238089002604cc0bbc401207904ce08e81768113003407e813301c6056c06e808902f704c40064133801a011c07a80f900260354962815b021604cc31480ec82670b641cd856b088a162408381330dbe15dc2699139112e0d5c3fc88390a7a07020bbc0d501ea2e2c0ae858901d905ce5c580ec8113022407c416f8202004a0b1d33b13ad058631086250c4e398a0aec0e301aa041c7a980f482b70564168800c82a715ec0a94159828603e20abca35143a1b7c51741558a22144c6cf41538ce21b4a0a8c5591f29053e0ee8d2c8287021c004411380da01e408981110efe08d2042c07f00dd00260a1814f010a00220a6c5572075050e3d7814b02860214164814c829703ac0a18153206e03a4515840110922e442cf814b225251ac5c68645106a224c0a8414b81d6052c0a1415381d6212446f8143172e3d7c4518893058a05448948b1082a32e545c683471509052616a85a90b0e09040a484b50c3d0536878814320521a7412e8add1592237c569876f06a60f2456b414b858a2c420a1c143028f237c09341438f5e40a45a388df0286) (ReplayFast.packedGroup 6 0x1cac74840ad81fa142c7ff824b0bf605840204093885e10e400f850b1c4a38346ba81251bfa0126024809280eb03f40a180fb020a13540fc820502ce02f4048406d81fa050c036810503f2446a036c03d00da186c09080ec80db03f40a1803d02ca050c06a80f500da389421a80c31aee0252036c14301aa0f5c00f806d015a01d421a80c31d121b04746407581fa050c01e816480db03f40a1803d02ca03bc07a80fd0286035400f8075086a04c4036814d02d606640c5805d06463b746af81351cbd03be07a80fd0286035401e801f0a1617ec125817125be47e40d08435021a0534422805d10da03bc0ac417181fa050c06a803d033200940a6843502cb003c972818c82b3397c6a68dfd0fe23ed4086413585e608f44db404180820432092d07901a7034c08640d5807a017c2158090802f005c0928158802f005c09a80d51d5d005e0b28eb8801f003c00b8090827b04f409680431abd04f66ad813d1ab105b609e8e8082cb04b47674159827a010c756414f893e12b44e1411f89aa059a061c10502da039c05d8199029e1cac06180e58332067c07e814300721c240e780e51dde0592061c11f02da03f40cc80b10236050c06180c10d1a05642ad828504fe0c1c1c983b1039e03a400889c306a627320b6c01d2615029e0b68135014d05b6741812d1d110286123824d00a9002e050800a81b3036400540cf819e002a00dc01b001501c6038800a80db01b40054087810e002a046c08d0015028e051800a804b00940054167a0be002a05bc0b7001503ae075800a808f011c005415d9eee002a0add013001502ee05d800a805300a400541599b4e002a0a7c14f0015054e45d800a81db03b400541518852002a0a6c14d0015052e0a8800a810b0214005414790d6002a037c06f00150506424800a827308ec005413186a2002a097c65f001504ae3b6800a82531ff400541238d6e002a090c9990015047e696800a823b3c0c0054115a0ae002a089d0fb0015044689a800a821f43c4005410b9ece002a083cd4500150416697800a820340ec00540fd8b4a002a07dc581001503e62d4800a81ef12f400540f38f1a002a078c78b0015039e2e2800a81b7170400540d78b7e002a065c5870015030e2c2800a8183160c00540a781aa3a02035c147001500fe8ac800a800f002c2b0855b0b82159c2b285b901b2130c01f8007251a0e2c78a40419f4a4c8a01fc00b0ab6001c0e181c5007e030c06d400781ce001c00585610ace15942ad85c1014e0362003c00b01ce15842b385650ab6170406c84c30b72010400580810ac2156c00385650ea243741c5806f1e2a4d2c819845e8083002c2b085670aca156c2e080d90eaa1d5c3b380e7098616e41c5808b085e10d4078806b0e8a01048d482be808303043a880cb01ae086c15281990a26010446540d794ae264456386291585032e09c8c250f82032a060c89d18da31f40608cad05ea1f04277829b18b101ae00585610ab617043aa87510ea61594382872b1eaa14bc15f820b00d6322c2888cae80d715842b2852f057e0e2c0e883db01e601ac3a980d681e72ffc08f8c6680d704e4612824b00d503c62b0838b27860472077c6272645039e00585670aca15842ad85c10b72049a022c0fd0d8e0112071c0f701ce270a068cf8f00150326141800a801b017c02d91528017002c00640bd83324e6a057c14300222712056ce8b01ea3a02028c3a122de226443a882d112220cc44f86710e9a15f40d1843d093e1a642d181531e9a08947af87ef2276201c364848d015a04cc28b805101de43140a54065805a02ba005c00b00c9005600a815902f6005600a80d10026005478b80d104f1005609380e30b52161c00981231a8a070c06480bd04520052071c12702de003206dc58707160e1413d81c28037161c2d4801a814318cc32c8fdf1c46085c05040a58986056204ec0a5013a11fa06cc5bb089d02863be80a121810346260922301a20f841bf8115007203c413d40cf8b4a436402e8024816b1cc429740b18aaa155c8a340ab99fe376a006c159001901ee51b803381f251ac093402d86d211d4090822300664f6c01686510cf900be2fc802f02a9011607985150a223652013c01105a627da011c02319f204b467a4023827a010c679402181ee026c6e7401d86e6007a008c1010022117c058816f0156008415f801d1176004405885a9020205bc22f80ab00420afc00e83c3258e43c444183730046098414790af0851008e00880ab0162040422f816f00420afc00e83730d3e16a41e192c71e7e01ec0ff80230f160112010d1a92356491c777837f071200842a1901c804346a41c58389235606142d480592616009c05f808b014a3cfc04386ab009500761658011016205bc06c80ab00420db4080845f03f643c400e88a3016a033c5a2810921d502d642480b080430044058816f01b2212428590f10b520b2c5978b45003a008445188a711261e948b788a1167a1b1435c83510d5e3d4404d80b5020a374a067cb31168a2d1c1d0814081630044032c2cb019d0046005806f00fe1db407d83bf235201bc878810100220194058926f03c200dc06d80dd85a60b4455640db9eb617d414740d78d322b72058c0b101ad004600882b081af00f404c40b182de040403c800b016201bc16882d3155a099c95440b185a6)) (q (ReplayFast.packedGroup 6 0x940048147057d004e01280f900120afc007800d1386135492b8105131600d42be805100ce4e34380866702460f5c213870f0a5e20a4383879a801300940a08067002a262c06580f901ae003401a8025001e1a640a08067002a262c00689c30af619c42d0850b00121d7c9408891135a20cc28e812a8013004c00683950272002200ac025001e003402889c280270094007800d1386004c4c581410029005e0a38066802b0144033400f804a27340788111025e00940a9898b00ce1d340268151004a1a444e389c5001a270c2be81a3029e10f492e807c801b0094006810f12f10036012800d139a030401f400d804a26ec024800f22ca229445387a30f4a007c01286990b4605a40c2800d138d003e0128978801b1c340a4809b00c2147a003c007185d002e08185e88013009407c8015001211340e7801b1dde034403b834a8013009406588c72506485402040038012039c012800f0006002400e800b057e005c01e808f00b61ccc022400b804a003c0018009003a005c01e808f00b600340464009804a003c001801d005a025c1b78253005e049c004800b04f100260128127001203f4980832f0d8609e433e85fc805f009401986af005e0024021827901920164365813c805f009401e8f0b0255002e23381ba80073d44012800306e6002c017842d00be009499d815d024d00be0a5800b804a000c1b984c900161ccc017803708ba466c034802502c60a1a01bc00306e6002c01280fd01b2148c018c44d0d8500be0018373004a09e2000c02500021322001c02507f2000a007c0250e7a003c073400b801600d2016c01d04b2025a004c099005e005c004813d0062043c0028279024e00b43614031802e002401c801f00b6004c008898b034e008c8f88037010a08a4018845e8073022402986c2805f005c017800900720062018c0c709910006000802505a625e2005c0c1022900160128096800303040278001028608e401d801d005e4b7a000c001000a043c0f040058002050c060823900ba0014133804f00160efc15b4005828608e406e805680030124000802f003a08e402380a10009000602480008007000c04b40019ea208e401280970062000202ec23900f101660af8508809f03dc080402f8332007e0a180f9089a117c00f801301f204c4060810b00b203a40e8838921221134087825d248e03fc97280c7013e3cfc333868501ae12640088067139a02e43d4401f81f207441bf810b005e013c059805d00c6007c04f406381f21134045807880bb03e4226845e809f032c027928c80ab2d145da8b9f0be2019a017c02f00a703e4226402f805e01e405b808b0225012e0a780c101ad012607c8130805300a401c88f31e16042a00cc0f91e16023c0e7801901d5001e1c28006808f009401e92de8087047c01288f3067d01060fb80e1020d00c626a80fb01fa08140fc8090805f039c004c06b014a0022002c0050061007e01a80f302324294017814d0862005c3989051003d00d6264802f8012049a012c14300d5007e15f8025029a007a012c145015e049a00fc01701f62342007c0b7099100060a1801300010016007812d1d0900060c2800307f200148a981a1007200942b18087000203f40a1804b119a46a48d5838900b24b9405f8f3f08bd003e1fc813302d900160a1800f01cd000e0018073000a022c03f80fd028606148d481b92356011c1bf84d5017e037c791811d01ca0dcc98540058006022c039807f01fa050c0028709030a46ac08d808701fe132404e801f0e4619f422f401fa356050c001807f0e1201cc0458185010e46a41bf80bf023a0e2c20980630d560dcc985801f005e0982018c0351d1500be07e874523360c6c025401fa206061429a80250e62155c08a400f822a030426440058006022c0074003800a010c001801f0c9200ba00fc0430006003e0a681b8800b010c001814b00da030c0ad8143001e01047578eb901c6030c76280491c3a180407e80d7029a007c2968004803f007c74280fd0a1607740cc818b00ba356c72c810d05e600c411e9107108101260a193c5030a0016285810d107e1efc6c8801f1d0a053407e80d70a1602c40678e5906560012020d10301fa010c00180e7029a02d2007c0fd0086000c073814d001e04fc017c01f2616039c0618199014600bc84f80c4805f0204037400f8086000c0a5806d0186056c0a680bb00ea007c0a18413001e02448bd80cf27b200ec017910301c6025474b8e6b1ac202ac020402f81ce053407e850b0a5e029c398802f0131010e02c91aa806b010c7404003803e00d40014041847a13c452e403580724c2a017ceaf00aa357c67c82f309e204dc3dd8841022d000e0c2806d0286024421c842f003e142c0d08035130a014c02480411d023a2c6c28e9109de045c420883f1ee61efc0aa802f000633bc83280bf1a3501260a180490121014e0298eaf0c063b72029c5f90bee3ad2020c50b0082397c7328d7d1caa13bc0868841107e3dcc3df8155005e000c6759065017e3462020c0411d5e365c76e8053065613bc08680cd1082000c7b981548083189c1228040806b050c0488071085e14d421c801f0a16024c01a8e8b1b2e02b40248e5e815b08f4029832b01a60a5410c862b052e427c76d403580e210bc29a806d003e01240568e811c8a00d411f862702f2) (q (ReplayFast.packedGroup 4 0x3e4012800f018204c406d8029004a0024047803d0a124cec0a0800b0e6e1414100810902ae1b2c669400f81f204ea005c02500124cec047803d0212008a001c009002203e40098002800303e40048001002a000a000c00b00020034093400181f2009403480c10262035c7cb8f011f5e061400083f113ed002e01280f9003e00c2003c007002e032c01f8141001e00240058055019209ca005c00900160b4458980c90031002e00486990b4610f40058374802f032c01f8141001e00245da8ba124ce0b2c58e80c9168d003e004802502de04a401440078012001c008807a800f003c00b800680330994004401781f2002400ac011002704c409340078282001c0098f50800f00940a08007057e004e00480252366009c0088a3504f21b0c512870922ca07f444a40078012009401380110026001c0a08021006a005413c86c3005601943868a24802b03e406080db02621cc400a844b2845005601280f90182035c098809908b600f42b48f0b003214940e74013804a03e424c804a801f279c006c0110013009400482bf002e03e40128013136a003c2d18009057e00344e193e107362244940889f135a459422681951375004e012800f001a270c00989c50aea0054033867100a2262c1d2811d0152020c414882d113e22642f1912a802b) (ReplayFast.packedGroup 0 0x70006003407c800100260012000c001024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35126 : (runProg 6 (evenMask 217) (s35126,get4 s35126 0) p35126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h32 h39 h44 h56 h64 h68 h79 h80 h96 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s35126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R Z4947 u12 12),Z923,Z923⟩,⟨(R u39 Z1784 39),Z6196,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u49 Z2529 49),Z7495,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u68 Z182 68),Z3850,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1131,Z5136,Z1131,Z1131⟩,⟨Z1976,Z6556,Z1976,Z1976⟩,⟨Z2778,Z7688,Z2778,Z2778⟩⟩,⟨⟨Z353,(R (R Z4380 u32 32) u96 96),Z353,Z353⟩,⟨Z1335,Z5433,Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z7011,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2991,Z7835,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z543 79),(R Z4745 u12 12),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1485 93),(R (R Z5662 u32 32) u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z7328,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,(R Z4984 u12 12),Z962,Z962⟩,⟨Z1830,Z6280,Z1830,Z1830⟩,⟨(R u49 Z2576 49),(R Z7530 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1155 24),Z5176,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z2034 39),Z6620,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u39 Z2804 39),(R Z7726 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4516 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5466,Z1356,Z1356⟩,⟨Z2229,Z7128,Z2229,Z2229⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4803,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),(R (R Z5724 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),Z7390,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z994 24),(R Z5020 u12 12),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1906 109),Z6364,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),(R Z7563 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,Z4032,Z277,Z277⟩,⟨(R u24 Z1202 24),Z5342,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2071,Z6696,Z2071,Z2071⟩,⟨(R u56 Z2852 56),Z7746,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z489,(R (R Z4548 u32 32) u96 96),Z489,Z489⟩,⟨Z1396,(R (R Z5536 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u44 Z2253 44),Z7202,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u124 Z3100 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4849 u32 32) u96 96),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5800,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7444 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),Z5090,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1957,Z6444,Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z7600,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4274,Z296,Z296⟩,⟨(R u93 Z1287 93),Z5375,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R (R Z6945 u64 64) u80 80),Z2133,Z2133⟩,⟨(R Z2968 u60 60),(R Z7786 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z508,Z4652,Z508,Z508⟩,⟨Z1441,(R (R Z5603 u32 32) u96 96),Z1441,Z1441⟩,⟨(R u109 Z2320 109),Z7266,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3183⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4896,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6096,Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R Z7465 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z929,(R Z4957 u12 12),Z929,Z929⟩,⟨(R Z1813 u103 103),Z6216,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R Z7500 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u68 Z186 68),Z3857,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1141,(R (R Z5141 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u39 Z1987 39),Z6572,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2782 u120 120),Z7697,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4427 u32 32) u96 96),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1342,Z5445,Z1342,Z1342⟩,⟨(R Z2188 u108 108),(R Z7030 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,(R Z7847 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z547,Z4755,Z547,Z547⟩,⟨(R u93 Z1490 93),Z5691,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z7349,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3293⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z971,(R Z4997 u12 12),Z971,Z971⟩,⟨Z1847,(R Z6300 u80 80),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z7537,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1186,Z5314,Z1186,Z1186⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6656,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7730,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4525 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1360,Z5492,Z1360,Z1360⟩,⟨Z2233,(R Z7144 u64 64),Z2233,Z2233⟩,Z3051⟩,⟨⟨Z685,Z4812,Z685,Z685⟩,⟨(R u93 Z1534 93),(R (R Z5737 u32 32) u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7405 u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1002 24),(R Z5028 u12 12),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1936,Z6388,Z1936,Z1936⟩,⟨Z2628,Z7582,Z2628,Z2628⟩⟩,⟨⟨Z284,(R Z4084 u12 12),Z284,Z284⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z5352 u32 32) u96 96),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6708 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7761,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z496,Z4556,Z496,Z496⟩,⟨Z1407,Z5542,Z1407,Z1407⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),(R Z7214 u64 64),(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u79 Z767 79),(R (R Z4854 u32 32) u96 96),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5852,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R Z7450 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z6500,Z1963,Z1963⟩,⟨(R u56 Z2736 56),(R Z7604 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z300,Z4288,Z300,Z300⟩,⟨Z1304,Z5383,Z1304,Z1304⟩,⟨(R u44 Z2140 44),(R Z6958 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z2973 124),(R Z7795 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u124 Z1448 124),Z5615,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7287,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3206⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4912 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z6120,Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z4964 u12 12),Z934,Z934⟩,⟨Z1818,(R Z6232 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z7516,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u68 Z190 68),Z3873,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨(R Z1145 u88 88),(R (R Z5147 u32 32) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2000 39),Z6592,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2787,Z7702,Z2787,Z2787⟩⟩,⟨⟨(R u68 Z386 68),Z4452,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1347,(R (R Z5454 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u44 Z2197 44),(R Z7080 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u79 Z555 79),Z4786,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),(R (R Z5711 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z7356,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R (R (R Z5006 u12 12) u32 32) u96 96),Z983,Z983⟩,⟨(R u68 Z1854 68),(R Z6328 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2591 49),Z7542,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,(R Z3973 u12 12),Z262,Z262⟩,⟨Z1192,Z5320,Z1192,Z1192⟩,⟨(R u56 Z2044 56),(R Z6672 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7736,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z476,(R (R Z4529 u32 32) u96 96),Z476,Z476⟩,⟨Z1380,(R (R Z5521 u32 32) u96 96),Z1380,Z1380⟩,⟨(R Z2237 u108 108),Z7165,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨Z693,Z4817,Z693,Z693⟩,⟨Z1553,(R (R Z5745 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2435,(R Z7415 u80 80),Z2435,Z2435⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R Z5046 u12 12),Z1019,Z1019⟩,⟨Z1943,Z6408,Z1943,Z1943⟩,⟨(R u124 Z2663 124),Z7586,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z288,(R Z4116 u12 12),Z288,Z288⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5363 u32 32) u96 96),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2083,Z6908,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z7771,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4584,Z500,Z500⟩,⟨Z1411,Z5576,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z7225,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4862,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6048,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z7455 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1095,Z5106,Z1095,Z1095⟩,⟨Z1967,Z6520,Z1967,Z1967⟩,⟨(R u56 Z2748 56),(R Z7611 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4327 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1319,Z5401,Z1319,Z1319⟩,⟨(R u44 Z2151 44),(R Z6991 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2983 124),Z7808,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4735 u12 12),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u124 Z1455 124),Z5636,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2332 45),(R Z7305 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩,⟨⟨Z904,(R Z4920 u12 12),Z904,Z904⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨(R u113 Z2521 113),(R Z7484 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,(R Z4970 u12 12),Z957,Z957⟩,⟨(R u44 Z1823 44),Z6256,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2557 113),Z7522,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3877,Z194,Z194⟩,⟨(R u24 Z1149 24),Z5159,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2030,Z6608,Z2030,Z2030⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7709,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4474,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,(R (R Z5459 u32 32) u96 96),Z1352,Z1352⟩,⟨Z2204,Z7098,Z2204,Z2204⟩,(R u124 Z3028 124)⟩,⟨⟨(R u68 Z593 68),Z4793,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1506 29),(R (R Z5718 u32 32) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R Z7369 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z989,(R Z5014 u12 12),Z989,Z989⟩,⟨(R u68 Z1863 68),(R Z6344 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2605 113),Z7553,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,(R (R Z4007 u32 32) u96 96),Z270,Z270⟩,⟨(R Z1197 u88 88),(R (R Z5329 u32 32) u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,Z6683,Z2048,Z2048⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7742,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4535 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨Z2241,(R Z7194 u80 80),Z2241,Z2241⟩,(R u124 Z3091 124)⟩,⟨⟨Z714,Z4831,Z714,Z714⟩,⟨(R u93 Z1590 93),Z5773,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,(R Z7434 u80 80),Z2469,Z2469⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3762,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1029 68),(R (R Z5077 u32 32) u96 96),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1949,Z6428,Z1949,Z1949⟩,⟨(R Z2677 u120 120),Z7591,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z292,Z4155,Z292,Z292⟩,⟨(R u29 Z1255 29),(R (R Z5368 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z6932 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7782,Z2946,Z2946⟩⟩,⟨⟨Z504,Z4602,Z504,Z504⟩,⟨(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R Z5598 u32 32) u96 96),(R (R (R Z1436 u12 12) u32 32) u60 60),(R (R (R Z1436 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2315 109),Z7248,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z4874,(R (R (R Z798 u12 12) u15 15) u32 32),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨Z1723,Z6068,Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3843,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u24 Z1111 24),(R (R Z5127 u32 32) u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1972,Z6536,Z1972,Z1972⟩,⟨Z2768,(R Z7626 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z4350,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1327,(R (R Z5420 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2171,Z7003,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R Z7814 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z538 u15 15),(R (R (R Z4740 u12 12) u32 32) u96 96),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1472 29),(R (R Z5656 u32 32) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z7318,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨Z908,(R Z4942 u12 12),Z908,Z908⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,(R Z4953 u12 12),Z924,Z924⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z7497,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u68 Z183 68),Z3854,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1138,Z5137,Z1138,Z1138⟩,⟨(R u39 Z1978 39),Z6560,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2779,Z7689,Z2779,Z2779⟩⟩,⟨⟨(R u24 Z356 24),Z4396,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1336,Z5436,Z1336,Z1336⟩,⟨(R Z2185 u108 108),Z7012,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2992,Z7844,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z544 79),(R Z4750 u12 12),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7330,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z4985 u12 12),Z967,Z967⟩,⟨(R u44 Z1832 44),Z6284,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2577 49),Z7531,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1156 24),Z5177,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u39 Z2035 39),Z6624,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2807 39),Z7727,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4518 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z5467,Z1357,Z1357⟩,⟨Z2230,(R Z7136 u64 64),Z2230,Z2230⟩,(R u124 Z3033 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4804,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5732 u32 32) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7398 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z996 24),(R Z5022 u12 12),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1920 u103 103),Z6368,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2616 113),(R Z7565 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,(R (R (R Z4078 u12 12) u32 32) u96 96),Z281,Z281⟩,⟨(R u24 Z1204 24),Z5343,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2074,(R Z6700 u64 64),Z2074,Z2074⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7747 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z491,(R (R Z4550 u32 32) u96 96),Z491,Z491⟩,⟨Z1400,(R (R Z5537 u32 32) u96 96),Z1400,Z1400⟩,⟨(R (R u44 Z2263 44) u60 60),Z7205,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4850 u32 32) u96 96),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5801,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2485 u80 80),(R Z7445 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5091 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1960,(R Z6445 u64 64),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z7601,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z297,Z4277,Z297,Z297⟩,⟨(R u93 Z1292 93),Z5376,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,⟨(R Z2969 u60 60),Z7789,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z509,Z4656,Z509,Z509⟩,⟨Z1442,(R (R Z5606 u32 32) u96 96),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z7268,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4905 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z6100 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z7466 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R Z4959 u12 12),Z930,Z930⟩,⟨(R Z1814 u103 103),Z6220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z7512,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u68 Z187 68),Z3861,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1142 u88 88),(R (R Z5142 u32 32) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),Z6580,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2783 u120 120),Z7699,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4429,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1343,Z5447,Z1343,Z1343⟩,⟨Z2189,(R Z7035 u64 64),Z2189,Z2189⟩,⟨Z3015,(R Z7850 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z548,(R (R Z4757 u32 32) u96 96),Z548,Z548⟩,⟨(R u93 Z1492 93),Z5693,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z7351,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R (R Z5002 u12 12) u32 32) u96 96),Z979,Z979⟩,⟨(R u68 Z1848 68),(R Z6312 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2588 49),(R Z7538 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1187,Z5315,Z1187,Z1187⟩,⟨(R u39 Z2039 39),Z6660,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2835 u120 120),(R Z7731 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4526 u32 32) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨Z2234,Z7147,Z2234,Z2234⟩,(R u124 Z3079 124)⟩,⟨⟨Z686,Z4814,Z686,Z686⟩,⟨(R u93 Z1535 93),(R (R Z5738 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R Z7409 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z1004,(R Z5040 u12 12),Z1004,Z1004⟩,⟨Z1937,Z6392,Z1937,Z1937⟩,⟨(R u56 Z2647 56),Z7583,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z285,(R Z4088 u12 12),Z285,Z285⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5353,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6712 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),(R Z7762 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z497,Z4564,Z497,Z497⟩,⟨Z1408,Z5544,Z1408,Z1408⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z7216,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,Z3105⟩,⟨⟨(R u79 Z768 79),(R (R Z4857 u32 32) u96 96),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5890,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),(R Z7451 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5101,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,Z6504,Z1964,Z1964⟩,⟨Z2742,Z7606,Z2742,Z2742⟩⟩,⟨⟨(R u39 Z307 39),Z4292,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨Z2145,Z6962,Z2145,Z2145⟩,⟨(R u124 Z2975 124),Z7803,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z528,Z4708,Z528,Z528⟩,⟨(R u124 Z1449 124),Z5616,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2329,Z7290,Z2329,Z2329⟩,Z3207⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6128,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z7479 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R Z4965 u12 12),Z936,Z936⟩,⟨Z1819,Z6240,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z7519,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u68 Z191 68),Z3874,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1146,Z5151,Z1146,Z1146⟩,⟨(R u39 Z2001 39),Z6596,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7703,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z4470 u32 32) u96 96),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1348,(R (R Z5455 u32 32) u96 96),Z1348,Z1348⟩,⟨(R u44 Z2198 44),(R (R Z7081 u64 64) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u79 Z556 79),Z4787,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5712 u32 32) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2365 109),(R Z7361 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z985,(R (R (R Z5007 u12 12) u32 32) u96 96),Z985,Z985⟩,⟨Z1856,(R Z6336 u80 80),Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z7543,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,(R Z3975 u12 12),Z263,Z263⟩,⟨Z1193,Z5321,Z1193,Z1193⟩,⟨Z2045,Z6676,Z2045,Z2045⟩,⟨(R Z2839 u103 103),Z7737,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z478,(R (R Z4531 u32 32) u96 96),Z478,Z478⟩,⟨Z1382,Z5522,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z7169 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3085 124)⟩,⟨⟨Z694,Z4819,Z694,Z694⟩,⟨(R u29 Z1564 29),(R (R Z5746 u32 32) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2442 44),(R Z7417 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u68 Z1023 68),(R Z5049 u12 12),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1945,Z6412,Z1945,Z1945⟩,⟨(R u124 Z2668 124),(R Z7587 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z289,(R (R Z4146 u32 32) u96 96),Z289,Z289⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5364 u32 32) u96 96),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u45 Z2084 45),Z6914,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z7773,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4588,Z501,Z501⟩,⟨Z1412,(R (R Z5587 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z7238,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4863,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7457 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3827,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u24 Z1098 24),Z5108,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1968,Z6524,Z1968,Z1968⟩,⟨(R u56 Z2749 56),Z7619,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z329,(R (R Z4328 u32 32) u96 96),Z329,Z329⟩,⟨Z1321,Z5402,Z1321,Z1321⟩,⟨(R u44 Z2152 44),Z6992,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2984 124),Z7809,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4736 u12 12),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u124 Z1459 124),Z5642,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2333 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z905,(R Z4937 u12 12),Z905,Z905⟩,⟨Z1761,Z6156,Z1761,Z1761⟩,⟨Z2522,(R (R Z7485 u64 64) u80 80),Z2522,Z2522⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R Z4972 u12 12),Z958,Z958⟩,⟨Z1824,Z6260,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7523,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1151 24),Z5163,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u39 Z2031 39),Z6612,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2796 56),Z7710,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4513 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,(R (R Z5462 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2207,Z7119,Z2207,Z2207⟩,(R u124 Z3029 124)⟩,⟨⟨Z594,Z4798,Z594,Z594⟩,⟨(R u29 Z1507 29),(R (R Z5719 u32 32) u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7375,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z990 24),(R Z5015 u12 12),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1865 u108 108),(R (R Z6348 u64 64) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),(R Z7556 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z273,(R (R Z4008 u32 32) u96 96),Z273,Z273⟩,⟨(R Z1198 u88 88),Z5330,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2050 56),Z6684,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2846 56),Z7743,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4536 u32 32) u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1391,(R (R Z5532 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u44 Z2243 44),(R Z7199 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3093 124)⟩,⟨⟨Z716,(R (R Z4838 u32 32) u96 96),Z716,Z716⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5777,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2475,(R Z7435 u80 80),Z2475,Z2475⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1030,Z5079,Z1030,Z1030⟩,⟨Z1951,Z6432,Z1951,Z1951⟩,⟨(R u49 Z2682 49),(R Z7596 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z4266,Z293,Z293⟩,⟨(R u29 Z1267 29),(R (R Z5371 u32 32) u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R Z6936 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z7783,Z2953,Z2953⟩⟩,⟨⟨Z505,Z4604,Z505,Z505⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5599 u32 32) u96 96),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),Z7251,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4875,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,⟨Z1733,Z6080,Z1733,Z1733⟩,⟨(R u113 Z2509 113),(R Z7462 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3847,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1114,Z5129,Z1114,Z1114⟩,⟨Z1973,Z6540,Z1973,Z1973⟩,⟨Z2769,Z7628,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z340 79),Z4352,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨Z2180,Z7005,Z2180,Z2180⟩,⟨(R u124 Z2988 124),(R Z7816 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4741 u12 12),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u29 Z1475 29),(R (R Z5657 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),(R Z7319 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3242⟩,⟨⟨Z920,(R Z4943 u12 12),Z920,Z920⟩,⟨(R u39 Z1770 39),Z6180,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2526 49),Z7490,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R (R (R Z4955 u12 12) u32 32) u96 96),Z926,Z926⟩,⟨Z1799,Z6204,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z7498,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u68 Z184 68),Z3855,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1139,(R (R Z5138 u32 32) u96 96),Z1139,Z1139⟩,⟨(R u39 Z1983 39),Z6564,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,Z7691,Z2780,Z2780⟩⟩,⟨⟨(R u24 Z361 24),Z4422,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1337,Z5442,Z1337,Z1337⟩,⟨(R Z2186 u108 108),Z7014,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2997,(R Z7845 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z545 79),Z4753,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1488 93),Z5671,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z7344,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z968,(R (R (R Z4991 u12 12) u32 32) u96 96),Z968,Z968⟩,⟨(R u44 Z1835 44),Z6288,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2578 49),Z7533,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z5182,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6625 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2828,Z7728,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4519 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5475,Z1358,Z1358⟩,⟨Z2231,Z7137,Z2231,Z2231⟩,(R u124 Z3034 124)⟩,⟨⟨Z671,Z4806,Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5733 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R Z7402 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R Z5024 u12 12),Z998,Z998⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z7579,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,(R (R (R Z4079 u12 12) u32 32) u96 96),Z282,Z282⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5345,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6704,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7754,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z492,(R (R Z4551 u32 32) u96 96),Z492,Z492⟩,⟨Z1402,(R (R Z5540 u32 32) u96 96),Z1402,Z1402⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z7207,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4852 u32 32) u96 96),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1659,Z5806,Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7447 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z5093,Z1065,Z1065⟩,⟨Z1961,(R Z6448 u64 64),Z1961,Z1961⟩,⟨Z2731,Z7602,Z2731,Z2731⟩⟩,⟨⟨Z298,Z4280,Z298,Z298⟩,⟨(R u93 Z1293 93),Z5380,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2138 44),Z6951,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2970 u60 60),(R Z7790 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,Z4676,Z510,Z510⟩,⟨(R u124 Z1443 124),(R (R Z5607 u32 32) u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),(R Z7271 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3198⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4906 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,Z6108,Z1750,Z1750⟩,⟨(R u113 Z2514 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4960 u12 12),Z932,Z932⟩,⟨Z1815,Z6224,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z7513,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u68 Z188 68),Z3866,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R Z1143 u88 88),(R (R Z5143 u32 32) u96 96),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1998 39),Z6584,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2784 u120 120),Z7700,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z373 24),Z4442,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1344,Z5448,Z1344,Z1344⟩,⟨(R u44 Z2191 44),Z7045,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3018⟩,⟨⟨(R u79 Z550 79),Z4758,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1493 93),(R (R Z5708 u32 32) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),(R Z7352 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R (R Z5003 u12 12) u32 32) u96 96),Z980,Z980⟩,⟨Z1850,(R Z6316 u80 80),Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z7540,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3902,Z256,Z256⟩,⟨Z1190,(R (R Z5316 u32 32) u96 96),Z1190,Z1190⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6664,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7733,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,(R (R Z4527 u32 32) u96 96),Z459,Z459⟩,⟨Z1369,Z5498,Z1369,Z1369⟩,⟨Z2235,Z7149,Z2235,Z2235⟩,(R u124 Z3080 124)⟩,⟨⟨Z688,(R (R Z4815 u32 32) u96 96),Z688,Z688⟩,⟨(R u93 Z1536 93),(R (R Z5741 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7410 u64 64) u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1007 24),(R Z5041 u12 12),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1940,Z6396,Z1940,Z1940⟩,⟨(R Z2652 u60 60),Z7584,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z286,(R Z4096 u12 12),Z286,Z286⟩,⟨(R u24 Z1213 24),Z5354,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6893,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R Z7767 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z498,Z4568,Z498,Z498⟩,⟨Z1409,Z5545,Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z7218,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4858 u32 32) u96 96),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5938,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3799,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1082 93),Z5103,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1965,Z6512,Z1965,Z1965⟩,⟨Z2743,Z7608,Z2743,Z2743⟩⟩,⟨⟨(R u39 Z310 39),Z4314,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1315,Z5389,Z1315,Z1315⟩,⟨(R u44 Z2147 44),(R Z6970 u64 64),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u124 Z2976 124),Z7804,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z532,Z4732,Z532,Z532⟩,⟨Z1453,Z5618,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R Z7298 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3208⟩,⟨⟨Z883,(R Z4916 u12 12),Z883,Z883⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7481 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z4967 u12 12),Z941,Z941⟩,⟨(R u44 Z1820 44),Z6244,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2555 113),Z7520,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u68 Z192 68),Z3875,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨(R Z1147 u88 88),Z5156,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2002 39),(R Z6599 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2792 56),(R Z7704 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4471 u32 32) u96 96),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1349,(R (R Z5457 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u44 Z2199 44),Z7087,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3024 u60 60)⟩,⟨⟨(R u79 Z557 79),(R (R Z4788 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R Z5715 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2381,Z7362,Z2381,Z2381⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R (R (R Z5010 u12 12) u32 32) u96 96),Z986,Z986⟩,⟨(R u68 Z1857 68),(R Z6341 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2603 113),Z7544,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3991,Z267,Z267⟩,⟨(R Z1195 u88 88),Z5326,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u56 Z2046 56),Z6680,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2841 56),Z7738,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4532 u32 32) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1383,Z5523,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R Z7171 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3087 124)⟩,⟨⟨Z695,(R (R Z4827 u32 32) u96 96),Z695,Z695⟩,⟨(R u29 Z1566 29),(R (R Z5752 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2453 44),(R Z7421 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1024,(R Z5056 u12 12),Z1024,Z1024⟩,⟨Z1946,Z6416,Z1946,Z1946⟩,⟨(R u124 Z2669 124),Z7588,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z290,(R (R Z4147 u32 32) u96 96),Z290,Z290⟩,⟨(R (R u24 Z1222 24) u32 32),(R (R Z5366 u32 32) u96 96),(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u109 Z2110 109),Z6924,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),Z7774,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4596,Z502,Z502⟩,⟨Z1413,Z5588,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z7246,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4869,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6060,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7458 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3829,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u24 Z1107 24),Z5109,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1969,Z6528,Z1969,Z1969⟩,⟨(R u56 Z2750 56),(R Z7622 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u79 Z331 79),Z4336,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1322,Z5407,Z1322,Z1322⟩,⟨Z2156,Z6995,Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z7810,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4738 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1468 29),(R (R Z5653 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z7311,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z906,(R Z4939 u12 12),Z906,Z906⟩,⟨Z1762,Z6164,Z1762,Z1762⟩,⟨(R u49 Z2523 49),(R Z7486 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z959,(R (R (R Z4980 u12 12) u32 32) u96 96),Z959,Z959⟩,⟨(R u44 Z1826 44),Z6272,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2574,Z7525,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1153 24),Z5164,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u39 Z2032 39),Z6613,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7711 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4514 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1354,(R (R Z5463 u32 32) u96 96),Z1354,Z1354⟩,⟨Z2209,Z7125,Z2209,Z2209⟩,(R u124 Z3030 124)⟩,⟨⟨(R u68 Z599 68),Z4800,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1508 29),(R (R Z5720 u32 32) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R Z7376 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3326⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z991,(R Z5016 u12 12),Z991,Z991⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6352,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2613 113),Z7559,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z275,Z4016,Z275,Z275⟩,⟨(R Z1199 u88 88),Z5340,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2067,(R Z6688 u64 64),Z2067,Z2067⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7744,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z486,(R (R Z4546 u32 32) u96 96),Z486,Z486⟩,⟨Z1394,(R (R Z5533 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u44 Z2244 44),(R Z7200 u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 Z3096 124)⟩,⟨⟨Z717,Z4839,Z717,Z717⟩,⟨(R u93 Z1592 93),Z5778,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),(R Z7442 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3764,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1031 68),Z5081,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1953,Z6436,Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z7597,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z294,(R (R Z4270 u32 32) u96 96),Z294,Z294⟩,⟨(R u93 Z1281 93),(R (R Z5372 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z6938 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z7784,Z2964,Z2964⟩⟩,⟨⟨Z506,Z4616,Z506,Z506⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R Z5601 u32 32) u96 96),(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2318 109),(R Z7256 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z802 u12 12) u15 15) u32 32),Z4887,(R (R (R Z802 u12 12) u15 15) u32 32),(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨Z1735,Z6084,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z7463 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3848,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1120,Z5131,Z1120,Z1120⟩,⟨Z1974,Z6548,Z1974,Z1974⟩,⟨Z2770,Z7630,Z2770,Z2770⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4378 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z5429,Z1330,Z1330⟩,⟨Z2182,(R Z7008 u64 64),Z2182,Z2182⟩,⟨Z2989,(R Z7817 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z541,(R Z4742 u12 12),Z541,Z541⟩,⟨(R u29 Z1483 29),(R (R Z5658 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z7323,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3258⟩,⟨⟨Z921,(R Z4945 u12 12),Z921,Z921⟩,⟨(R u39 Z1782 39),Z6184,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2527 49),Z7492,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R Z4956 u12 12),Z927,Z927⟩,⟨(R Z1812 u103 103),Z6212,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z7499,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u68 Z185 68),Z3856,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1140,(R (R Z5139 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R Z6568 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2781 u120 120),(R Z7696 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4426 u32 32) u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1341,(R (R Z5443 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2187,Z7029,Z2187,Z2187⟩,⟨Z2999,Z7846,Z2999,Z2999⟩⟩,⟨⟨Z546,Z4754,Z546,Z546⟩,⟨(R u93 Z1489 93),Z5674,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z7345,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R Z4996 u12 12),Z969,Z969⟩,⟨Z1845,(R Z6292 u64 64),Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z7534,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3884,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨(R u39 Z2037 39),(R Z6628 u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2831,(R Z7729 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4520 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z5480,Z1359,Z1359⟩,⟨Z2232,Z7139,Z2232,Z2232⟩,(R u124 Z3035 124)⟩,⟨⟨Z682,Z4811,Z682,Z682⟩,⟨(R u93 Z1533 93),(R (R Z5736 u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),(R Z7403 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1000 24),(R Z5027 u12 12),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1931,Z6384,Z1931,Z1931⟩,⟨Z2626,Z7580,Z2626,Z2626⟩⟩,⟨⟨Z283,(R (R (R Z4080 u12 12) u32 32) u96 96),Z283,Z283⟩,⟨(R u24 Z1207 24),Z5350,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2078 u103 103),(R Z6705 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7758 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z495,(R (R Z4552 u32 32) u96 96),Z495,Z495⟩,⟨Z1406,(R (R Z5541 u32 32) u96 96),Z1406,Z1406⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z7210,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z722 u77 77),(R (R Z4853 u32 32) u96 96),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7448 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5095,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,Z6496,Z1962,Z1962⟩,⟨Z2734,Z7603,Z2734,Z2734⟩⟩,⟨⟨Z299,Z4285,Z299,Z299⟩,⟨(R u93 Z1299 93),Z5381,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2139 44),Z6954,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2972 u60 60),(R Z7793 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z511,Z4702,Z511,Z511⟩,⟨Z1447,Z5611,Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z7285,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3205⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4910 u12 12) u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z6116,Z1751,Z1751⟩,⟨(R u113 Z2515 113),(R Z7477 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z933,(R Z4961 u12 12),Z933,Z933⟩,⟨(R Z1817 u103 103),Z6228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z7514,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u68 Z189 68),Z3868,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R Z1144 u88 88),(R (R Z5146 u32 32) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1999 39),Z6588,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2786 u120 120),Z7701,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u68 Z380 68),Z4444,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1345,Z5453,Z1345,Z1345⟩,⟨(R u44 Z2194 44),(R Z7074 u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u79 Z551 79),Z4761,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1495 93),(R (R Z5710 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z7353,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R (R (R Z5005 u12 12) u32 32) u96 96),Z982,Z982⟩,⟨(R u68 Z1851 68),(R Z6320 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2590 49),Z7541,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3946,Z261,Z261⟩,⟨Z1191,Z5317,Z1191,Z1191⟩,⟨(R u56 Z2042 56),Z6668,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7735,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z465,(R (R Z4528 u32 32) u96 96),Z465,Z465⟩,⟨Z1370,(R (R Z5510 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z7150,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z689,Z4816,Z689,Z689⟩,⟨(R Z1552 u96 96),(R (R Z5742 u32 32) u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7413 u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u68 Z1018 68),(R Z5045 u12 12),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1942,(R Z6400 u64 64),Z1942,Z1942⟩,⟨(R u124 Z2662 124),Z7585,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z287,(R Z4104 u12 12),Z287,Z287⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5357,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2082 u120 120),(R Z6900 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2928 113),Z7770,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨Z1410,Z5553,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7224,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4859,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6036,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R Z7453 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3800,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u93 Z1083 93),(R (R Z5104 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6516,Z1966,Z1966⟩,⟨(R u56 Z2745 56),Z7610,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4326 u32 32) u96 96),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1317,Z5397,Z1317,Z1317⟩,⟨(R u44 Z2150 44),Z6983,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2979,(R Z7807 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4733 u12 12),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u124 Z1454 124),Z5633,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2331 45),(R Z7299 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3209⟩,⟨⟨Z894,(R Z4919 u12 12),Z894,Z894⟩,⟨Z1759,Z6136,Z1759,Z1759⟩,⟨(R u113 Z2520 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z945,(R (R (R Z4968 u12 12) u32 32) u96 96),Z945,Z945⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z7521 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u68 Z193 68),Z3876,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R u39 Z2003 39),(R Z6600 u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7706,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z406,(R (R Z4472 u32 32) u96 96),Z406,Z406⟩,⟨Z1350,(R (R Z5458 u32 32) u96 96),Z1350,Z1350⟩,⟨Z2203,(R Z7094 u64 64),Z2203,Z2203⟩,(R u124 Z3026 124)⟩,⟨⟨Z562,Z4792,Z562,Z562⟩,⟨(R u29 Z1505 29),(R (R Z5716 u32 32) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z988,(R (R (R Z5011 u12 12) u32 32) u96 96),Z988,Z988⟩,⟨(R u68 Z1860 68),(R Z6343 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2604 113),(R Z7545 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z268,(R (R Z4006 u32 32) u96 96),Z268,Z268⟩,⟨(R Z1196 u88 88),Z5328,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2047 56),Z6681,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2843 56),(R Z7740 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4534 u32 32) u96 96),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1386,Z5526,Z1386,Z1386⟩,⟨(R Z2240 u108 108),(R Z7192 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3089 124)⟩,⟨⟨Z696,Z4828,Z696,Z696⟩,⟨(R u29 Z1568 29),Z5768,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2459 u64 64),(R (R Z7422 u64 64) u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u68 Z1025 68),Z5075,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1948,Z6420,Z1948,Z1948⟩,⟨(R u124 Z2674 124),Z7589,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z291,(R (R Z4148 u32 32) u96 96),Z291,Z291⟩,⟨Z1254,(R (R Z5367 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z6931 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7775 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z503,Z4600,Z503,Z503⟩,⟨Z1415,Z5592,Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R Z7247 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z792,Z4870,Z792,Z792⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7459 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3830,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u24 Z1108 24),(R (R Z5116 u32 32) u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1971,(R Z6532 u64 64),Z1971,Z1971⟩,⟨Z2754,Z7625,Z2754,Z2754⟩⟩,⟨⟨Z332,Z4344,Z332,Z332⟩,⟨Z1323,Z5419,Z1323,Z1323⟩,⟨Z2161,Z7001,Z2161,Z2161⟩,⟨(R u124 Z2986 124),(R Z7811 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4739 u12 12),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1471 29),(R (R Z5654 u32 32) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z7312,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z907,(R (R (R Z4941 u12 12) u32 32) u96 96),Z907,Z907⟩,⟨Z1763,(R Z6168 u64 64),Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R (R Z7487 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z4981 u12 12),Z960,Z960⟩,⟨(R u44 Z1829 44),Z6276,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2575,Z7526,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),Z5172,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6616,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u39 Z2801 39),Z7725,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4515 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5464,Z1355,Z1355⟩,⟨Z2215,(R Z7127 u64 64),Z2215,Z2215⟩,(R u124 Z3031 124)⟩,⟨⟨(R u68 Z605 68),(R (R Z4802 u32 32) u96 96),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1509 29),(R (R Z5723 u32 32) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7386,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5019 u12 12),Z993,Z993⟩,⟨(R u109 Z1905 109),Z6360,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z7560 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z4024,Z276,Z276⟩,⟨Z1200,(R (R Z5341 u32 32) u96 96),Z1200,Z1200⟩,⟨Z2069,Z6692,Z2069,Z2069⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7745,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z488,(R (R Z4547 u32 32) u96 96),Z488,Z488⟩,⟨Z1395,(R (R Z5535 u32 32) u96 96),Z1395,Z1395⟩,⟨(R u44 Z2247 44),(R (R Z7201 u64 64) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4842,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5797,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7443 u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3765,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1035 68),Z5089,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1956,Z6440,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z7599,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z295,(R (R Z4272 u32 32) u96 96),Z295,Z295⟩,⟨(R u93 Z1286 93),Z5373,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z6944 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z7785,Z2965,Z2965⟩⟩,⟨⟨Z507,Z4620,Z507,Z507⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R Z5602 u32 32) u96 96),(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u109 Z2319 109),Z7259,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4888,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z6092,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R Z7464 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3849,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1128,Z5132,Z1128,Z1128⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨Z2777,(R Z7631 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4379 u32 32) u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1332,(R (R Z5432 u32 32) u96 96),Z1332,Z1332⟩,⟨(R Z2183 u108 108),Z7010,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,Z7833,Z2990,Z2990⟩⟩,⟨⟨Z542,(R Z4744 u12 12),Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R Z5661 u32 32) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z7324,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3259⟩,⟨⟨Z922,(R Z4946 u12 12),Z922,Z922⟩,⟨(R u39 Z1783 39),Z6192,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2528 49),Z7493,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35126 ok35126)
