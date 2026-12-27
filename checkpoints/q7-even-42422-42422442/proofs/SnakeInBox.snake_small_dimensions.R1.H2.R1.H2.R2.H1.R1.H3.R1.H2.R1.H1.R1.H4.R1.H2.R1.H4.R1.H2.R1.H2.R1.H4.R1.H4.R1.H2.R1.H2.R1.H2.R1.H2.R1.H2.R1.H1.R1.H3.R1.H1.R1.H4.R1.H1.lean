import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s38032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1062977065811017832) (lf 57349)) (node (lf 1269899) (lf 11678277678) (lf 7305658340891777351716) (lf 1269899)) (node (lf 12953559197) (lf 6346391615862070296604) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 123159664394326) (lf 15101305049) (lf 15101305049))) (node (node (lf 1122313) (lf 3342703) (lf 1153011673687425032) (lf 1122313)) (node (lf 2751782949) (lf 1135012667535679552) (lf 9002902928456405270596) (lf 2751782949)) (node (lf 40136939708425) (lf 6346436652957855711262) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 698139315498287116) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 774708756306296856) (lf 91268994875406) (lf 1171471)) (node (lf 7449468967) (lf 711647913478176784) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 7379481348182792060968) (lf 5839151123) (lf 5839151123)) (node (lf 8389566517) (lf 1130537656821645332) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190661) (lf 13087522846) (lf 1153040261929697302) (lf 99516071190661)) (node (lf 134702322458773) (lf 6346391613663047041048) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 98967723868206) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 972868789379727398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3293511) (lf 1130537662861443182) (lf 1597579)) (node (lf 855771350710796430) (lf 12080930868) (lf 8707908128071660404772) (lf 855771350710796430)) (node (lf 12953575583) (lf 9297915703657241051164) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 1008911877164236864) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3506557) (lf 9002893888271801679880) (lf 110512261111943)) (node (lf 3825541129) (lf 7516815427) (lf 9002983994349209714758) (lf 3825541129)) (node (lf 13490512009) (lf 9297933719155262193694) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1130531059214909452) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480971) (lf 963853888912908312) (lf 1153029266276384782) (lf 10671480971)) (node (lf 4362461225) (lf 7895981161854204739600) (lf 4362461225) (lf 4362461225)) (node (lf 16443449541) (lf 7896107275837910876200) (lf 16443449541) (lf 16443449541)) (node (lf 135805928259798) (lf 16845668388) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301523) (lf 1134993975838007326) (lf 129753513033766) (lf 87421443301523)) (node (lf 4362543129) (lf 6641602569237720039448) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 8265006131814288850990) (lf 1810635) (lf 1810635)) (node (lf 3293455) (lf 1044936279022436408) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 8781289765007005958152) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 12885426211) (lf 1153030367398641702) (lf 88255274414894044227608610)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1130480481410842632) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 711647910458277904) (lf 9076842994153359736840) (lf 1138699)) (node (lf 1044928033423917192) (lf 138546787516483) (lf 9003074076237361938520) (lf 1044928033423917192)) (node (lf 5167996939) (lf 10603823134) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598572) (lf 828747553117241358) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731940489) (lf 783715955829489692) (lf 101165002326036) (lf 9731940489)) (node (lf 11215908652483279650832) (lf 9297969740255699828752) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 65426780905495) (lf 9297942734051098345516) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 15838961772) (lf 2072827) (lf 2072827))) (node (node (lf 48929945346069) (lf 107213658914856) (lf 130855037943876) (lf 48929945346069)) (node (lf 516123) (lf 98966247473176) (lf 516123) (lf 516123)) (node (lf 6510321693) (lf 12080513076) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 1062957274601717828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 101164197019656) (lf 2617368583)) (node (lf 1368103) (lf 1335408) (lf 8707836081472738623544) (lf 1368103)) (node (lf 1630279) (lf 8265006121918684200988) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130512367248523272) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217805837) (lf 79169938022416) (lf 129751768203276) (lf 42334217805837)) (node (lf 59926403915789) (lf 6198808649475800924176) (lf 1153056760912593012) (lf 59926403915789)) (node (lf 1827015) (lf 1134993975838081054) (lf 1827015) (lf 1827015)) (node (lf 7584211053) (lf 698140415546802196) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004497941) (lf 107212853313564) (lf 108861718052886) (lf 29139004497941)) (node (lf 31339638464533) (lf 79172354015248) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 864785691555921964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 1044925283906158628) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119309428007063) (lf 94568939356204) (lf 129757942218856) (lf 119309428007063)) (node (lf 2056363) (lf 7896071238244798824472) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 1135006070466281524) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 1071965573368102982) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1099005862830047336) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 900827139535339566) (lf 1153012775078117412) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 7379409283991684235292) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 138553498501216) (lf 843877) (lf 843877))) (node (node (lf 40133852274697) (lf 3252619) (lf 8707610875103090622472) (lf 40133852274697)) (node (lf 3825541159) (lf 963880284506996808) (lf 8781623064364780814404) (lf 3825541159)) (node (lf 57730333745221) (lf 756691603917439006) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 738675560435449868) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81604190059559036492267526) (lf 878297595049787416) (lf 127552879132686) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 92368640737296) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 7084360464600666636328) (lf 1728659) (lf 1728659)) (node (lf 139104664576181) (lf 747682760361295894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312389) (lf 900827138461597726) (lf 108862657576996) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 711652309108768792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441666201) (lf 810743597954924590) (lf 119311441666201) (lf 119311441666201)) (node (lf 3514795) (lf 1062940781927301158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1130538762775740532) (lf 1089541)) (node (lf 8191210140077751713934) (lf 878307492533633076) (lf 1153052357497307172) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 7084324429206577840156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 109958679593032) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370117) (lf 3408255) (lf 8707754990291166740488) (lf 110511187370117)) (node (lf 101716168335525) (lf 138551552344140) (lf 9076843028238220197958) (lf 101716168335525)) (node (lf 14564270277) (lf 7379481342685233922078) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478797) (lf 1130534357749841932) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222791) (lf 89620399128600) (lf 1153030365788028942) (lf 11745222791)) (node (lf 7583834159) (lf 6641611572038928285712) (lf 7583834159) (lf 7583834159)) (node (lf 14832672917) (lf 92366493548584) (lf 14832672917) (lf 14832672917)) (node (lf 7986913369) (lf 16845832248) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 783718705078321192) (lf 107764488110136) (lf 118207768879239)) (node (lf 106115288703129) (lf 7895981166252251250712) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 900815590502498350) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 1130534360702631992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 6051198663690790535176) (lf 11074117765)) (node (lf 99517413531813) (lf 13423370312) (lf 8707908129171172032550) (lf 99517413531813)) (node (lf 1663171) (lf 810733702350274588) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 698140414741495816) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 878296495001272336) (lf 1153051256106614792) (lf 13624254603)) (node (lf 3154485291) (lf 6198790635077291409424) (lf 9076897081329353392216) (lf 3154485291)) (node (lf 59928551710733) (lf 138549069316126) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371768492) (lf 891797947900542990) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 129752305074196) (lf 5570207763)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 7896017206044386557996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436585663037532) (lf 16846323828) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31337759285257) (lf 783720904101576748) (lf 118760544075846) (lf 31337759285257)) (node (lf 1548467) (lf 8264952076524132401176) (lf 1548467) (lf 1548467)) (node (lf 1843421) (lf 8265006135112823734324) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 1098986071620747332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 127552476479496) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 900825483422752832) (lf 9003056044246666379320) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 900805694897848348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1130531058946473992) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 6789140486433576091660) (lf 95117487743115)) (node (lf 130303739125901) (lf 7084252365015470014480) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958031) (lf 1134993975838375966) (lf 1958031) (lf 1958031)) (node (lf 1990771) (lf 738675560972320788) (lf 1990771) (lf 1990771))) (node (node (lf 10182836929063844724740) (lf 85769423708188) (lf 130851950936086) (lf 10182836929063844724740)) (node (lf 93089501971846011145191444) (lf 5829873772398985314328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 9298023798844391161900) (lf 1777753) (lf 1777753)) (node (lf 17249042624) (lf 1071946881670430756) (lf 17249042624) (lf 17249042624))) (node (node (lf 119309428007049) (lf 1008900885470511148) (lf 17181769832) (lf 119309428007049)) (node (lf 4362575925) (lf 900803493458673688) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 123158187999296) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 1107994370387132486) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 140753058881640) (lf 1335429)) (node (lf 990878240020267148) (lf 963877534318641198) (lf 1153029267752779812) (lf 990878240020267148)) (node (lf 1564735) (lf 6346436651858344083484) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 9298059838636526469184) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 7969822176946659196936) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 1135017065582231619) (lf 9076843027138708570180) (lf 57728185999399)) (node (lf 12101460469257547055112) (lf 6420241643651337650206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108541542568) (lf 828747552983023628) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956875) (lf 10201096216) (lf 135249460641806) (lf 9731956875)) (node (lf 1071952929991475342) (lf 7895963147455695224848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352197) (lf 11274911784) (lf 14564352197) (lf 14564352197)) (node (lf 1135041812513980596) (lf 1130512368188047382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 963857187447791646) (lf 134151425392676) (lf 1237015)) (node (lf 35737953542185) (lf 6420223625954293252120) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905540248) (lf 11677564974) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 1130537658029604902) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 8707493781512778776584) (lf 4630585349)) (node (lf 417827) (lf 107214463926324) (lf 7305793449980110340134) (lf 417827)) (node (lf 1153027620231151800) (lf 9297933718055750565916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1135017065582559304) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261177481) (lf 109964249595939) (lf 1153030365385375752) (lf 110512261177481)) (node (lf 128105521160359) (lf 1135024762163740739) (lf 1153052359779008582) (lf 128105521160359)) (node (lf 119310502109321) (lf 9297942726354516951070) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792429645) (lf 698139315632504846) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9346855575561) (lf 1134990677303123992) (lf 8707908115977032499214) (lf 9346855575561)) (node (lf 7583670313) (lf 783705505100316688) (lf 7583670313) (lf 7583670313)) (node (lf 1098999269854691476) (lf 9298167911833444024360) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986683961) (lf 13288128539) (lf 7986683961) (lf 7986683961))) (node (node (lf 7895918115861830975622) (lf 11275624488) (lf 129754720993336) (lf 7895918115861830975622)) (node (lf 105565532881064) (lf 95667712540696) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056403) (lf 1135002771931103278) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 140754334187576) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8781316786604770230280) (lf 13221798021)) (node (lf 125906229469349) (lf 14362001443) (lf 1153052357631524902) (lf 125906229469349)) (node (lf 55530505150469) (lf 10469605404) (lf 55530505150469) (lf 55530505150469)) (node (lf 16443547845) (lf 1130493675550572552) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 878300893047848976) (lf 1153056753664835592) (lf 1155085)) (node (lf 15772000427) (lf 83572547584016) (lf 9003074085033454960744) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 8265006123018195828766) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 1044920335231418382) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 864776894657355804) (lf 9002893894868871446548) (lf 12013707411)) (node (lf 12148170899) (lf 7379562399781945344016) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 105564659515436) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 2097403) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 810742501865848876) (lf 135253218738246) (lf 10330428896601853558792)) (node (lf 1564851) (lf 109961363914776) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 9298059832039456702516) (lf 1810589) (lf 1810589)) (node (lf 3522847) (lf 140750642962500) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 135249057988616) (lf 13355786375)) (node (lf 127005338443943) (lf 107215269232704) (lf 1153051259327840312) (lf 127005338443943)) (node (lf 118210990497927) (lf 85769423781916) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 1130534357481406472) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 1134996725959720976) (lf 1153012773467504652) (lf 95118293082253)) (node (lf 846771849111306380) (lf 6198817656675055681552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 7379472340983537303592) (lf 14966907023) (lf 14966907023)) (node (lf 16577896691) (lf 1130511268542185492) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 1135014318951071772) (lf 7305658333195195957270) (lf 99516071190675)) (node (lf 99517816152213) (lf 85772107743256) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 963864884029259820) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 1107975678689460260) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7969822186296669536392) (lf 94565516730412) (lf 17181802604) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 1134990677303197720) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 117661166649416) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 1130531064315183192) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1099008061853302892) (lf 1335431)) (node (lf 1302559) (lf 95665028358190) (lf 9076689887159191650340) (lf 1302559)) (node (lf 4228243487) (lf 7379454319987958022172) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1135012667535753280) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3391869) (lf 7969876220142187741192) (lf 92918464454791)) (node (lf 7046766629) (lf 123156241842252) (lf 1153055658179723332) (lf 7046766629)) (node (lf 128106595147973) (lf 7379472335485979164702) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108407095464) (lf 1130512367516958732) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 96217938927759) (lf 900827138058944536) (lf 7231871352502177021966) (lf 96217938927759)) (node (lf 3154485289) (lf 6641602564839673528336) (lf 3154485289) (lf 3154485289)) (node (lf 14161584277) (lf 138549740404776) (lf 14161584277) (lf 14161584277)) (node (lf 974935) (lf 1130534358420930582) (lf 974935) (lf 974935))) (node (node (lf 47830433718279) (lf 89620801781790) (lf 107763280150566) (lf 47830433718279)) (node (lf 3825639465) (lf 756688305382555672) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 138550143057966) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 1130511270958104632) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 6124958618387998687240) (lf 2483200005)) (node (lf 1466531) (lf 1008913530995081268) (lf 9076680881059448520742) (lf 1466531)) (node (lf 140750441906360) (lf 783712102170083356) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1135030259721961548) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 684626312694005776) (lf 9002983960264349253640) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 1135030262339436640) (lf 9003056061838852423768) (lf 128104447385737)) (node (lf 15638012041) (lf 8264952079822667284510) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 16845488142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1224988445433233416) (lf 878288799225069596) (lf 1153056754067488782) (lf 1224988445433233416)) (node (lf 4362412049) (lf 98965710602256) (lf 4362412049) (lf 4362412049)) (node (lf 1761367) (lf 7084333445201925619756) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 14496784472) (lf 7047159865) (lf 7047159865))) (node (node (lf 963857191810515078) (lf 92369916100648) (lf 108864805060676) (lf 963857191810515078)) (node (lf 864792845361676440) (lf 7895990173451506008088) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 9298167915131978907694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490073) (lf 972885282054144068) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 7305586267904576503816) (lf 1543577607)) (node (lf 8412526040113757855906) (lf 15033172003) (lf 7969885253729721565240) (lf 8412526040113757855906)) (node (lf 15369576645) (lf 138548935098396) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1130504670667014152) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 864780748316999696) (lf 107761535320076) (lf 42333143965709)) (node (lf 1417261) (lf 7895891089861657165840) (lf 1153056760107286632) (lf 1417261)) (node (lf 12249124504285601103884) (lf 900806794409476126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943791) (lf 1130534357884059662) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 900805692213452828) (lf 1153055654958497812) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9298023783451228373008) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 123156845821996) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 1130511269615927332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122774184073) (lf 864785697394393132) (lf 130856380121176) (lf 84122774184073)) (node (lf 1466539) (lf 10201464856) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 8265105214304626065460) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 1044943975603830854) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3162479) (lf 7969732104954111623176) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 105560632983587) (lf 7969885260326791331908) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9298122869240100470812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1130538755527983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 878287699444989976) (lf 8707836057283482812428) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 86871082516496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646737) (lf 774711502401011752) (lf 1646737) (lf 1646737)) (node (lf 16309182643) (lf 1044920335634071572) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 878297595452440606) (lf 9076626829067826954262) (lf 12147925139)) (node (lf 101716973625493) (lf 8264843990133075312664) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 963864885774172204) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 882796796832153638) (lf 3219847) (lf 3219847))) (node (node (lf 253979) (lf 1135001672419401772) (lf 17181868148) (lf 253979)) (node (lf 8389107757) (lf 1008889886931681304) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818520) (lf 14362001484) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391797) (lf 1130537661385048152) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1130533264412213352) (lf 90117)) (node (lf 1286173) (lf 13087653934) (lf 8560036937906308562980) (lf 1286173)) (node (lf 16980123837) (lf 6420178592157042720796) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 14362214486) (lf 17248821469) (lf 17248821469))) (node (node (lf 22541666164743) (lf 3457393) (lf 7231871349203642138632) (lf 22541666164743)) (node (lf 31338833174565) (lf 1135014321366990912) (lf 1153030369411907652) (lf 31338833174565)) (node (lf 57730333745223) (lf 6420223629252828135454) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 698140415009931276) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 774702703288090648) (lf 107761669537806) (lf 25840603766799)) (node (lf 7449600047) (lf 9297870661063897497616) (lf 7449600047) (lf 7449600047)) (node (lf 12470512451469747699730) (lf 7895990182247599030312) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852564533) (lf 1130538756333289492) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876933) (lf 864780749256523806) (lf 91270471270436) (lf 10268876933)) (node (lf 6936804533563976614036) (lf 6420178589958019465240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 7084360467899201519662) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 1130522264866586662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1130538762373087342) (lf 1335443)) (node (lf 999886538786652302) (lf 13087703092) (lf 9076843009546522525732) (lf 999886538786652302)) (node (lf 12819226783) (lf 6420241642551826022428) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 9298167925027583557696) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3539325) (lf 1153029265873731592) (lf 84122371432581)) (node (lf 7046897705) (lf 13087146060) (lf 9076770970644182138950) (lf 7046897705)) (node (lf 128107668906183) (lf 6641611579735509680158) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1062934733606715404) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 963877532842246168) (lf 7969885230639977381902) (lf 11745222795)) (node (lf 3154452497) (lf 8264916043329066860560) (lf 3154452497) (lf 3154452497)) (node (lf 14564237461) (lf 8265042157312772997160) (lf 14564237461) (lf 14564237461)) (node (lf 16577773782) (lf 11141341222) (lf 16577773782) (lf 16577773782))) (node (node (lf 118207768879251) (lf 1135014319085289502) (lf 130853024677926) (lf 118207768879251)) (node (lf 3825541145) (lf 94568200896536) (lf 3825541145) (lf 3825541145)) (node (lf 2056413) (lf 864786793483468846) (lf 2056413) (lf 2056413)) (node (lf 3326223) (lf 1130531062167699512) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 9002650693891923230728) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 12886237248) (lf 8707836071577133973542) (lf 88255274378863047984037892)) (node (lf 680003) (lf 98966515908636) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 698136016694919176) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 878288798419763216) (lf 1153049057083326472) (lf 1006739467)) (node (lf 1044936279962468488) (lf 138551552344176) (lf 1153051261475323992) (lf 1044936279962468488)) (node (lf 1925323) (lf 117658348077086) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 1130504671069667342) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79724123619464) (lf 783712101566103580) (lf 107762072190996) (lf 79724123619464)) (node (lf 11216124835161132335144) (lf 105562780467216) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038939215151174) (lf 98967589650476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056435) (lf 15973179502) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301641) (lf 1134999476013858856) (lf 134153572876356) (lf 31337759301641)) (node (lf 417819) (lf 7084360455804573614104) (lf 417819) (lf 417819)) (node (lf 8389369933) (lf 138550545711156) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 1130533261996294212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 107761266884616) (lf 4764852231)) (node (lf 56627600613383) (lf 1597552) (lf 9002983986652628320312) (lf 56627600613383)) (node (lf 56630687899719) (lf 864776897878818844) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 972862740790706184) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 107212048007184) (lf 134149814779916) (lf 80999653353768227677749252)) (node (lf 90673421238057828838834188) (lf 6346382602065745772560) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1958087) (lf 963857189192777758) (lf 1958087) (lf 1958087)) (node (lf 7584211049) (lf 1130485979774369812) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004465157) (lf 963856087936163868) (lf 118757322850326) (lf 29139004465157)) (node (lf 64325255864357) (lf 1134986279256686608) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 7896071249239915102252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 1130531060825522212) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094446217) (lf 107213927055404) (lf 130857453863016) (lf 101715094446217)) (node (lf 2056347) (lf 8265006119719660945432) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 109964048269376) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1130537662458789992) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 95662612267043) (lf 8560118002699601379364) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 711654508132024348) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 16912449648) (lf 876645) (lf 876645))) (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 9002758780282980319240) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 1008916280780783688) (lf 9002983993249698086980) (lf 2751782921)) (node (lf 48933166948361) (lf 7895963155152276619294) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 1130493675819008012) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448974183116652550) (lf 810737553325326360) (lf 129751902421006) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7084306408210998558736) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 810740297004122152) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 882790749182656534) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147990677) (lf 89620801486878) (lf 118758262374436) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 7895918115857467949080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 9297969756748374245422) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 1071947981182058534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3457357) (lf 140754334679156) (lf 872488965)) (node (lf 303139) (lf 900827139937992756) (lf 1153055656032239652) (lf 303139)) (node (lf 141300197744825) (lf 774704902915325980) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990819) (lf 963880278936961096) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111941) (lf 3441023) (lf 8781541966586139164680) (lf 110512261111941)) (node (lf 92919941079177) (lf 117655261069379) (lf 1153049061244076102) (lf 92919941079177)) (node (lf 15638012101) (lf 783713201681711134) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930637) (lf 1098963530625744908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745353871) (lf 83570400452632) (lf 8707836058382994440206) (lf 11745353871)) (node (lf 7583686673) (lf 95667175669776) (lf 7583686673) (lf 7583686673)) (node (lf 16443285653) (lf 1134999473396219944) (lf 16443285653) (lf 16443285653)) (node (lf 7986913337) (lf 13153894427) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532435) (lf 878297596123529256) (lf 108863999754296) (lf 118208171532435)) (node (lf 101716973658265) (lf 774702706307989528) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 963865983540887598) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 1130537659237564472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 6124985639985762959368) (lf 13221601413)) (node (lf 95119098552453) (lf 622627) (lf 1153049059096592422) (lf 95119098552453)) (node (lf 1728707) (lf 9297969746852769595420) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 10402988040) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 783705504496336912) (lf 9003083039456151584776) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 6346364587667236257808) (lf 1153055659521900632) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 7379562407478526738462) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1130512367651176462) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 10940022812) (lf 134150351650836) (lf 3422740499)) (node (lf 3557187603) (lf 123154966773776) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748167) (lf 8264952087519248678956) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585662906428) (lf 16510050422) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 48929945329673) (lf 783720897659125804) (lf 127556637229126) (lf 48929945329673)) (node (lf 1548459) (lf 810731503327019032) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 864790092018352180) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 1130537660042870852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 129751499767816) (lf 9597689991)) (node (lf 10847144904496058220550) (lf 900827140743299136) (lf 9076843020541638803512) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 9298059818845317169180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1062934733338279944) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 89619862257680) (lf 7969732107153134878732) (lf 95118293049483)) (node (lf 103915460010125) (lf 702640711807500304) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681671) (lf 6420241649148895789096) (lf 16040681671) (lf 16040681671)) (node (lf 7986913395) (lf 1130494775867523092) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182836931262867980292) (lf 107212853608476) (lf 134150485868566) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 6346382606463792283672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 900814488574951468) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 1130534359360454692) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 828746454143238280) (lf 1008900880973979692) (lf 130857722298476) (lf 828746454143238280)) (node (lf 4362575917) (lf 963853888912982040) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 12885819456) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 1130538759688732742) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 140754334580840) (lf 1597573)) (node (lf 990895282651873428) (lf 1008901980485435427) (lf 7969885242734605287460) (lf 990895282651873428)) (node (lf 4362592303) (lf 6641584557038233780252) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 963875879145537600) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 8560117987306438590472) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 1135017070347386952) (lf 1153049061109858372) (lf 57727112241161)) (node (lf 12101532535098123534344) (lf 6641602572536254922782) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1049465172316979368) (lf 882790748511567884) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365063) (lf 864774695835664408) (lf 17181032462) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 756683909751963664) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449555) (lf 117659019165736) (lf 16443449555) (lf 16443449555)) (node (lf 2023543) (lf 972862741730230294) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 963877533244899358) (lf 135250937036836) (lf 17044108140563)) (node (lf 35737953542169) (lf 6641584554839210524696) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 117659421818926) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 1130538757541249062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 5460875831733246869512) (lf 1409392645)) (node (lf 1351843) (lf 963869282075697204) (lf 7969876236634862157862) (lf 1351843)) (node (lf 1153027620231151800) (lf 6641611578635998052380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 117655261069388) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261243017) (lf 13086851107) (lf 8560262102494514708488) (lf 110512261243017)) (node (lf 128104447402121) (lf 1135024766928781398) (lf 1153055658313941062) (lf 128104447402121)) (node (lf 128106595131529) (lf 98966650126366) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429613) (lf 698140415144149006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1140973581) (lf 1135014318682636312) (lf 8781695092272004923406) (lf 1140973581)) (node (lf 4362444817) (lf 7895990169053459496976) (lf 4362444817) (lf 4362444817)) (node (lf 1098997070428668052) (lf 1134999473396514856) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852597337) (lf 13288824902) (lf 7852597337) (lf 7852597337))) (node (node (lf 963857191877664914) (lf 13087604776) (lf 134152767569976) (lf 963857191877664914)) (node (lf 105565532881048) (lf 7084333434206809341976) (lf 105565532881048) (lf 105565532881048)) (node (lf 1728667) (lf 963865985285799982) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 891820488761327684) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 1153002877594271752) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 14362632278) (lf 1153055656166457382) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 117658213859356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 747682759421771784) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 9663963152) (lf 78074720927756) (lf 15944059559947)) (node (lf 11745452171) (lf 7084234350616960499728) (lf 1153051262549065832) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 864777997390446622) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960495) (lf 1130531059349127182) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 1153040261795479572) (lf 14161191059)) (node (lf 16308936883) (lf 864770298393133072) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 109962706092076) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653533) (lf 747687708499165220) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573028832560988180) (lf 810742495423397932) (lf 17181491270) (lf 10330573028832560988180)) (node (lf 1564843) (lf 10201169944) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1008905279020564532) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 140754334285892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 17180983304) (lf 10134610055)) (node (lf 127004935774343) (lf 963875879145463872) (lf 1153052358839484472) (lf 127004935774343)) (node (lf 15503909063) (lf 1134992876326453276) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 1098963530357309448) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 1134986279256612880) (lf 7305739392490930634764) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 6346391609265000529936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 774711499985092648) (lf 16040648847) (lf 16040648847)) (node (lf 16443662515) (lf 891797948303196180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 774706001822973982) (lf 7305739397988488773654) (lf 10268876947)) (node (lf 134702322573461) (lf 7084252369413516525592) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401625) (lf 1008900880974053420) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 140748495478820) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 107213927350316) (lf 135255903092846) (lf 972878684850667656)) (node (lf 4094074909) (lf 8265105198911463276568) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 123158724870216) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 1130533263338471512) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1130537662727225452) (lf 1597575)) (node (lf 10551960965571011592206) (lf 107214061568046) (lf 1153030367264423972) (lf 10551960965571011592206)) (node (lf 516143) (lf 756690504405811228) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3416479) (lf 8560172030501967134728) (lf 110510650499207)) (node (lf 31338833158153) (lf 123151745384515) (lf 8560262136579375169606) (lf 31338833158153)) (node (lf 110514274869385) (lf 774706002426953758) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 972862741059141644) (lf 1925227) (lf 1925227))) (node (node (lf 10671497359) (lf 83567984271384) (lf 7969741115451901263886) (lf 10671497359)) (node (lf 4362461229) (lf 94567664025616) (lf 4362461229) (lf 4362461229)) (node (lf 16443400341) (lf 8265006128515753967656) (lf 16443400341) (lf 16443400341)) (node (lf 135805928259798) (lf 1130537656955863062) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 86868935335966) (lf 108862791794726) (lf 47830836371475)) (node (lf 3825639449) (lf 7895963151853741735960) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955020955674) (lf 7379562416274619760686) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162383) (lf 891813891691561016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 7305550239107557474312) (lf 4630683653)) (node (lf 1351717) (lf 98966986162228) (lf 1153029267886997542) (lf 1351717)) (node (lf 1597507) (lf 7895990175650529263644) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 9298167937122211463254) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 878285499884830736) (lf 9076770936559321677832) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 1135030259721961539) (lf 9076843038133824847960) (lf 128105521160329)) (node (lf 128107668906121) (lf 810734801861902366) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 738675560569667598) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 82473304375316) (lf 79724190736521)) (node (lf 7583834153) (lf 7084360451406527102992) (lf 7583834153) (lf 7583834153)) (node (lf 65426915254343) (lf 783720898263105580) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 16846094424) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1253401) (lf 107213658619944) (lf 118760409858116) (lf 1253401)) (node (lf 516157) (lf 8264925054926368129048) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1135002771931398190) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 1130522266879852612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1153003977105915912) (lf 2617319431)) (node (lf 8412490009117514285188) (lf 15033720928) (lf 9076689898154307928120) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 7379562406379015110684) (lf 13490495621) (lf 13490495621)) (node (lf 7047274567) (lf 882790748243132424) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 864770297789153296) (lf 108861046964236) (lf 42334217707533)) (node (lf 3020201997) (lf 684626315713904656) (lf 1153052362329145452) (lf 3020201997)) (node (lf 1663175) (lf 9298059819944828796958) (lf 1663175) (lf 1663175)) (node (lf 16040911023) (lf 1098963530759962638) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1153056754470141972) (lf 1220629)) (node (lf 31339638579221) (lf 7896107262643771342864) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 11543642156) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 891802896575283236) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462613) (lf 864785690951942188) (lf 134154915053656) (lf 101715094462613)) (node (lf 1466523) (lf 138548666662936) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 963869283820683316) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 1130531063107223622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3244399) (lf 8707601867903835865096) (lf 13355901063)) (node (lf 1035920284480454790) (lf 105564055928896) (lf 8560181070686570725444) (lf 1035920284480454790)) (node (lf 1646665) (lf 1008892085954936860) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 140747891343368) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 711652308504789016) (lf 1153040261258608652) (lf 774704907479523466)) (node (lf 1062952877763625100) (lf 7084261372214724771856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843345) (lf 9297933724652820332584) (lf 1843345) (lf 1843345)) (node (lf 9224480056519836713138) (lf 1130531059751780372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 810734798842003486) (lf 1153022669743390742) (lf 86321931657349)) (node (lf 134702591025317) (lf 702645112269930520) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 1008900882047959084) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 1130511269750145062) (lf 3227907) (lf 3227907))) (node (node (lf 1286299) (lf 1135014320024813612) (lf 17181884534) (lf 1286299)) (node (lf 8389107741) (lf 9298167903037351002136) (lf 8389107741) (lf 8389107741)) (node (lf 193520556802136) (lf 15033172044) (lf 193520556802136) (lf 193520556802136)) (node (lf 3424565) (lf 1130538760896692312) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 1071984265065775208) (lf 155653)) (node (lf 10478164980977407000588) (lf 864786790262095907) (lf 8707610890496253411364) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 86871887822876) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 138552827412566) (lf 17248821465) (lf 17248821465))) (node (node (lf 40133852209157) (lf 3482023) (lf 7305658325498614562824) (lf 40133852209157)) (node (lf 22542605918217) (lf 109956263641155) (lf 8560262135479863541828) (lf 22542605918217)) (node (lf 48933166964745) (lf 7084306415907579953182) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161833) (lf 10403020812) (lf 7584161833) (lf 7584161833))) (node (node (lf 25840603750411) (lf 878296495538143256) (lf 108861181181966) (lf 25840603750411)) (node (lf 7449468943) (lf 6346436645261274316816) (lf 7449468943) (lf 7449468943)) (node (lf 1761491) (lf 8264925063722461151272) (lf 1761491) (lf 1761491)) (node (lf 13724936101522781798452) (lf 16845553686) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147957909) (lf 878307491057238046) (lf 101166076067876) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 6641539518842936737816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 810743595539005486) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 1044926383417786406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3457353) (lf 140753461534830) (lf 1597587)) (node (lf 999903581552459926) (lf 864790095440904244) (lf 1153049058962374692) (lf 999903581552459926)) (node (lf 105565935485086) (lf 6641602571436743295004) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925315) (lf 1135012667536048192) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3359103) (lf 7969885227341442498568) (lf 92918464454789)) (node (lf 7046766601) (lf 138549404860492) (lf 1153040265150922822) (lf 7046766601)) (node (lf 119310502125705) (lf 95668115193886) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 1130533258238197772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911367) (lf 1008889885857701912) (lf 8707754993589701623822) (lf 96217938911367)) (node (lf 7583686697) (lf 774698308261478416) (lf 7583686697) (lf 7583686697)) (node (lf 16443449493) (lf 900812291967615016) (lf 16443449493) (lf 16443449493)) (node (lf 135805928259798) (lf 16845684774) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301511) (lf 774711505823563816) (lf 135251071254566) (lf 87421443301511)) (node (lf 11511056563710483300376) (lf 7084324427007554584600) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810587) (lf 9298023799943902789678) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 1130533261190987832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1152999579059339272) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 12885450816) (lf 8781623047872106397734) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 7084360458003596869660) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1130481580922486792) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 878294295977984016) (lf 8781713103371979554824) (lf 9597722763)) (node (lf 1044936279962452104) (lf 5756068777307456864272) (lf 9076870059731589120088) (lf 1044936279962452104)) (node (lf 1663115) (lf 123155906297886) (lf 1663115) (lf 1663115)) (node (lf 138554371817644) (lf 882790748645785614) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1204243) (lf 878297595318222876) (lf 118757188632596) (lf 1204243)) (node (lf 11216124825265393434640) (lf 109960827043856) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 103366625961301253300994070) (lf 7084360466799689891884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056427) (lf 16846274670) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 1135014319756378152) (lf 135253084520516) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 810731500911099928) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 864790089602433076) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1071964473856475204) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 108860778528776) (lf 2617434119)) (node (lf 10846892702916925472774) (lf 16912769148) (lf 9076770962947600744504) (lf 10846892702916925472774)) (node (lf 12027736550504451858498) (lf 9298023790048298139676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 1130522262853320712) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 963849490866397200) (lf 135249326424076) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 6420169578360718196752) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630351) (lf 1008893185466564638) (lf 1630351) (lf 1630351)) (node (lf 7584194665) (lf 9932333076) (lf 7584194665) (lf 7584194665))) (node (node (lf 83417800140907063963435012) (lf 963877533110681628) (lf 127553416003606) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 1008885488885170192) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 8265006130714777223212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 1062939682415673380) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 119307280490633) (lf 963864884029186092) (lf 134155988795496) (lf 119307280490633)) (node (lf 9224227824150015983770) (lf 864774698855563288) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 12885524544) (lf 1843423) (lf 1843423)) (node (lf 3260711) (lf 1098987171132375110) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1108013062084804712) (lf 1138821)) (node (lf 103914386137229) (lf 95662612439086) (lf 8707691955289546227748) (lf 103914386137229)) (node (lf 16980091053) (lf 8264852999531353325596) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 900825483691229248) (lf 843811) (lf 843811))) (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 1153012773199069192) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 109958679560259) (lf 1153040265016705092) (lf 7046766631)) (node (lf 57729259970569) (lf 8264898036627138740254) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 747682759690207244) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365067) (lf 878300893584719896) (lf 130851414065166) (lf 87420906365067)) (node (lf 855780147877691534) (lf 7379454313390888255504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 8264952085320225423400) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1130511268676403222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 86866519416862) (lf 127554355527716) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 8264852997332330070040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272217) (lf 105564793733166) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 1130534359494672422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 140754334695542) (lf 1409359877)) (node (lf 319523) (lf 98966985867316) (lf 8560118003799113007142) (lf 319523)) (node (lf 141300197728441) (lf 7895981168451274506268) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 1008916275210747976) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001391241) (lf 3473791) (lf 9002902895471056437256) (lf 92919001391241)) (node (lf 128104447402149) (lf 117660831318102) (lf 8781713137456840015942) (lf 128104447402149)) (node (lf 13490495625) (lf 7895990176750040891422) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 1107970729880502284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 107212585173016) (lf 8781623034677966864398) (lf 6420178585566483398790)) (node (lf 4362444841) (lf 7084333429808762830864) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269854691524) (lf 963862686750916648) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986815065) (lf 13154607172) (lf 7986815065) (lf 7986815065))) (node (node (lf 118208171532423) (lf 810740302842593320) (lf 118759604551736) (lf 118208171532423)) (node (lf 106115288604825) (lf 9297933715856727310360) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 1008901980485681198) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 1130538758749208632) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 7305577260705321746440) (lf 11074183301)) (node (lf 125905692598437) (lf 1335372) (lf 8781713119864653971494) (lf 125905692598437)) (node (lf 1613893) (lf 105563585773596) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 16845438984) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 1153052355618258952) (lf 13624270987)) (node (lf 11745468587) (lf 6420151563962208682000) (lf 1153056759033544792) (lf 11745468587)) (node (lf 59929625468941) (lf 864777994974527518) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211051) (lf 972862741193359374) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570224147) (lf 10469531676) (lf 135249863294996) (lf 5570224147)) (node (lf 7717953587) (lf 9664593936) (lf 7717953587) (lf 7717953587)) (node (lf 122610110881991) (lf 810742498443296812) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585126035516) (lf 16846340214) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48932092846101) (lf 878297596391964716) (lf 129755660517446) (lf 48932092846101)) (node (lf 1548443) (lf 9297969744653746339864) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 900818886621462580) (lf 15101304989) (lf 15101304989)) (node (lf 3473695) (lf 1107993270875504708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 130851011411976) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 105564055633984) (lf 1153049060304551992) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 963856087936237596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 79172353941520) (lf 9002749775282748817420) (lf 86321394720901)) (node (lf 130304812884133) (lf 7895909104260166680592) (lf 130304812884133) (lf 130304812884133)) (node (lf 13624729743) (lf 94569274638376) (lf 13624729743) (lf 13624729743)) (node (lf 7852679251) (lf 1130504671472320532) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836931263069331460) (lf 1134996726765027356) (lf 135249997512726) (lf 10182836931263069331460)) (node (lf 101716973740197) (lf 6420169582758764707864) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 7896107278036934131756) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 1098968479434702884) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 972861642219094152) (lf 1008913530458210348) (lf 134156257230956) (lf 972861642219094152)) (node (lf 4362575901) (lf 1008889885857775640) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 138551351017536) (lf 1826975) (lf 1826975)) (node (lf 3457325) (lf 140754334302278) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1071986464089030764) (lf 1138823)) (node (lf 990895282651873420) (lf 1008901984982138926) (lf 8781541981979301953572) (lf 990895282651873420)) (node (lf 4362592287) (lf 92369446043676) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1008911876090331200) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 1153022668803866632) (lf 79791760605869320014209028)) (node (lf 3825541157) (lf 117653516156995) (lf 1153051260133146692) (lf 3825541157)) (node (lf 13490512069) (lf 94568603549726) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 1130511268005314572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387271) (lf 878307490654584856) (lf 7305649321597894688782) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 9297915697060171284496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352149) (lf 123156577386536) (lf 14564352149) (lf 14564352149)) (node (lf 974963) (lf 1044920335768289302) (lf 974963) (lf 974963))) (node (node (lf 17044108140551) (lf 1008895937332641822) (lf 17181212708) (lf 17044108140551)) (node (lf 4362543157) (lf 7084306412609045069848) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 123156980039726) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 140754334040102) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 78074452492296) (lf 2483134469)) (node (lf 1368227) (lf 963877534721294388) (lf 8707745999584586399782) (lf 1368227)) (node (lf 140750441922748) (lf 95667980976156) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 1135024762163740748) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 123158389325859) (lf 8707836055084459556872) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 123156241973344) (lf 1153056757825585222) (lf 101716168319113)) (node (lf 15638143177) (lf 7084360459103108497438) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 1130485979371716622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973577) (lf 734173611149213724) (lf 1153051256509267982) (lf 1140973577)) (node (lf 7583834157) (lf 783705507516235792) (lf 7583834157) (lf 7583834157)) (node (lf 1098999269451923604) (lf 6641611587432091074604) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7852597305) (lf 16845946950) (lf 7852597305) (lf 7852597305))) (node (node (lf 963853893275631750) (lf 900812295390167080) (lf 135252279214136) (lf 963853893275631750)) (node (lf 101716906541208) (lf 7379481339386699038744) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056395) (lf 9298122879135705120814) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 1130512371275055172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3440993) (lf 82472499068936) (lf 1105927)) (node (lf 125906229502117) (lf 14362001475) (lf 8781532985775163473976) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 123155772080156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1130494775062216712) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 10939924496) (lf 90169349013516) (lf 42333143932939)) (node (lf 15772016811) (lf 7379382255796850196496) (lf 9076897090125446414440) (lf 15772016811)) (node (lf 12249124504285601153036) (lf 9298023791147809767454) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449927727) (lf 1062934733740933134) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 864776894858919964) (lf 8707908119275567382548) (lf 12013723795)) (node (lf 16308920467) (lf 8265006115321614434320) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 11543347244) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653501) (lf 828752501791981604) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028832560988168) (lf 878300894926897196) (lf 127557845188696) (lf 10330573028832560988168)) (node (lf 1564827) (lf 117657945423896) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 98963563315252) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 972886381565771846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 6125057697579801018376) (lf 11208351879)) (node (lf 783718705347707014) (lf 963877535526600768) (lf 9076897063737167347768) (lf 783718705347707014)) (node (lf 14430036103) (lf 8265105201110486532124) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 1135014318145765392) (lf 7969822179145682452492) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 6420178585559972954128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 7895981175048344272936) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577880275) (lf 1130512368053829652) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 878296495940796446) (lf 7969822184643240591382) (lf 99516339626131)) (node (lf 103916265447589) (lf 702645109854011416) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 94565516804140) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 828753601303609382) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 1135001672419213347) (lf 17181818990) (lf 972878684850651272)) (node (lf 8389107765) (lf 963853890657894424) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 13422690376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 1071975468972752984) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 140754334613612) (lf 1204363)) (node (lf 10551960982613777399830) (lf 1135002771931029550) (lf 8560262117887677497380) (lf 10551960982613777399830)) (node (lf 516127) (lf 8264898035527627112476) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 963875880890449984) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3441021) (lf 8707745983091911983112) (lf 92919001325703)) (node (lf 57728185999397) (lf 123158389325900) (lf 8707836089169320017990) (lf 57728185999397)) (node (lf 14564270279) (lf 8264916051025648255006) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 1130522263121756172) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 83567984533528) (lf 1153012773601722382) (lf 11745239183)) (node (lf 3154485265) (lf 7084324422609508073488) (lf 3154485265) (lf 3154485265)) (node (lf 16443482329) (lf 864783494948585512) (lf 16443482329) (lf 16443482329)) (node (lf 16577872102) (lf 11006148635) (lf 16577872102) (lf 16577872102))) (node (node (lf 47830836371463) (lf 107212987826206) (lf 118758396592166) (lf 47830836371463)) (node (lf 35737953443865) (lf 8264898033328603856920) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 864786791067549742) (lf 1827037) (lf 1827037)) (node (lf 3211535) (lf 1130512370469748792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 7969633025762309292040) (lf 4630814725)) (node (lf 29140078370853) (lf 1135006073083625524) (lf 7969885243834116915238) (lf 29140078370853)) (node (lf 565315) (lf 8264925057125391384604) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1135030259722092640) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793767399558) (lf 702640711203520528) (lf 1153040260990173192) (lf 7379454317793767399558)) (node (lf 828755251310133384) (lf 1135030264486920288) (lf 1153049062452035672) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 105563719991326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 747682759824424974) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956877) (lf 774708756574732316) (lf 1153003977911222292) (lf 9731956877)) (node (lf 7583637521) (lf 810727102864588816) (lf 7583637521) (lf 7583637521)) (node (lf 48934106488855) (lf 8264925065921484406828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 15570526312) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 13745439023113) (lf 1008913530189774888) (lf 127556503011396) (lf 13745439023113)) (node (lf 499739) (lf 783709905562746904) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 105565196386356) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 1044942876092203076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 90169080578056) (lf 4764803079)) (node (lf 8412526037914533249156) (lf 15033172035) (lf 1153030368606601272) (lf 8412526037914533249156)) (node (lf 15369543813) (lf 864776895462899740) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 1130511267736879112) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 900799095143686160) (lf 118756651761676) (lf 24740957888517)) (node (lf 7315234853) (lf 9297843639466133225488) (lf 1153055660864077932) (lf 7315234853)) (node (lf 1958091) (lf 963857187447865374) (lf 1958091) (lf 1958091)) (node (lf 131407344877742) (lf 1130537656418992142) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 89620667269148) (lf 101165136543766) (lf 15944596496403)) (node (lf 64324987412517) (lf 9298059812248247402512) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 138550008840236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9335178535360133824700) (lf 1130512369127571492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094462601) (lf 900827139401121836) (lf 135254426697816) (lf 101715094462601)) (node (lf 2056371) (lf 7379562404179991855128) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 1008905280094470196) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 1062958374113345606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 8781388844198808289288) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1135012667535654947) (lf 8707755023276515573828) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 9298167905236374257692) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 140754333794312) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 878288798956634136) (lf 1153052355886694412) (lf 774704907278172292)) (node (lf 1433647) (lf 7379409277394614468624) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 95668786282536) (lf 15101141137) (lf 15101141137)) (node (lf 2007157) (lf 1130533258775068692) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 10940039198) (lf 1153030366324899862) (lf 99516339658901)) (node (lf 134702591025301) (lf 9297861658262689251352) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438467608) (lf 9298167914032467279916) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260675) (lf 891803996086911014) (lf 3260675) (lf 3260675))) (node (node (lf 1302683) (lf 810743601377476654) (lf 6789149506826970382372) (lf 1302683)) (node (lf 12953559221) (lf 1134990677303492632) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 917580) (lf 15101321433) (lf 15101321433)) (node (lf 3277113) (lf 140751985139800) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 1130534363923857512) (lf 90119)) (node (lf 10478164998020038606868) (lf 864786796906020910) (lf 9002758795676143108132) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 7084261378811794538524) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 15033303136) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 22541666230281) (lf 3277173) (lf 7969741112153366380552) (lf 22541666230281)) (node (lf 57727112241189) (lf 109964249628744) (lf 8707836088069808390212) (lf 57727112241189)) (node (lf 57729259986953) (lf 7379454321087469649950) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 16845471756) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750407) (lf 783709901133471768) (lf 118756785979406) (lf 25840603750407)) (node (lf 61026049777679) (lf 6420223621556246741008) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 783718701655769128) (lf 1990867) (lf 1990867)) (node (lf 16980549875) (lf 738675561106538518) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626117) (lf 900806791725080606) (lf 107763145932836) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 86871619387416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 7896017207143898185774) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 1130531060959739942) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 140754334629998) (lf 7158066364012550996100)) (node (lf 999903581552459918) (lf 864790088998453300) (lf 1153051257985663012) (lf 999903581552459918)) (node (lf 1581121) (lf 94568469331996) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1008916274136842312) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3383707) (lf 8560181037701221892104) (lf 92919001325701)) (node (lf 57728185999369) (lf 138546787221571) (lf 8707908146763358076998) (lf 57728185999369)) (node (lf 128106595147913) (lf 7084333437505344225310) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1071941932861472780) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 1008913529116033048) (lf 9076689875064563744782) (lf 10671480967)) (node (lf 4362461201) (lf 9297933711458680799248) (lf 4362461201) (lf 4362461201)) (node (lf 16443482309) (lf 1008898681950797864) (lf 16443482309) (lf 16443482309)) (node (lf 7986913385) (lf 12349300792) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171548823) (lf 878296496611885096) (lf 17181229094) (lf 118208171548823)) (node (lf 106115288703145) (lf 774702703892070424) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 7896107279136445759534) (lf 1827027) (lf 1827027)) (node (lf 3178773) (lf 1071957876786708536) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 81372987424776) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 13087801408) (lf 1153040263003439142) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 8264952078723155656732) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 698139315229851656) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 774708755769425936) (lf 9003074032256896827400) (lf 11476770955)) (node (lf 1400875) (lf 5829855753602429288464) (lf 1153052360986968152) (lf 1400875)) (node (lf 15772246155) (lf 10604118046) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413930598572) (lf 1130511268139532302) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 127553281785876) (lf 1543675923)) (node (lf 11216124835160998084624) (lf 9664299024) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 103367511432038939215151126) (lf 810742496027377708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 16375832692) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846103) (lf 783720896249823267) (lf 17181474884) (lf 48932092846103)) (node (lf 1564861) (lf 7896017195049270280216) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7896071253637961613364) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 1130534361507938372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 118756383326216) (lf 4764917767)) (node (lf 10847144907794660253730) (lf 16913031292) (lf 1153040264211398712) (lf 10847144907794660253730)) (node (lf 12027664485213765386246) (lf 8265042150715703230492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 1044920334828765192) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 1008885487811190800) (lf 17181016076) (lf 86321394720907)) (node (lf 130303739125925) (lf 85771570872336) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958111) (lf 9298167906335885885470) (lf 1958111) (lf 1958111)) (node (lf 1657386792662171752) (lf 10403086356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182836931263069331474) (lf 89620667564060) (lf 129752439291926) (lf 10182836931263069331474)) (node (lf 64324987297813) (lf 1134986279256981520) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 864785693971841068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 1130533259848810532) (lf 17249042656) (lf 17249042656))) (node (node (lf 119309428007061) (lf 963877534184423468) (lf 135255500439656) (lf 119309428007061)) (node (lf 1548349) (lf 9298023787849274884120) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 117660629778496) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 1130537660177088582) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1130538761970434152) (lf 1204357)) (node (lf 846763051944411276) (lf 107214061273134) (lf 1153022670682914852) (lf 846763051944411276)) (node (lf 16980091037) (lf 711654510547943452) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 900825486107148352) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 7231952413996934955016) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 109964249923656) (lf 8707908145663846449220) (lf 31338833174537)) (node (lf 57730333745161) (lf 756691606333358110) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 1130494775330652172) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 10939990040) (lf 134149948997646) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 756683907336044560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 810740299420041256) (lf 16309182611) (lf 16309182611)) (node (lf 16980549813) (lf 891797948437413910) (lf 16980549813) (lf 16980549813))) (node (node (lf 6641530511650192507012) (lf 107212987531294) (lf 129753378816036) (lf 6641530511650192507012)) (node (lf 1515577) (lf 711652311524687896) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 109962840309806) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 1098969578946330662) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 76974940848136) (lf 2483101701)) (node (lf 352291) (lf 98961147322420) (lf 1153022670817132582) (lf 352291)) (node (lf 106115624304824) (lf 774704905331245084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876069) (lf 9298167929425630068808) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3506559) (lf 9076689871766028861448) (lf 110511187435657)) (node (lf 101716168335497) (lf 1135024764781297750) (lf 1153051260267364422) (lf 101716168335497)) (node (lf 128107668906181) (lf 8264925058224903012382) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 140747891376140) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 1134996726496591896) (lf 1153040261392826382) (lf 1187857)) (node (lf 3020234769) (lf 7379481334988652527632) (lf 3020234769) (lf 3020234769)) (node (lf 990910679371776148) (lf 1008898683024703528) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986815033) (lf 16845930564) (lf 7986815033) (lf 7986815033))) (node (node (lf 711652314142883974) (lf 11274616867) (lf 127555697705016) (lf 711652314142883974)) (node (lf 864792845361676440) (lf 6641611576436974796824) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 95665028431918) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 140749837656120) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8707529810309797806088) (lf 13221666949)) (node (lf 99517145063557) (lf 622659) (lf 1153051258119880742) (lf 99517145063557)) (node (lf 42336097181701) (lf 109961632350236) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 738675560167014408) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 810737552788455440) (lf 1153055654153191432) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 6641512492847125954576) (lf 8781713156148537688168) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 7896071241543333707806) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211047) (lf 1130522263255973902) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 13087506460) (lf 17181081620) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 138548129792016) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 135804653084887) (lf 9297969755648862617644) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088509751603462204) (lf 2097307) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 48932092846089) (lf 810742494416699427) (lf 134153707094086) (lf 48932092846089)) (node (lf 2056381) (lf 105563317338136) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 900818889037381684) (lf 2072797) (lf 2072797)) (node (lf 3490079) (lf 1130538759554515012) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 134149546344456) (lf 11208302727)) (node (lf 96218610196615) (lf 105558217089088) (lf 9003074058645175894072) (lf 96218610196615)) (node (lf 14430052551) (lf 1008892084881031196) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 1071941932593037320) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 107212048302096) (lf 1153011673955860492) (lf 95117487743109)) (node (lf 130303739076749) (lf 702640714223419408) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 7084324435803647606824) (lf 16040681615) (lf 16040681615)) (node (lf 7986896979) (lf 882790749048438804) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321931657363) (lf 1134992876326379548) (lf 17181098006) (lf 86321931657363)) (node (lf 101716973740181) (lf 6641530511643681980440) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401673) (lf 900814490990870572) (lf 5973401673) (lf 5973401673)) (node (lf 17248813248) (lf 1130537657895387172) (lf 17248813248) (lf 17248813248))) (node (node (lf 972878684850667668) (lf 94568939651116) (lf 135255768875116) (lf 972878684850667668)) (node (lf 8389140541) (lf 83570400526360) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 13422395464) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 1044953871208480856) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1130534364192292972) (lf 1204359)) (node (lf 8117414155484147122316) (lf 95668451278894) (lf 9002902910864219226148) (lf 8117414155484147122316)) (node (lf 532543) (lf 7084306414808068325404) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 105560633081920) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3375485) (lf 7305793433487435923464) (lf 84122371432583)) (node (lf 2751766537) (lf 117660831105100) (lf 1153052359644790852) (lf 2751766537)) (node (lf 119310502125765) (lf 7084324430306089467934) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541313192) (lf 891797947766325260) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9731956871) (lf 900803493190197272) (lf 1153011674090078222) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6420241635954756255760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 11275206696) (lf 16443400389) (lf 16443400389)) (node (lf 974951) (lf 1130531059885998102) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 1008893184392585246) (lf 101166210285606) (lf 47830836387863)) (node (lf 31339638497305) (lf 7379454317788934766616) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 11677859886) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 882806692436803640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 6051171642093026263048) (lf 4630618117)) (node (lf 1400995) (lf 1008905279020367907) (lf 8781532975879558823974) (lf 1400995)) (node (lf 140750441922744) (lf 7084333436405832597532) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258149) (lf 123152819290188) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 734170311808974864) (lf 8781623031379431981064) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 123158389456992) (lf 8707908156658962727000) (lf 128105521160357)) (node (lf 14564270217) (lf 810734799445983262) (lf 14564270217) (lf 14564270217)) (node (lf 110016824881924623630630956) (lf 10403037198) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957193) (lf 711654507528044572) (lf 1153052356020912142) (lf 1140957193)) (node (lf 7583670289) (lf 9297942718657935556624) (lf 7583670289) (lf 7583670289)) (node (lf 1098999269854576788) (lf 95669054717996) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852466233) (lf 14496235547) (lf 7852466233) (lf 7852466233))) (node (node (lf 963857191877664902) (lf 900827139132686376) (lf 17181376568) (lf 963857191877664902)) (node (lf 105565532782744) (lf 783709903146827800) (lf 105565532782744) (lf 105565532782744)) (node (lf 1663131) (lf 1008901981559586862) (lf 1663131) (lf 1663131)) (node (lf 3473689) (lf 972885277557686299) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 6124994647185017716744) (lf 1006706695)) (node (lf 6641602578041397330052) (lf 14362894422) (lf 1153029269094957112) (lf 6641602578041397330052)) (node (lf 11953940561512599404548) (lf 10469900316) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 828747552714588168) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 9664225296) (lf 101164465455116) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 684626313297985552) (lf 1153055660595642472) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 900806791993557022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503521126143666995246) (lf 1071941932995690510) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161207443) (lf 878307490923020316) (lf 1153049057888632852) (lf 14161207443)) (node (lf 1089970077883973778) (lf 864770300809052176) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 118211661586583) (lf 117659287601196) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 882795697320525860) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573028832560971784) (lf 11544059948) (lf 129756868477016) (lf 10330573028832560971784)) (node (lf 2056383) (lf 123155503644696) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1135006070465986612) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 1130522267014070342) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 7305649318299359805448) (lf 13355835527)) (node (lf 1035923583082487970) (lf 1008911876090257472) (lf 1153056756886061112) (lf 1035923583082487970)) (node (lf 15503777927) (lf 963856089681149980) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 1107970729612066824) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 702645109250031640) (lf 8707691942095406694412) (lf 702640716170477700)) (node (lf 1062952877763674252) (lf 6641539514444890226704) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843401) (lf 8264916056523206393896) (lf 1843401) (lf 1843401)) (node (lf 16577880243) (lf 1130522263658627092) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 783715955963707422) (lf 8560117995003019984918) (lf 10537312403)) (node (lf 103916265447573) (lf 7895909108658213191704) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287234073) (lf 1135001672419475500) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 1130504672680280102) (lf 3195139) (lf 3195139))) (node (node (lf 237595) (lf 1135001675037114412) (lf 135256305746036) (lf 237595)) (node (lf 4094009373) (lf 9298122867041077215256) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818524) (lf 138551887888456) (lf 193520556818524) (lf 193520556818524)) (node (lf 3277107) (lf 1130534362850115672) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 1099009161364930670) (lf 1335435)) (node (lf 10551960982613777399822) (lf 1135014320159031342) (lf 8707836070477622345764) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 756690506821730332) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 9298122889031309770816) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3473789) (lf 8781532959386884407304) (lf 110511187370119)) (node (lf 57727112224777) (lf 10939662412) (lf 8781623065464292442182) (lf 57727112224777)) (node (lf 15638012103) (lf 774706004842872862) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 1044920335097200652) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 107212584878104) (lf 1153022669206519822) (lf 96217938911371)) (node (lf 7583686701) (lf 774698305845559312) (lf 7583686701) (lf 7583686701)) (node (lf 14832836757) (lf 900812289551695912) (lf 14832836757) (lf 14832836757)) (node (lf 16577872086) (lf 11007123492) (lf 16577872086) (lf 16577872086))) (node (node (lf 10256777027746147745798) (lf 1134996726899245086) (lf 127554489745446) (lf 10256777027746147745798)) (node (lf 4362543145) (lf 6420241640352802766872) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 7896071250339426730030) (lf 1810643) (lf 1810643)) (node (lf 3244303) (lf 1130522266074546232) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 8707502788712033533960) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1135006070465912884) (lf 8707755006783841157158) (lf 88253503491431971867082756)) (node (lf 581699) (lf 783712104586002460) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 698134917183275016) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399556) (lf 878287698908119056) (lf 8707908112678497615880) (lf 7379454317793767399556)) (node (lf 1044936279962468516) (lf 138549404860528) (lf 8781713147352444665944) (lf 1044936279962468516)) (node (lf 1663051) (lf 109961766567966) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 1130494775464869902) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956873) (lf 878296495806578716) (lf 90169885884436) (lf 9731956873)) (node (lf 7583834129) (lf 810727105280507920) (lf 7583834129) (lf 7583834129)) (node (lf 65426915254295) (lf 783720900679024684) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 16846225512) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31337759301653) (lf 92369916395560) (lf 129755526299716) (lf 31337759301653)) (node (lf 516147) (lf 9297942723055982067736) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 123157382692916) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 1130531062973005892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 91268592222216) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 15033983072) (lf 8560262128882793775160) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 7896071240443822080028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 891797947497889800) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932933) (lf 900827137522073616) (lf 127552744914956) (lf 42333143932933)) (node (lf 7315234829) (lf 5829873768000938803216) (lf 1153055660998295662) (lf 7315234829)) (node (lf 1663119) (lf 86868935409694) (lf 1663119) (lf 1663119)) (node (lf 62129856946281) (lf 1130538755930636302) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 85767007789084) (lf 107762206408726) (lf 29139004465171)) (node (lf 64324987412501) (lf 1008885487811264528) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 7379562415175108132908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652382) (lf 972867689868099620) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307280507017) (lf 94563100622883) (lf 17181638744) (lf 119307280507017)) (node (lf 1400987) (lf 864774696439644184) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 9298167918430513791028) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 1130533262130511942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 9002749773083725561864) (lf 7305658333200028598407)) (node (lf 1384489) (lf 1135012670153392192) (lf 8781541999571487998020) (lf 1384489)) (node (lf 57729259987013) (lf 1134992876326748188) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 698136016963354636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 774702701744513048) (lf 90169483231246) (lf 774704907479523460)) (node (lf 3154436111) (lf 711647911062257680) (lf 3154436111) (lf 3154436111)) (node (lf 15034024080) (lf 7084333443002902364200) (lf 15034024080) (lf 15034024080)) (node (lf 7852679221) (lf 1071941933398343700) (lf 7852679221) (lf 7852679221))) (node (node (lf 10537345173) (lf 10603749406) (lf 9076770944255903072278) (lf 10537345173)) (node (lf 134702859460773) (lf 6198817661073102192664) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272279) (lf 1135001672419770412) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 1130512369261789222) (lf 3293443) (lf 3293443))) (node (node (lf 1269907) (lf 11677319203) (lf 7231871364596804927524) (lf 1269907)) (node (lf 12953559213) (lf 6198817663272125448220) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 16912449612) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 140754334449752) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa2a29c84f0fcd51463398883289f188c36e544da76a21a2a25c30104d1512621e863d08a91596401882308d1158e2b185a70ac9511e2c19394a88b1bc4328862ca88719942a0846aa88302443c9c84f0f2550fe0ef806d017550f633c807108f150ee01f813b27fd50e63228694a75308ac9d4542d845a50b2a1bc1b50366003c08d80b6a86b1f8c3cfc8890f3d50ce2a98478a863003c00581aea85f002c0d8542d8cba0194135542b845a051c0df826b033e1f943d7c87d0f5d50a615d84bb01790e36127818d07130e341e48388a84f07e42ec841d0ec24bd410e54258bd211bc2ae535980fa4d62a11c1a70bd61582a10c17f0ba214c2a0fc4ab0c8e1a3a8a0c3ef07d20fac6a741b7836e45040e591ac836f07240e79144836706dc00b81b2a83b5074a0f918d053646baa0fc29f054e4612a0ed06920c20a7482e541ba3f246541b3914ea8330e8c1cf8bc28d93053c0c746c58d92184c36247ed910a1fb2a0bc65504bd50562e882108a3314642dc54138d3e1b72a08c6f10e21503e37886510e21089e1e683c70bce089aa06c121004d502e30894098c261b7210ac1fb042921be401886e8eeb1dd44344243845600d41708242842b174410a540783160e1aa02c0c50259500e2f485b8a8030e9c1c253ff818a03e2391c7410ed51c7e38f861d0e454ff60bb93f684fb08d433d827ca7f7107c9b353f987960f4c21a53f78ba24ba29fac2f305f60b3c07b536388464d8a9f9c1fb04294fc606280f6a7df08040fd80f6a7db08dc1678026a79f01749e753eba5e20eb40c753e9883e10ba9f3c05d005e4f3a40dc78d0eeb1dd440d8468a7cb006431653e38cd211a621f8468a593013c2985275a4ea1cd43999264a4eb49d439c92c8a7c310fc034846a910f016c03490ac8e0b18fc12387050fb221f444353df8e561ca492f53dd879a0f7c17853db846a19dc31653d9a60a1e329ebc2af0cee01bc13c53d5811e1f563ea93d3912a1e3a3f9c8890fe54f463448269260a21a23f7c8930fdd4f3e21f8469011e4f3640d88930f194f2e7a687271e914f26166830ca78f1be42dc53c58c5a1d0c37a85b8a7871d4435f53c1895e1a3a9dfc66b0d214ef61d08dea91330e846f1478391321e0c42985f4a7770fb4214488f913a1cec3c2c785111d4ee62df874888a710f42294465887e11929dbc7d3276b224c40d53b3a766467c140918ca7670a641469182a76308ac12153af80da02da289c5130b714eb6335868ea75708d433b862d003609ea9d4c3610c6e00e412240cb859a032c09640ff8e1e1d6207dc0fb001a03fa9d3c70b0e0e18b23e5c7190ebd165e1fc86b50e99136642c885b101108960fe822489a7134c2cb84d888734d443e544378466010c329837b056a097205fc439078e10da05ec0bf001602f23bcc4e50abd1dde00487790eed4e9606480f8a74717dc9d0c763273f2294428539d90aa1ed644887b4a73708d4158827aa73318dc121537f888e4dfa9cbc4e322194e562828560a727154423c45278a2e149c2dc53918ce209ea9c7c6450d214e360a781b48ffb21f43fe538b888a08cc028802690f30b3417847a9912a1ea22abc89310f1138626d84e10aae16e29c4ced91dae16e29c3d38310d54e1632a805108bd205e4278816a70722543ea53818de21c829bfc553093a11e29bec15107c91f762a887208f031e043ee40cf8402033a9a9c0d901b630ba3e3d3530f8d4dee27284e306251e2e3e885f70f1621729b6d36d0f8d4de63658312a6ef19ec13d5375846a09f29b9c155035d4dc60a781ae8f8717343e1536f8816084a9b6c8a710a14dae0c48177004d4da60b98183004d4d9e1668312842717441095365a6aa17da9b1c5ed03fa04ac1135361846a19f413e535f880210d29aec8130f3322243cc534f83f64d3a40ac169102a1eae43e87aa90eb222443a475b8e821d6a9adc89510214d6633e827a906b229c41a53578f7a214a9aad2fb10a54d4e4538896907b216c41e53518f0a20e29a3c1fb268d4d3e2008214a69b205c42787daa6970ffc99348419022225442053478ba64d1a9a4c2cd26354d1e2078214a68b1c041fa874aa6871a7c3605341859a0c3a99fc66d0d1d4cf632287110c3a1a3a99dc6110e391a6634c87330e6a46b234cd1af0e6e475234bc6970c221a6299cd1b323b61ce48f253378f12228299ac0d10d4e4c9a441c6730e391e1e3c38882a62b0fdc98a5333914a225a998c8a9265f4bec990532d87fe10ba990c3f326414cae1d6842ea5df0ea49775329846e08e41f25327859a0bda992c72b0e5246b2991c7290e4e4752990c5c70e021d2a98fd30f08514c7640387bd91361ef298dc249080a0bc23fcc89b0ff14c66224844b0b714c5e1b69312a62b171c356874ca6270b3420283e4a62307dc2e38206a61f4bec403530d880e05f4974530b8b8e1d2a984c18503e94c1e3e9930591261f7a405c78b1015217e3ba885f0c1d4c0e20f8768a603053c01352ff83fa089a97ec5050a614bee44d8898a5f3201497bc8a70f8d4bd645787cf90b61f3a452c8a711494bce06882f6a5e30e9c977c3fd085d4bb620282f28f87102c10a47898f121f0a975c40f0ba6084e0fd817f04254ba60fd8212a5cf07dc2e083ed040d4b960fc85db082a08722fdc0b303e917e62fd85930bf14b8e35283df0b71) (ReplayFast.packedGroup 6 0x186c35f5513884210d29aec639018600dc16f80e526ba114aa88c42125c5543e335950d8c861a423abc5cb0ead542e3f3826caa131ef4973550786fa14b2a82c5c90a5d2b662bc856b15b1321e9da93a8909f1a7c4274b97972e34840cb8c86aa0718d4442550185fe09a2305c2690fc64c1443d88690c161b5aa7fc2b3017553dea7b810aa7bf0bfc9ef54fd808a117aa7dc40125d153e62108220a41700eca24520386a205628fed20324160a348fe54f78f3e1deaa2ad45508d553d622f86510a6153ce2f38222a9e3030c3bb54ef8c22117aa76c071113553ae02294a89ebb3d6c7ae85b8a9d317b411154e78efe1f9aa6dd47b0c6a00eca6ac86b296b4d6c22a54a98c8e117aa50c06105fe1974134547b8c6a1a22a2fc06328854f469e893a8a8a7193422f544581ce009aa21d3a90cd20bfc9e854378bce4bfaa1ac5cd04214f7e085943504d14f4641187e904d1480e151828924054f0633b8278a73300ec22a53398f560022971c5ed25fd229e33e8478913719bc23c4889888a222244ac67b0e39224e24d94da912301cca1b470584561c12442c65d27a121f631894a890cf15eca2948658e8a4b8a34cc6992671218e02b94b490b71b84a50485980b6517a427c4452889213621f944290971c9c9ef484984564e6207fc74101fd1f2e2ee87ca908b191c9e0420783ee081a10fc1f9043d09061158240848f08ac123423f845608fa122c22b048908260fb8208841707dc105420583ee081222bc43d08ad08760fc821c843707e410d426d845a09b2132c22d04c911ae21f846a84d308b41344267845a099a236c43f08d9203624494d48fa320343e847c5901a1f123fbc85b0fed20b642d88589007216c41647b990b61ee23d1c8030f451e5640187948eff213c3bf4821909e20823d0c84f0f4120ae442882a904b221441247a5910a1e923fdc8910ff51fae44d87ea878b226c1e24829913620a2400c8a710011df643e877c869f21f41a742cb912a0b2a3cbc8950f2d1dce44987728c1f219c307484390ca183a419c8630c1d166e426859a906321242cd48019086166a3fbc84b0b351fae422859a8a0720cc281477d9062140a1e2c80107890d3e3fb834e85971fac16540098efa00223bdc77b00111dce3b980088eff1dfc004541583f65052a30c06328f550a60f49428a87b01a4a305417888e50f29f1c233282d4f5e11a93d6848718ec12153a980d24f8a14ec29d27514cb620f932ca6ff01ec9bf47c383f61f0a0acc1ff02b11bee3a186fa85af08dc16b4279846a09e213bc23504ed083e0fd820e842307ec108421783f6085a12fc23304bd0976119825c84b308cc12c425b8466096a13ac23504e91a963a286a48eb31d043ac47578e821d5a23cc44708f10d5e11c835684af08cc12b422383fa088a114c1fd045108860fe82208ebb1d043ae530b87f64c2a22fc44508bd539603c9376a94719e4a51539b80f24e6aa71c07d26c14e162229384a9c3009c30f8278a9bf14142ae54dd8342009a9e1c64b27850bee26285b885eb0bd41e582faa9b70114223865108bd536624494b6a9af030c08554d5807652da9e8c28d27a1534e25284470aa250f2a68c64d06ed533e037827b846a19dc13d54cd80de0abc9bb47e990061fa2a54c2a32951532e339871aa7a308b418086e327a1159632d8564a993196c3ba53a38bb24e8aa26d44d0d11531e2d78566a97308d433d8276a6ef08d49bb5381887e52e2294c67b270114662948518a98b08b4183826888ab10f422a5465887a18d4a3254c38262023aa60c07904f952fe32d84688c17182c34454bd805a072c04854bb8246009aa5cc53d08d5512e116944aa96f10f431a8454908f150c41cc59b1072224442354b58cba517aa59c0c90b7152c631a86590dc61a22a57c137011d52b635085b890df1e544378688a95721bc3ca54a98dca1a22a53d3d30121526e0f1949aa94b4f64045543380f650ca28ac5150b7113c627885b8a947111c03d855b08f150ae032942a9113013c22f4873912a21ca3cdc8930f3521ee444887aa9430b7c31c84cb2909527e3ef8344a93b0794a4dc0410175526636b88818fd2200c44047ff914e1ffc1e2546f8cde51baa2fc22d0516517aa4bc643012952563ca88031046119e21f8466a927079402080b6a8b301a4a2c9460a6b308d49ac539183b202ea29bc235272114ce299859f0a6d5246034946328b351643f454538cd201a421f857328c2514c235548f88d251ce085879f103d204633686908b5316bc2d4855c8fdf204444a806928e51f7e3f787dea91b19a40348564a9170f2c18654898ce20acca3ac4b328e9521e2d7855c86ef1114025845e86df0ddc1b783e4a8b7516c04854858d3a1ae2a41c6f70e39520629c871ea86719bc22384a3286551fe30f8621004d514ea298820a8df191ca375393888e19b42519392a8fb198436b547b8cc211a2a3cc05d08d1218644a88610c1d51de11a827aa8eb191c34a5473903a4f8a135c22d00b609aa04ac69f0d85024e0498001012951c618086d6a8df1264347546d887a5192a35c7bd0f9151a616a83e4a7a74f4c408546780625122a32c03108a9518e116826b8cce09aaa30c22d0cd209aa9cdc6712735517e17f8268a8bb14e4390545b8f2a5166401882327c5515e2828566a8ab4d6c40e45658aca)) (q (ReplayFast.packedGroup 6 0x14bab6fc3812d851c3616983128e131c24386862cadbb4e7c2fa56db8bd6069c11156d98bd6069c11256d78b825b1ab6ac5c12d8e4d5c2fa56d38b825b1cb68d3570bed5b3e10f936da6da17d2b66c5832d7d5b2e45292f7083a5a6410f86cb020213d2a63c5e9298e13d2b64c5050bd211bc2c094250abe509e3898191284d5b1e1fb80d704115b162078758acff174cb3f56b78ba65ada902d07b24420a4c90256c38ca6097ab5cc5d32d710c5613782bc86230c541e98310ad8305fca0a5695880e5a522cbc5bd0f06165ab32d6650e995afe0bf852ead7b202c2cd56bb8b9a4c32b5cc17d2d6f103c974568f8b965a3ab5ac41f061d5ace068820ead6316fc9a256af8a1a0562b56c41f26555aae02080b8ad531794b53c58d0c0d5a96201875aad47100410956a187fa0ea4219569f80ea09d2b4ec7010e755a6e3689699883a17843b15697898a033ab4ac17d041d5a4e327825aac7f056cb1f5691883e4bbab47c7650eb5513e30e944ead1b170c3a6568b86fa1c42b44c26f07695a1e2929636ad0b1bdcaf0537982024de2b06c5c92c195a0e9d28514ad030964329864f0eb959fe207875aacfb170c2cb567b877e0daa088c4c5022159e620b96578bba595ab3bc7192ceb105c3b05673859a59c608e830c8a8f20f42a3566f84920d441c15651881603c4107816f02f6025c05693ed2ca159a60779668acdb19c4347566b8da21d8ab34c0e9004d044608880ceaccf092415e56658fee2282b31c5cb0eb1598640184ceacbf17343e192e9008e03ac0b78026913b0fd444e565d8ca2117ab2dc67704ed59662e692e8acab102cb2a56578e321d82b2ac5cd2bf95946078820f05ee0bc40bd9650aca70bdc17896518c9e097244ec36b0ff622743a5564f875a02740f9564d87f6171c353874cac970924b2396498ea20bcab23c249070959161ff9614ac8714142af564181e24d1ab1fc6fd070d58f6078820eac77178c2c38606ac7301d401346238c2a188ab1bc5e50c0d581615a9604ac6b04749fd563388065852b08c4232c2158c62b585f8ac5f10743b092f5043d58b60b08206ac57065c7015629a5f64d12b13c3d905e558963658d9702024feab11c42f2c430f4c179561f8b321352b0ec18b25d1586e999874aac331cecb0bc7851155585620f8434ac271734a7d560d8bc65832b03d60709a1584608c9436ac1f0eb405f560d8afe181ab05c119062558263388276ac0f20ac3e05605808602ea41ec83d115d200e40188a0ac07194c12c5601913a1e1439f55ff913e20ac26a55fd81e24fca3d9c7bd0f6557ee32695f985e257de16886beabeb14c429695f3809e514a311c6230d7d45c63248258a0b317349a750578b9a4fca3e6c7a50f99019e8b8905900d2019c82b5059a2e242140329058a2e3016402d805d22e14f3602d84850cd202449e6846aabe31904ab455ef8c9257b6021825aa9db129ca7655eb80ae04d404555e98392559c3ea8092abcf191c444530180e64c02af2c66904d1578eab4813727a957860a88356abbf01d4a8d55dd805e04dc9ea95b6abb704dc04955d98cd6192434954a78062073ca539448abaf192434855d58caa12a41bb53c180ea4f02ae9c78d260a218aae1c02d2b8557461b0823eab9f0a5c31f8367011657363ea8244ab270134ac955258c825492ae5c5eb25fd5726005825cab8f191415893beab8b11ec34755c389161152ae0c6f306ad56fe03c9476ab7b0134329838104b956ee31a94b4ab7304d49e755b78c6e55a2adac3570c2a0972ad9c807085156c632d8487005e56be31b95a2ab5b00ac9e755ab80620242ad4c6370cb21b8caa79568a98700ac02b94c2ab4f0aa49ac55a58aa6125c45355a390de023aad0c4db0a9b15342a585b8aa7f54fc122559f860e548aacec49506ed566e32384ab06ed566601893ceab2f1354418c82b1061565631f95688a6f0ab429b55778c8e55da278c4ed09e1512e331944aab270adc324959186f20972ac7c66310b1562e1b1958aab1b1914347558b8c7e0912ac4c81b0121561e0a78224ab0b198c134558382d256063d587e48d2b191c2578694aaff023c9ec8268aafb52d4048557b896a1a5a251c66f09461a52a5ad4b50f1d55e63388694aaef126422f55758cfa09e2ab9c05728c24f34046557180de02eaab7c1df275d55b626f9402a89b5134234556b80c2558aab4c03505b64ec2ab3c03b06c20912ab2c53908d9558e061813327bd5586329825caabf184412d555d880a4c9aaadc18525f955660d18158aaaf0a3417f8d00aaab01b40ee80baaaa701bc29b55518c92096a3f7c63d00761fbaaa7d38310d61a22a01c5052805553601e864108aa0d84aa5c8190f020912aa4c03d0c8252d2aa3c0690cd2512aaa2cc870fa5550e14c84892a7955062848158aa7f1f643d58168aa7b19049d8934d08a92d6e32a825c95fb2d6c56a819715f954ee1ff842f2a730f4c17b5537808a12b405c55358caa096aa99c06d03ba02d2a98c04304ad54be2f4855caa5b4e0c12247ef8fde1152a95c5ed044954a6a6a947aaa4f0b64a1d5525807a1152a91c65d052609a2a90c5ef0edd547e02d829329795476334806906024f42a8dc30b2a3319dc9ba53c186164f0228ac51f0a294e060339380aa2f17d43f58852a8e7018ca30830528e51a6e34d86d6aa2b) (q (ReplayFast.packedGroup 6 0x4c1e683db009e191c74083830c5a0d8437489d31a6a1b5442f4fdd8cb21a2424394e31d2d3f061e683df05ee33e2507ca0f1d0935d610081fd2e21283e24c8045079a0f7c17b89e11e861b84b81820103fa283c6ba82430fae21d43f9885b1eca5c447624f65860a04cc1a24d75808a08040fe8f57099634ec6798305014a04b475d4a0f808a1b845078f651ead283e13f804505320a046ba84cb1f7a283c7bc4d758dc235d27c4c15d0efd3a8e265845693c327847a14a0f8ce209e24f0c20103fe4e2c24c8043079a0f7c17b869d0dc2283c7518e3f13c23a3413c86570ce23a7c15296fe93c30a2c4f04ea38dc20b7c7518f65899635d2751c2df0dc2396c7518f7904f219c47de82a519f13a8e180828b19d5283e370804d008608040ff938b005209fc50782df1d46396c77781371eca3de4180866300b60d143ef82689ecb09fc10081ff27160aa41568f971f7a072432c8ed510fa52acaed4ed5890e538c7d94ea3899618e442d8e6b90ee205c22b4a0f84fe1b8434e80431c7e278474682ad1d3e1964b7f49e18602198c02d949904d112661e683df05ee07fc1ea820109322784119823b27165c640138ed5141e0b7cb838ea71d1a0c3c37083011435283e22383df03f60f5475190151f823f74735830f1f120c0450780e1128939ae330803704fe0aac1568e6b200204dc240805d011e1b8ca55947a9dab3d041e683df05ee08040ff89e10466009c11d849907aa5c1c187971d2e11278624c83cd07be0bdc0ff83d504025c0c4f08ed506260c3c11a80271eca5c2c75386e113e55c2e22284cb1e593d96b8181fb127e3a8c7b280d901be2324b869001027e5c2c14b8e6a9dab5c0c0ff820103fa5c14b84971d202a3d941808305006a3e2476a8235025a009c097861f2e1a09e4800827f2e155c76b8289e109965c742db81ff0b5a0804aa88235004e111c27a571d83fe08040fe812d09f25c7c013861913de117cb8e571f888a27ccb8ec6e11f895c26b8281ff04023a8c75386e106023a3411a89f3004d5c0eb8497031d455c2616d82df1ec95546aa8830505fe3e2aaa8c5b70b5a16942d98ebd28870c049c44499879a0f7c17b81ff07aa0804b84849909d20c34aa8971d04664e2cb8c8027088e5c7c7468e7f1d263a5c030944308fe120474f82b91c7d5c7e16f97212e095c761ea83cd07be0bdcb8484e9061a12640ff82012e3e0b7cb8e9705004e1114b90c9e109963de417f8ec4ae3f3a3473f8e8905fe0b74b82571d87aa0f341ef82f72e1213a418684992e3a07ec16f893d0c32278426580d9118e13e422f89ef0dca3ef2b8ec2df2e0a188430c89ef0656231cb8dc4f90d1d5546b8481ff0402554416f9705064a27cc4f78026ae3307fc1009718aaa309fc7468281051a3a24aa88e9eae33096c1198617004d5c5e20a842893c307fc10089e113c6009ab8ad71505020a5c72957159ea60a2c7275019a0320a641468f52a0333d841408f8489330f341ef82f72e1207fc1008ea31f12406401382330c323d9416d8281134a5c547e084991fba19a475182331eca0b6c4d281fb127a00d430c89e108be036423d88c7279e02c4735449988be126c24c82c0ae2b3e241198f6505023a8caf887d3260a5c542718fdcae2b19a40349714a0330f341ef82f72e123e247518445088e3f047ee80370cd201a480c8f6505b6190414093b10fa64c14b8ad50109d23b5280ccf89088e3f7433484451f8200dc30b825b04be09fc80c9001057239ac09b8481279d406613f8f89088e3f740348669088a3f0423f90192e2a2084234571580d219a410081fd0fce52841348ed505fa5c4609f812ca03311147e084471fba11fc340827f1f1201a401b8e6b058604dc1bd808f20321e3c9ad9448ae1307fc1008235004e111422386172e123a8c7e08fdd006e5c447b2825b04fe0aac1568e6b200204dc24697138cb64f3ab88c4451f8200dc30b867703f60b6c4f1893f01b25c34800970b04fe0a5c34984b91cd55c2e2228fc10c820b6c01b84471fba269c1598e6b09025c2ab86c8c9088e3f742228fc108fe0a6442489dd134e1f6c05887931cd601740475709888a111cb8382dd0c76278cb848e931d2e00f4b868e9f0dca196c23f82992e1f553c424570d8b4a111416e89e32e123a4c01e84471d2e18ec30b8677079a27cc35589fb0eba571c9df958d1d2209fc159847b096a4ec471f8e9b0fb601740e79440ae130b7431d8617088e111433b83cd0b4a00d42658fb32e123ef44f986ab13f61d749df958d04fe0acc23d8e5b2e170174af1570985ba5c22b83c617088e1114b8382df13c6132c7ab825b055a3ef4b84c6e513e55c1e7498e971d1218e412d827f05560ab471f8e9f00621234372865b2a515c160ff8201139a2724013570385ba3a22b80c23503fe0804b80827f054a38fc02180270c2e096ab80c20103fe4e2c7498659046a5bfc01384470c2e3a5c12d847f055651e471f56ff840207fc9c58e930086013471f8e81091a536ab7ec0912bd6017473f96fb89ca3a5ab7cc197043503fe2e7840901fd5bde1bd8258adeb038410456f3830a0eac0f856f18c9a192c29656ef8b7e4c7c3a656ed846e08d418656eb8ba2033406285b9079e4fcab74c5c12c595b9e9a380472d6d5b960d581ad004d5b8e2ec81f70b821faab70c5050b02) (ReplayFast.packedGroup 6 0x4dc16f80290186211436a8fbd00a2013c7b08ef904560a5c12187d30fae1f6c3b987990f26038c0ae808a8dab04dc24086d4908b1b9431882a5090e196c43794c28d7300a4271813705be3f6437282a50d721f843f8834505fa13a476494a12a323df235cc6310b6e07fc2d685a50b6608049ad938304863d749c58fb30996123422944cd8fb61e4caed4007899a0a5c31d95690fb61e4c18184990052138c00395e3298601742748ec8800f0f3400382970c7655a43e993050cd60b7c1ef82f70d7212042428845283e3ee2422c66b10ea21147e4487580ba0a5c33588752af60ac44228f790cd254042748ec490eb16941e6875d04760f6c1c289df06c621d46a349df908a3e5a35cc2970c7655a43ed881700521ae44228ea31f651ae62d285b31faa122c9648fb2800f0a5c31d95690fae1e64335813705be00a432286b901ca001cae295e28d7300a435c86e98cd6507a35cc4cb0c8a18ec335868f052e11ec24f95e300ba3eca266c3030cd612640ff85a50b66080426686b90dd24e2c02686490d1e12d429748778b4a16cc29a48759a9a1aac6a746e985be00a41e683df05ee16947a9805b10ea1d747b686e90cd602046bb941f0e02014c0c68d4690eb09fc09b86450dd219aca0f868f1eae11ec31c845327a6023a374c66b0dd11ae626682df01020c0c1e683df05ee1ae4b8a88750c8a4efa43ac3cd0b4a1d7467d8cf910cb1aac67946b9860619249df44cd860613343359476899b1ae4181866b026e0b7c24c8029055a577c75d80c3099a1e3c3cb80e50dd3132ca0f8f56899b015c1508029011e1334af546b98d720ab41588f548d730c0c33595d70d711b56265935c8d733d549bb8f712af6571c7af87291ed90c0e24c801100260f341ef82f70b6e16b41ea85a507b616cc4328303061e1b5413f86b9052e0a9415088770dd23da480288751f4d21de1ed85b31d123a7c74888758c9219c49bb8b208dd316942db84990b5a16cc43283df07aa0c0c18786d504fe1ae414b82a5054221d418980290022004c1e682f7026e1ba443b84cb13c121de16f811d163d1ba63748fbd0c72216c265848110e321dc40b84528dd3198421f82df0d3a19c45078f551f2e192431c885b099618b443889df0dd2217a507c67107b616cc9cd9377141e1924590c62d2dee1bea507c5ad08c216cc2b38f571e0e3dc426585411ae121d6008801307b616cc0288a0f1ec11ae636a827f07be0f54181830f0b4a16b42db85b310ca1264008801307b61ae443a844d0fea0a647338a0f8ce2191c9bb862d0df612aca1c48758d7238fc1818f430dc21a7417e8e5b10b621c42ab947d141d1ae61ef83d506060c4c08e849900865c0c02283cd07be0bdc1ea8303061e1b547a181fb0b5a16cc35c87f51d260a6414a8fbd1f2e53349cd94291f9a3c2c7dc85610a7e30b46b880d916411ae61ef83d50606126402197030b4a16dc02086e10d3a1b5418782fd005216b42d986b91d12216c43885570dae19849bd8f5c8d731b8413f85a50b660a6414a86b909963a7c74884b90ce250e4a1485308d7318e434e8e6b0d711b56181849900521b5443a87f505ba18ec9d887d30aae3f0473780451f893f0617e83df07aa1a7437086d70cc2283c022937b1f65283e1ef83d526f6397a43ac3df05fa0f541898875141e1a743708ead1c7e216c438937b0aae51f472f4ead80863c7a507ce6f00863da243ac63900520b749d887d30fae1f6c2ab8875102e283c7518ea6941f1a7437086d710b61984b7d487fa7061fc23fac7f500a2011472747f59cb6010c7ab46d587be0f54181830f06260bf424c80290fea5c0c36a863b27621f4c3eb85570fe621fc1a286e50dc24014753867109ca3f8402e95e3090a12047fa88451f8921fe1ef83d505fa04dc753937b0d3a1b8436b86611d2d1fd61ef83d506060c3c18982fd09320f3417b81ff04024e2c3fa81371d4e3f749bd869d0dc23a5c330805d0dae11a4410887e8feb013410081ff27160bf401481fd141e3ab43708fc11fba0b7c1a287f10fea21cc3c9885b01163bbc0dd81bd200350c47854fdd9d261204b7d4fc18dc208040ff938b011e1e3c3c6879126b64ed43f9834505be3a4c74086392b86512474d8eab2e023a7c1568671096a50e2756cea71f8a0b7c2658d54941f08040ff938b00ba5bec50784e51fc1283e37082df068a1fc4439885b13c313947d946d5805216dc2d685a50b665c0c7448f69026e1b841a287f10fea21cc3c9885b1eae013c77486d5011601742728f5c8dab07fc0fe81bb037a06bc783430393c20c0c78f44cd8392073c0e18ee91ebe3c1c02794331eae12047ad4303941e2784181827f2e2a0a5c14c82790ce2399a181ca0f1c961b544f08f430d3a5c0c370863b04861f5c43a86b9099a1fcc7b28a0f026e0d1418181372e060f341ef82f7164a050c0fe8c9f09f2139427d8f331ade35ec24289d38bb65b3a36aca0f079a0f7c17b849913c23d0c37097030b4a16b42db85b310ca00a47448e3f0c760a5c9d887d3260a3f0436a8e8d00b6512a36ac69d0dc23a2431d8029052e4ec49c1886b0fb61e4c3e9822b0022004c1e683db1fba3a7c33882b11d221b54749843d13a6217c374862d0c8a3aac1c283631a99274e32f86611d5a3a5c9c984e51d3639fc0e795ea8dab3a44744822b0022)))) (q (q (ReplayFast.packedGroup 6 0x271e27487f1861a1b7224cc2ad0d2106c600383df03fe0f3410081b1093213349c582f128fd133627184cd091a121c77044cd9cbe11fc72d4499836211ec00383df079a13341788daf091e123424384991d363a247498e97005e57cc2728e810a42407c73f8eab00ae573c0dd81bd1d0512667238f4309ca0a9437189c709323d7c3f88ecc938f1b8c7ab87f11d89126637184e5054a0f341ed8e6b009e14841c584991dd23ac43f8c2db2b6e21fc7b244998dc60f7c1ea84e5062604dc01582a503f61fc416d8ebb0186015c1828c3f01c236144e381610931271e070815f141628343bb47f18dc604dc01582a50fe21e5c9c18f731d76030c02b830501c6271c4e58d3502be1dda3f8c13700561e3c3f883031eca0d1475995a52aa1391e09b802b054a16dc2d685a50b663d747d98fe11faa0b6cadb8e6b009e1b8c3eb87db1de614843f987931fca0d14181872705fa0c047878fe929823df26d7c3cd07be133417881b1000e0f6c71f8e6f1c9e1b8c16d82992b6e1f5c3f98f651c86139472f848308fe398c72d8e6b009e391c2908e7307160d9c6a644cd83620f7c0ff83d504024e2c2668e3f1cde396c371847f1cbe13947218313060a36bc13f828d2aea394a6d7c20103fe08cc223802703f6341c61f824b1a7e03846d74d6f81c22c5a266c20103fe4e2c1ef83d5054a12342438e931f8a3ecc09b865909ca0c4c76280c300ae4f7c76a8f7889331e3c04541b1899a392c1528d6f093200ac09b935d03625c4ca3241b1a6ba392c2668d6f093208040ff938b026e0a941ef83d509ca4dec0d8878d0f264c144368ff5093a541c76b88631f1619f4a3d55078dc652c46d483051d8951ee76b886326ea3e2a7facff529623ee29bfc05700b23b349bf8eb2836300acaed94c3011e06ec766805903623acaa32c02b040207fc9c582a51fc23ecca26d4b10c6a53529aece4b099a35bc24c802b040207fc9c582a526ba3b8431a84e909c63b24a5a94c2a6bb392c2668d6f093204dca324499840207fc9c58e9b1d264d7424c8ea6a6bb08040ff938b1d2600c431a82a50dc61964a58935d10d23a5c9da9478893300c424c4d6f9c9635bc371944d1d123a9c017849989c63a5ca3d8498a91f3a4ca3fc64d012951ee274901ea89b35bc3718e4b054a00ac09b951909c63d0a6b7ce4b054a1334a26802b026e51eca838d6f291e3d7a6b7c3cd07be0bc40fd849d18d235bc0708e28a8f7196c02e9393011e3d7c3c9886d0d1251ec3198f570a423db2a26c2a51d363a2431b802f26ba3a5c32d805d28994d7615284e31d4e4d7432c812f0d1252aca3f551b83623c2aa8cd7132a0f0a942db85ad0b4a16cc7ae95dd2b52016c02b8fe11efa546c76454999f664e4c7ab548f854a5774ad480571fea13cc766547fadfa023c0dd80591d0706c4741547d826e3a12a32c02b09314e4e02e95b0a6c318d4a94535d89ca12741ef83d50626407c59793612aa1407e09a81371cfd405603488849f9b030c09994729f1f018ca474f73853256da266c00707be07fc1e68201202a133471f8e5b0c9a4e2c1788e4f053256a4737869f0e6639cc73d87510d813b862718fb29db7013c36444cd854a15a400383df03fe0f3410087390e661cb47e6938b05e213347558f6d2bba56a402d8057203e3e3ca8d8eda899b08040ff938b054a14ac9ae8eaf1ee63b8426695b6a6bb1d443624ee183fe07f40dd81c5039606bc7704fcd8b4a16cc7cb8fc91fa24d747e650158ad2001c22687390e661cb49c982a520294e4e2d285b31cae39cc73d8e7726bb192c37887512d1614ba80ac72d0e6600c49c99465101e4d6c98293b510d652c4a3f947b29324054a3e805d26ba15cc048547da8fa3f92a4cc05b04d20cac047547fa72651949ad886b29621cb422685690b4a16cc32d865d0a5a4054a3ecfe91efa1bc444a5393806256ea9aec05d08d5405627184e51d4e530c76b4fdd8d3e4f6a7e0c52f03fe07ec2d285b32a0e063a0d8c1ff03fa154c0d84ea384a60bc2735c64d19e712a422f4b218ea214b24f0c05d05362782507c28f13c3073c04849df83fe0804a3f48778ad214ba3fac643096a1a3a36ac647095e55e235cc7d50115090e266824289330a94b894007800e3d02181c059037a022a003c4990daa001c2d985a5048f0114020852e800f1b5424c8303000e1ae40148e6313be138c72f887709961fd472d863b009e391c123938310d61ba473386e50532196c241868881cb030c09980e493bf126418180070d72277c265887693bf11ec3fa8e5b0c7612ac24a8e671cbe1b9414c865b2a9e090a43bc4990606001c1e683df05ee1ae416f84e91c8604cc0a18b1e8dab0f341ef82f709320c0c00386d51c95091e31d823b05be090c123827f2e2a0a641b386771cce50e473946d58d720114796804500820b7c26586d5099612dc2718d6b1de611fc77c866b2b1a21da36ac4b709c635ac36a88759e6611fc79e46d5808a010443b866b287207ec615804100860f341ed80a705762e9c1c181611a8d1ae60148e3f008a010c0208e932e063a2435c8e9f0daa21da437c5a50b6614ba36ac66b0972563235cc6390dca0a64424938310d6138c74b847f0cb61a22003ce85060612640148137000e1ae436a884509d23b42422c05d0dca18c415284870cb6568a36ac05d087e) (q (ReplayFast.packedGroup 6 0x18c41498688a957171c1fd874ca94b4be42144fd5800e002c79e848d091e121c7d98e6b1fa93ee6246848f1f71527e03e95749e2715c40cb8f12a8fb3cf41468f22a7bf0a2c1528f84a69b3dcc43fc87f06894ce6a55887c9eeb0a847ba4ead8602527ca254d75851233f243ad33902d1219e32186928c27071429e93cc8363001c7428133026e3adc0358e4a800f001c0d889a910ea184c23d84b90942219c6ba82ab1d0a3cb479e8f331e4604cc31a90151d6e13a47a14d7590ce001c0d889a910ea184c25c847b04fe3a14756813309d23ada433c007036226a443a8613016202ac1ef81ff079a0804433802704660bc4a3e88c690cf06c430984a1096e001c4d48875016602c423d827f07be0f340fd88bb117e3a147998f3910ce0bc46ba80e11191219e13f82ab10ce3c8a6bacf1f1e5a00f4320934d2be133c62178b348c27001c1e683df036233c402182f10c2602544d4887504fe0f547428f431aea0c4c18784e505665b7c7564d7580863c7c16d8d751d6e04cc18294a49d5b3cf47428f1f2b523d0a309c0070c96190c3098611079a0f7c0d88cf100860bc44d48875014a169436284ff0eb21d9474280a50082010c13f83df07aa3ab49bd956327be282aa6cd54d29b211fc2448fd4aac70104021827f07be0f5418793df855e4f7aaa6cfb31f7a120c7dc54d9ac5e3f629efcf3d1e3e3ccc7738f2d1e4e11fcaa64ead9aea2cd40998eb699e307fc1008cf11cbf185c30c802699e3001c0d889a910ea0f7c0ff83cd040233c401386251d5a0ae472f4ead840207fc67880270c4a001c3618e85040207fc6788027088e001c0d889a910ea09fc2db83df079a16b41ea82d905e20aac15a93df1d5a3ecc7bc865b00d256dc4d48f7909d2558c76253df888e3e147ec866900d24f7c27495631da14f7e22385b707be16b41ea95b69d5b111c1ef83d51d5a0c3c6ba9551141211fc7be8ec91fc2528437187df1ec93ab622383df07aa13a41868ead08fe3df4764865d2ad5406603093de9d5b0f341ea8a8f14120ca42178a6a99e3001c1ef83cd0466189c72f49a98c9a0114256845e90eb56ec0d883df079a0f5443a8233046a0bc480c89a519e20b6c4d48d7509d20c3a4d4c2351d1a0f54b768e7f05fe26a2678c1fb127608cc74480e1137121d6b7b83cd07be06c4b45804305e200a4ae395bb1d5a3a1479682db1ee61f5c3ed87f3102e536479c84b719e221d427184e51e863adc3718f64adef06c4b4580432b8e0a6478f568bab8e08040ff80272d160a344ef94771e455a2e22395bb0362001cb4589b72dbf21d4796568b8c4a185c2d285b3096e1afc5908f4eac5f11f47f755c79e7a56ee0d880070b6e0f7c2d683d50c8612e4349866b0ce219bcadbc30f1aea13d29a6d34d08a556c60219718a8f73a7c16d8f609d2751ec74955a39e3e0a54793547da8fa3a12aa7c5b70b5a16942d98e9705b63d72a94cf2306023d0aa8cced105fe3e12a83cf5305fe3aeaa52cb17014a33aaa3ec2db1e3d51ee16d8f56a8f30f7c1ea820103fa04b4279830ea8cb1ae4ae8538b87560af27fac64327593e86158950e9cef1784b174e6f8d3e190c1ef83cd1cbf0bc43614e43811e4f64a254e3f80b65294a254b5782862c1a506c1ff03f601341bc81e7031d272e1508fa0836306c479e89cb000e0f7c0ff83cd07aa08043218a0d05e208cc5ab8e3f1cde39dc7fa8e5f0d22092c15680271ca60c3c18095c51f9a28247f48e429cef08040ff938b13be092c026957b10dd2d5e73b89cb0b6e16b45ab866f09e92d5e73b83df13960f3450682f1000e190c7fa8b56a03f3a347c58f7d1f9a3af27fac23303fe0804223849f004e092c3494e77879a0f7c50682f1000e190c73b847b0d2e092c7e8c9df0d1d3d5601580311d2539de272820103fe0f341ef8a0d05e24e2c003864313963cb47998e850062017409b8e7710461e54047828b05423c8c7938ed58ce23fd273bcf4309ca3ccc33094789ce73cb42408f329caf0f341ea842e96af16dc2d684f4966b2cd47248b1d063e2d5a724c31b06522c9259acb17166a0cd45964a0d800e16945068e570b6639cc25a852c941b08040ff80070c861b0c3128627004e00a430d86c51cae28344e583df07aa1d44739847b096a127c73b8fe9061e39247fa901f1eaa5194a3e8ed51fa151967448f691eb604dc9aec661279d3f46047809300ba073c7ea4ed59d5e1e3c9c18ed51fa13d5680f8e911f363e5c7aa805d0c82578a80fc29705423d527fac2b10d213fa610081fd09f204b273bce73093e16b44e585b709e939ce0038e5b8c861b0c30d868e9caf190c361861b283d28364e58e3f000e1b1472d8a0d1cf61d4411985a50b66395c731c04d0a69395e32181ff0402009c31286c29c9319c424c4a0d9cde190c7f48ff5141a393c7f482db1c92395c73d4e498b5a16cc15893772b7e55ec73b8e490ac2398c29f8cf49caf395c3a88e730fea1cdc7314ff59c9e39bc72997150602198caf887d3260a099a7f4ce4f0cae19c43378e532e2a397c18080692be23a0e98382689397001c4e594971d053f967f2848509023ee27f2cfb309163f52770c02f00563a2276ac2972be13a0e0d88f3c9b5f0134b6f49cb8362272c79e4a0d84fe1a42505c3df07aa271a4e5c66b000e1a7c1e683df05e2193c1ea8691055a) (ReplayFast.packedGroup 6 0x535433e808f0126015c0e5937f09e652c44e5c5b70b5a16942d984e5271126be0fe8f571dde18dc7e286590d1221b43c98093060606ec800484da8923da47b88f6d0d3e1bc432593da90373d5c777864f1e4e0bbc12f83790585182e03f860b103600a4018802f005a3d040fd820101fa0bbc7ab8ee91cd63d7a40dc1fb0402206c426812f01ed213640d884d0c1a3d040fd820127de04f407e8ec905b20bbc02b8f5b011e1f54424481b9e821a7c40d80490016183416c80ef135e4e0c4248f1e935f218c40e94bf1e65218e10081fd00ba016c02b8f7d1d920c2c096481b8092011c025860d03f607f407d812f10361e3c047809300ba01640dd94311e1d206e3068f4127061dd47778f570c6e091436183670c963f223bad35b296d182e03f860b025e18340fd881b00ba196c3ba93ef01f600a402482d91ed221249db84688eeb196c30681fb0dc61dd49f780fb0052012c02482d91eae18dcb8747758cb6017430687752961206e30681fb1fc24fbcb7e80fb005201247d982d91eb652c49c388488c1701fc306860b046a206c4268fe10cb21b8ca26860d1e8207fc1008fb3088a012c013886300aa56ba426c60d2e25206e11a860d1e8207fc0fd82010052000c018802f109a1b8c4319473103601d401384450df65262431c5b703f616b42d285b304021bec7ae484d83f6080437d8f68903707ec1008ebb0df70bbc07e460b8df63d0c32e805b0c1a0c04371860a8df701fc3068f4103f608047be8f8b0dc64e4c7a982ef009203f203fc60d1e82001c0d8800b00aa1bec03f807500e6206c7ea884d10c63a347be8f090056196c047878d0f264ed443693811e1639ac7c048638c1a001c03f807510363d0437d8fd5109a218c7aa802b005a3a5c7538e81202a18cc2958eaa90c7001c02a81b10c1a023c3c693052a460c04306865d03624f3c7f0484d800e01540d88e9f1f0a40140158e42903713a403fc6fb000e01540d8860d109a01fc7ec8ec91d2e030c40d94c30f1a4c143cd94a11efa042c17e83051fc23d04327800700361a7ca2793da903711ec24693851f6501fe00380550362183403f84870cb656b432d84870c1a39fc40d89ca80ff001c02a800b036218347a08e9f1da200ac5ab808f0f1a4c1403f8f1500f23e14427c66910b101fe7a08ed11d3e001c0058b571f9a40140d886fb0102064403f8677109e0bf4a09484f9e82002c5ab80550c1a00ac047878d0f36535a426c6fb000e01540d8860d1e820f7c1ea81fd27ba3b84723808f0f1e1e349c193b5109e10fc42682fd061a0c4c03c826f10c63d8474f8ed11e2a08acaf182db01861ddc3048c81033611aa431c43f0362001c02a860d1dc2023c3c6879b276a4f7432d846b10c63aec7448f07018604240cd89af0ee5218e0d8800700aa183432d8f412bba5664a47484f9fb2553c4248f5a909b218c0d8860d1dc23d0437d8e472e26001c04082c104e601e40d880550c1a3b847a086fb1c8e023c3c693b50f1e4e0c00c8f611d3e3b4478a95f12bc63f344268fbd0c7e4014806884f2011391e9ee800700162d5c7ec8e97091a123c7d9947f1c8d2d5e243848509023fbc7358fbc941b3aeca308f6890c702040d8860d16ae4f740d8808102862c1418f8b128df70204003807d0df60b041ea807707be0c3402a800b0c1a3d042718e9310c63e147a98e8d141a3de2749c49528a5218e003805510c640147b48ea71f8a283624695dc90c73b849ee800700aa06c4a2587e70f26023c7ba830719d63a4c246947a8df7001c03b807d00f601540d880810df60b0c2718ef90c1a28344318ed71da23af4a818ec490c7272c3c68793260a21b478588632b1e4012785cf851f1652c47bc4ef9892a4e12506c60d08f64e147aa8f751df212347dc8f791e1628344318eef0fce1e4c1814ef99eaa3c547c295191f7a122c77c4f759da212347624ef9aaea3fbc3c68a0d06063be24e5d4c31d0921be9b2874c8df7001c03b807d0c1a1bec27195508df70f54003807707be01f418681b101022d5a306cf4104fe21bcad893df2b463c9c003807d07b709fc43795b12b463c9c00393df00ea56c42db85ad09ea1a7c437827f07b616cc9ef8677139656fc15282971fb23b4478a8f61087e017409a864f1e4e001c74f801b001600ac06193db04ba0de41bd8ef90df606f40a394b905fa042c3ce879f0eee207c3c8860d2dee02347de847b2709272e15289ca90df09fcabd970d0ce25c2c13f86431e4e001c005825d10de392c7ba837b2b2616cc2d285309eeb0a2c7ba570d84fe5432793c0491e4d5c2e437971504fe19c4a865709809a14ca7afcf5f0a561ccc7b655b190de392aad1cf1f053e3cf2793c64f05de096a437cf271e4601bc437827f000e56c4ad14f2790de0a2479357078ce21a427e0c13b000d21be7e081e903c626a443755b185de56c27e0cfc12e07002c01f80069cbf07fc1008e5e9f833f040a08007013601bc13f869728f93f064d4827f0b4a16cc05e84b71f815c069e994bcaa7f18fc1b3953e89470adc25156ff85160bfc0e195eb27b20992b7ec04b27dd5bee1ef83cd03f6080407b80fb00920bcab7bc48108d15a2e0fd820101f958be0a0803f0171571e0ff8201046a01f401353d58c8200f49ea93b0ab77192425155b786f214c2abad30504c9558e2f0821eaa9b))) (q (ReplayFast.packedGroup 6 0x17d2760c40b2cbd3af607896949d7721442fa4e9d8bae17042fa4e9b9d3a3a6c2dc4eb787a60f1c1794eb3880e084a43ac0c3006621d2758c5df032e0872755c5db0bee4e8c42886cb25ee4fec080821e9d4f17b474fc11b25fd3a5e2fa8e91a73e1d822a3c5950b26105c38c85470ec13a361ec83c904920bca740c30f06260314b1c4e7f880a589c1c24e738b8e0822737c78b043d391e06c820899e30124177825e972f192c7ee4b33806218d4abe865b006218d42b9945508a905460a895c0965f016ca914b11894258ba253c4a729d52bf6036814f03b206d2305c1ff0402182a506c5510e3d21363a882458c0a1d9a04dc3670489024e31a8489110901fe03f80931c9502561d682bc8127024c04a806b1f8102567a08095013633c403889a90b5b3cb479c847d1e65026e0499703012a183442683df0b5a0f542d981fd00e2026c037806d0132025c186855f1a022e5c7234093ae06024c185d3ef000d024e0499703012a18342d685b300e201bc050809f00d601b42af830b07aa0f7c18681fd160e2b245788b11032e391a049c60d012a283400381b107aa01bc1ef806b061a2cbc04980710b5a16cc036855f1e8207f45998e47161a027457e4e479e120bfc7594b3393525362597c0710b5a16cc036855f03fa2cbc5838b3315ea02747898acc812728340038f411fea01c40494a0dae064fba3fac641007a283204ac7f5012a01c4678d703109b213400346fb816e02e40f482be812b01fc72597031c8e33c404a8f4107be0f544d4884d0df6001c037806b061a39bc0358eb69cdf01bcb6f8f232aae0bfc04c8b2e9c8f025479e4cf1896e1fd25abc0691d192836a2483672a95025603f80950976392a04acf410c8659b47a08ff50c1a0f7c1ea830f012a1fd40359551141a2d5c67880990d2d33c60d883df079a2c5c58382b905e12d5e0d883cd07aa0b6434b8099057633c2506c09500161fd4426c14127dd1fd603f8e4a899b00f432093b0812b3d0473f8f410c863f42049c5b70b5a01ac27a407f9e82025404984cd00fe09a473946fb825e0c2e9f781b081273d0403f8643061619bc049430b9e6601fc37d830b005600b47408f550a463a6c77095931d2214ac39b8eaa8df70c2c0178f1f1e8202540fd82010df518261568f268617025418593ef00ba1834097808f0f1e4e0c7a093cf0c125a2c16c82ef27623c7a3f8c01b27c90c2e7a0807f000e0c2c34f866b0fe201d450547f18cd61a7c1ef83d50fe2543c1568e6e8617017430681b1011e1e349da93051e8201fc321830b0fea19c49e786090cc23a9caf1849914191fd6230901f2aa25792185c05d0362023c3c69305000e01d47a1944b1e4509e6137830c84d312aca2940958016001c0248047009600a403f860d1e820f7c1ea84cd04d219c404a830b0fea0c4c13c82b1109a01747238b5703923a5c04888630f1a4ed45064e979f8a3b1409a957296af002c003804700523bfc5ab935c9c8f3e9c7608e438cc256e2431c9af039251043ed484d9f663bcc7ad8ec91f36190409a95e88feb07ec0058007009613347a0807f04d20c2c09e80fb05b20124014860d1e3e54f4796430b8ce2002c003804b0fea3f9204ac07f04d219c4266800b000e012c7a087f51fca3d0403f82690ce2002c00394130616133432187f5012a03bc43182d91f420124023804b00521834758878f270621347778f572ba23e5a426cf4100fe09a4338800b000e504c18584cd0026190c04a80ef10c60b643658049009600a4306884d026a390a426c60d109a4f547ad484d8c1a3d0404793cf0f1e1824332935b27064ec44268f5684d309a42668f4100fe183474f800b000e012c7bc8f7d090200a47c58e470cc256e475e4269899a002c003804b00fe18347a0826100b63a5c7f28e9f1c8e5544758878d260a512c13486691fc13ac60058007008e00a40478091026a2d5c0e58ecc9d3f1a7c3358a0a9d2f09842668f411cfe01fa746c66927a139fe00585b70b5a1fd433584f51c8f0f7c1ea830f000e08040fe813d0259133603f866f099a3d024e5c6412bd126be3209566903719bc266c6430127127c347407f810218347a083df07aa01fc049847b29a23cf4243848d1f723ecc40d800b0052011c2668eef1f8a13941898ec5026a26bc71f94e31ef126be0dd81bd2a35206e223860d1e8207ec10095c727de03f47bc813d05b20bbc32e8ec51eae216401793071091182e1198049004d024e79e807f01023d043058447012600a4018802f005a571c746881a8127182c271807f0c16024c223860d1396571c025804700923f1437189af026a139476249cb80fe182c04989cb0c1a3d047468f791c8e016c76281351cfe023a746c64d2b3939feaa88e7e93973d04306800b00aa01f403b93ef025e3a4c0478f792ba63b12049c60b00fe18347a081fb0402113404989cb0016015403b84e327de03f409782d905de023c9ea95071cfd272e30584e3012618d4226860b00fe183472395511396015c73f8e89826a023a73fc78d0f264c1443695231e15272e75e89cb00b62212723c13d28f1024e305844700fe571c0238093026a391c2728eb09c8f138c30681351396196437194da9c8754f475d4b57826a3ac2049c07f0c16111cae380470c6a1834a6a80932962138c77f40938c1a182c31a94b50c6a) (q (ReplayFast.packedGroup 6 0x159aba0c2bf058a01bc9ba572b8c1a5cac3068db7066e34f2b9fc8af0f9e3ac2b9ec8a51da15cee03981aeae73108497f41d587460752b9bc6790e395cce3c488aeae570cac18e8d7aaa87550c9ae572788424bbab8fc7c52e3d5c662d885a30a5d5a7eb4f9061232e0a4c8d7460d8c1a56a4b8c531da63a10a23d9c7b303ad5c76a02800b27e14f769ee97331a350df62e996b706fa1d72b23c1a529d14eae9b18cd0a6271b6ca3b830c8c1b1014b8c860d074e10bc1d3840507a20f4cb2580be8f8f5884218460d9a2a5c64b2396ff083e0b349f786bb0d7a1a9c3a0860d26260db41a987c7277e4eac9d947c7ae32591cb7f841f059a4fbc353860d0e824c5c1d4812f061e4fecb9380750f8e5cac043833d17f14fbe3a0840527de0bcc2d2837b0eb90db6202836d2e39591e9969646ae4f0b3433897272941597e20282532cbd5c9e20293bf2a1e09541795647880a591cb62568d8cda5a3438e5719ab325c9cb8c841f1bd15cd61fd8e46ae670cf47105731a81a53a2b97c3fb26215c66b9197192e5b1d9c05f5727ae4e5c8ab95ce4d20d24c4c14c836d20b95ca638c8e00ae4f10143b38434a5eb107497a5725a11a0a34861557587f655d2b91d5991bd15c860e09052ae3f228c3a7571d85ce0f92b8cc3a72dfd5c4e112807325fd5c46202818701e6083a3e3c03f01691d263e38748ae1f39641518e68ae1b16742d084f4adff5bfc6ca570b80da06bab81c0cb280a0bdab7fc3231a295bf61ec82f0adf31dac8ef56f7807e02daaf4d5e921195bd603596eb01695bbe336871cadd7003409656c5ad8a3652b66d43100da02d2b62ce072c5a3312b5fd6bf05360a3c8c156bfa0be0a0c82e569fad3e0a441479068ad3f467c153905ead1f106cb2b568d8c2a1a42ad6c5ed044a56b497f566ba4ce46040e190bcac5b1064b16565f807e0bc20d8c07f0362596e35396faaca301cc06552f5859a0c349a081010d964bd4ab14e7f84aa39fab23c421085d533e18994cf061958fe0379476ac730b1415f806f04f958b6368946725eb4bd4b4c56279c0e1a0c6f9561d81e60bc29f1c5d127c557f6a5c965b29c609d4b4f8079298d57bea5c94e304ea01e42b155e9a1020a1c86155e587b20e2aaf1c3ef0e9557763898ed0aba7503497f55d18b9e1d72ae7c76f236d571e1e88ec8ab6317a445355af84920bd2ad6c1a128191a9616a86a4ab531dbc07f559f8b9e1024acf55a583020e0aad1c3ed1c8d567e387875c9d070194741416d809614ba0b3d3590ac500160b6800502cd566619f8e06a6f35a649bc9562ab1f069c114557da66e39caabad2fb0f7a171c739874d01a21a9caae54678bc2519aa6ec1a529b955ce03580b8aa830684aa0540d824e5032ab3c1f503de01b405c54218b061414a1055578b8e1d32aa7c419043d52ee09494baaa9b07fc1a89312aa97171c1fd9543040d535609294d4aa874cdc985553d830a0e0aa9ac39f1a29548e62a8e471bf5547e0ba8187004d546e1d08bd6aa330e247ae8532a80f101ca035507882610546575503830a0e22a80d6e5044953ae193833f1b6d536e8fa91e90dbe47c2a6cc3d907960e12a6ac11f004d530e0b8802693db2f5c7008197198927a64f489ed0c591ee63dc8808956f2ad455b862ca96f1ab46b94c6f8b86171c63746a589861a92a5ac3f90b8e4d7499b874ca9430c3ca478312a8ff4ba4a3f93f2a933104c6ca537780ea4ddaa47c07528ed51fe02380f8a8f74fcc974804727fd51e612482c0a8e70d4c1f254678206087aa2ac6150c221c8217cc2f907154fbe20293ee8deb1bd4316544d8d5647c2a20c06f04e94c5e166840500fe4c5c178541384a60bd29f7c2f327cb0db41f253e38316085a9eec339067e34ba777c5d11ddd4f6e283852ca7a3202c214539382b61bf429953898b1e5afa9c0c7bd1c8d3dd62038f74a6ff1aacb46535d8b8e5b1a93ac2cd25d9498e98a85c7266e5b1a17cc3d905f1407e12482c4a01b0b341795009852e578a75ecebd2ca1401601c95ce966711fc5994e3f851638fa800c05b2dfd3fd632e954c9fcb07ecb754fe187de5bba507c05b141d278624289e09fb30a64aee4fd5807a550a7e8c41b2cd5026e31f809a9f9b0c9c7244fc980ba5bda7e2c5052d993f062ef96f8860700b41814fbd87e658b27dcc4052c8d3ece247951e9f4f00e4ae84fa1853256a27cdc29f27253e5e02d959e9f1700f4a9e4f8580c254023bec4430ef9140e2218502869f08c41a742cb845e0b2a785c3f71e153b462f08ed09ce70fec7394b1180e22c427c0c0692bc93df624594669ef3102cafe4f758ba25872294c5550a513dc603d95a49edb0a34a504f69884250da7b0c69d0dad3d7e93a87270e5e1cb493142298bda08a2678c64f19e105461b981509ebb0144a9a4f5b88065a3a7abc5d32d893d5615c95ee9ea712cca7548a780fa229a799c05127c53c5620e92f7114a3c52791c4212db13c562f08ed1043a1c4c0c885609e2709c49a04f0f8b7a17da785c5c52de93c262f396a69e0f17041f985790bea4d5cb744effa70a53441784ef3a7e65b9c07c4eefa5d24fcc062936a9dd3062410b4ee18bc2225c97b88a5043e3b5e18296989da310743b04ecd87f6171c3de92fb040e58fc9854ec98812061438783869c8f17147234229884604ac1144ec58bb2) (ReplayFast.packedGroup 6 0xccc64057e781b230a2bf2d35b28d95f8e2df85bd19c15f562df95e2ae9b1414a0184db0abd0c66ba68318ac4f16fc2de8e18a3470c1417f91a299ff20b42fb431999fe589c18c8cee99ff34e467f832f1659491618282ff24895d36bea974ca71709249c557e18bb6087abefc5db082a39ba642cc85192e0cbc57d57dd8832274abedc98f12ea59f44d1431986320c7458556cf8bb61054b6757d98b5e13d2bebc82d0bf15d36ba68b17065a2c1abeac333064e0ce467557d387d60fbc59357d18aee12460448490af0f175c2a1574d86360c8458247218c52187c390562786460c6458e561782365b6a4f6ce0713da585cb2283251b29585e4f68e07066235624f6c9ed1a2950269df866b2811555e1fd87bd25f639ccaab80d12f0d27b64f68dbea2d33f44999937e9c7317447bc49ed817e0eb4be98e9f1c0e585c0fd8401086a58541e983d71c72174c7ab967f2c82192cba686c31b2a06cc4f6869f0da245a271cce391b2a03c436882f705e247d434f824d0d7d585e74f9617075a31546628bd707e61074bea811d2fa2107cb9f8e010bc20e3c3dd87bf25ee22941b48785043a5a6476882c703221b2c38987ff0622531c15482b108de37ccb13857b244a0d7439f57d58bc236547e888a90f7a5f4274fc5ed08423a7abe9c15116955f4662a8bd71bf617147de57cf8a0a3c52be6c7bb1f794d0e3219342af97194c3884fc58ba23f12431c03110c55f261d383568fe35e8c3f8862cadd701acb7580b6af8f193c12f57c180f24dd2b9dd7c12e755876125961caf8b174429757c381e605ec10757c1803a005c09646f5a6321bd42dc47f18fe20084096415582aa5efe37b8356af7b04a418856ff84ea510403c81eaac2f07dc0fc8c0cab33173c2965501ac2e1cf29eec5eb2a013ba62e8840b01e63ba20a8d59902a24f72accd59902a25914b7f57bb80f24dcaa95c4212a55519e20d9466ae9b192cbde559982a25d3264ed3631939054613f959902a15d062f48f14ad8b0fbc3a6470da68e5b9c77993ff0e19591e28585b8ab831744a0154ebab4a5bdaa34d40d2c8e009a9e2c67927892af625b94928e9f0fd43a741d18c22193cba04151a9d65eec6f481d12cfe3d5c20787410e8e18340a886bb2d8a192c0fd841f059a4ca455e83e50de618b41389751268105467ab967f081e174cb62841f0c1a04bc32581fb0d861a7c16a946906260544ae08217001e4ffabded40309861b0ab9fc41d2e7e595abb6c5e92ed95eee0e894eb1bd2103ca8954eb83a253ac6f48e392c8a5b12a75d4b726c653ac6d054b78802544a71cc6c523e238de71b8e391afa1abc71e4e379c6e1aaca5b4e379c6e35ea7c5c58f0bf52af655e8f8b2f7310341f2532f87e64cbabdbc2f10d3e5eb632786beaf47007c00c812caf0f1a9c17a578587f65e1237cc6f90a1a0d5aa91c1912f0d07460e88d14a66b107c1ff933483a318340e8979b1bd236fc20b83e90852201c3de9522af3736fc1ca8de8af27128405b56ed884604acb7653798e860d541f24f8b8c5200941ab4ddd803a003c07b47fb803a03da0e8d7ad2f36074462a841f0c1a36fc16683f3198a0da43dd952286d34bdc452937883a3074462a422982564fea0e8c60d1b7e0fcca91979b2f5a37741ff81fd083e0b343a083e506920ffcb5687bf0ff61ed43e0882b2f260fcc16c8dfb17ae03640b083690476403435384d304523e2c0c881d09bbb1834bd18ddf1ba60fecb9a87c511464dfc6ee57a387fe5ab4bd157b58ece5912bd9c3e92f3d5ec61c9931d1f795ebe1198235057d53aea75832b1c415eb66ca832b1c0d5eae01f80f6af53184436e532b88424caabd3c4212f4b0ffc21a57a39c122f5cbd0c5c72ef95e7e20b9794af3b20144529656af375e6c6ac4f81887e3e02bcdc3371c0d1c0e378871c83a302240e846ff8dfe1c0c30757998cde18b2bcbc5ed078e4bfaa73c68328b13e0603494e71f014cbe99788072f2b0e54214531187f64c42bc9c39b17ad5e3e327978eaf23192412e578f8086097299ac2cd266a22a43e49378af1b4c849999656af171914348861d0e215e2632482f4af0f17a4a23577daefa4c82988c7bd25f64c441b2930aa91f19c4a47533587f6171c3de92fb26694de620e9378af0b5cd499b937eaf07184438853359ce64cd43a657818f7a081a5adc05116b55dfe3228710aefb22843c48fbcae3f171c1fd971f1ce55dee17b82f32ef30124ab057778942157abbac01f002203dabb9c44b088a14b2bb8c049008e0e0ab9ed73d10095dbe2f69318aedb13d423784feaed71a8427a55a5802a002c07c424f849e5692bb3c5e1083a0872ab1c41d2ac55caebaa804307051836bb3972b074e1834ba6480389a6200cb3e551baa3637a2b95d72b2ecf1834bb35769a6e24ba2bb3cd59066637a2b95d72b2ecb0ff49f457638eda5d8636291f09c6f1ad471b575f87f64c4443a8e72aebb1b2c0808310aeb70b4cb4b5759846e08d418757578986500abaac3832e8a096aba9c271062151a63a29468aea31b6436d862cae9f4c4c03c830ca8e71d0ca39574dae9a33dc19b8d2eae9b0cbc19e8d7aa6274c4c189574ba0d2417c143905cae93141429a85310b02534241ec83d0a855d1e28685b8aba717b498c95d2a80f1c3ca034a9d95322a7401357458706194c1c357438e26))))) (q (q (q (ReplayFast.packedGroup 6 0x14e42ad846b1f393b7e13f989f260a512c9da94631dbe408c27993a91fd53b0e25282ab313e4ed476184691efd3b0e15582b51eee3b0cc4a4eeb8556111c3a287430b4616c4119989d0c5a3dec3298f9124163bac57e85530a593b0e25094a2894b1d0c2528ec3314319e4c4bc55b0e493b0e1559896894b0aac15a84a51d866254034872f1fd5625e79a80691e493b0e7ce80691eed129615582b5313e4c1425298971eda3b7c3978ec2894b0aac13f989f260a12941338f24894b0aac2528f93060213cc81144a5856a1294448c72f0e5a3e7a252c4a50aa6077c448589f90d20ad415582b904fe18cc79f589d8e8a1d0c11984450caa18b2c48c2ff09e63b4a319c7450b6a0f8c2d585a3046618cc22390290caa4f14c4850298e8a0f841eb90291f3252c47d4867526f61b72814c4470e8a16d43a183e30b56168c1199029278a18b433a989d0e5e3f3ac4ed4b10e5e408ac4dd01729623f0a814c64f0ca640a432e87351f2140a643e8735203518ce1f083d70c6640a4274830ca05362648148f9d1eee13a4a2f8ec2b133196c32e8f7ea0531d1481486730db940a639a887d0e5e47bc81487391ff6213481658979eee62563978f92b1236244c49c7390e5a3eb2c48d8911f3e3eb429087271f55624639a9027a04e623e3978ffaa04f148439790288c6718cc7ce8fe329621cd439c8fb51fce14847eb46338cb618cc7d4887d0e6a405c81087391fee213481346338cb61b8ca5886890c66623ca8e8f7ab11f5474c474fa593523e92c47cf771f221ce42908f82b11b62347658ebf202a3b62c46d3b5260a3db47c694611efd622e31a86331f95622633482811f0a4c1c266475988061d62c43c06f055e02e2c42c2dd276143ae16e90eab10718042a64b678ca24bf25b1c6ab10dd2d865b18b670d6a2d825b1c6af0d5a2d8ac40c401041d61fe335867705810dc61b895e0a3075d2c14f8293230561f645384db2805617620b85bf30b961ee36893a2b0f30fe4356886eb0ef179c210822488ab00c431c8454b0eb12dcb174165837e051c01d8164aef30decbbc539180da01049c847df8fbe0d0ac39c06b016d52be015828b295d4f8602d828b011d465e33493e090e3132c01b887110b546168c29197050a4182c14d8292ce961c62e4852cb0df176c2fb939f1da161b62008214b0d716bc2d0852cb0d30ff4c118430b0cf55cc27a4e918bb23a423e3c3ff0f8d61963578cfab0c715e42fc53dd88424f723acc7650eb14bf62e4857f25f90be6202824905f152b6b7886bf0e8a52b2a35d46b0439618620187650869617e1d4972cb0bb0fbc7628e9710a6217497d880b2bc61cac214488f911e578ac2dc82d30b56166c2c8428b0b715d42fc5859afae2022c2bc5f909b25e7ac2ac41d2cad5e561f49794b0a7175c2b585f4aeb70fcc10355c988363a5a13bc27704ea1844ae453898ba24e22599c05d1665278601789e0aeab0fb4baa554182e65502637c5bf18dd3c262e48f08813700e404d4ed58c8a3b52b74c3f32dd15d66091975a8d4b1b6435256cb87be01fc35383cd05ed3aae20e8eaa9d035d64740566587de5992b25c5e12d954e86202964a90df16fc437531d87da4c729bcc1ff26f139fe3228e7e9dc3104c770512d8bb24e842fa511ba48a446c180912cb0a30fe43a5584f8b7e17044b8584d87ee0822c25c41107c95d561fb9754afeb094cbfa5849802a002c07e54e1846a5382c23cf0b1aa14c7698e8208aab305c4aac5845914a5a3a60dc5c10b7a306ac21c521070d610608197dcb07f4cdcb3e583d8e9a22844168ec4b07710547584ecd8f7a39cc068840505ee0f6476652f39d9a39cc1ec92f2a77710549dd5839acfa2c72c1bc5e909e9553e081954e884b10941f258358bd2157abecc5a72fb160ce03d8478b06319f431654e58bb65b42869c8530bed40be8179035026e434a84cd4e50ab932166409099190a42cac04d8090a6960be3088478b05b0fdc103582b88121d72c14ccff115d3a4674885f6b04f1764b3a582599f60ccc58a582387a20f1c1c25487a90e13d260bccef2daa305ac10c01d001e03e2852c2332149607e2e9875cb03b105c9d1581b8b7e16f469557fd8e723cfabaac3fb1ad105e6007835102f25d529f1c40727c55c3e282850903712bae2e085bd15d5547eb8782a1054a3e8a94dd51f25d14a162ec85f6a4f30fb41044c8199024a14240929aa14b08dc1794c8588fe4292640c487091a49e2578cc8515e20ce4bfe4af199022bc2c0cc6a700fd605ec0b8c29064e308ac0bc333063a30dac0ac57512b5604e78598118f7a214c2fc4c198aea3062779c5d3268e0314779580f874e1daa74bc5d91d2d6036bf99716b01710649b64f8b875606147c555598a125562c03d80715e55fee11997fab0134e141c4580795be3c2c57f580581b2300210dc5db0f16086ac01cc971e16301ac00c6190c4e1b1aaf6c64f2bd955661a89558afff16fc2e085bd18e55ff6579832d19090036006800b0259144e28e8512a987011ca6157fb846a0af2bfcc7bd1e155fde02094c301755fd60c08052a05f04d4099902eadf75bec00357f387da0fac1f78c30afe301c402180b8a6db176c9b6821ca7cb036c06b8c0a86eb0dd49f257ef9aa22d0cb6a8c4cafdb0f641e5838aafd70d440b88158afd3069c2c4855e9903) (ReplayFast.packedGroup 6 0x391432e84e31ce21a74183860f0aca39e2307c22d0dd6183c3f4826c8aa3194c22685a30b62398c308847909ca194c32788991cca39d42a887271cf12266223826b07c216d41e78233162202ec06782f7004e556412b487d87023cfa33fc22d06b202ec0dd843d07c216d409f81411da63a840678061004e5fdc0a288751df50e0611986492f3109ae1c0826b05520ab411984a50ca63cfc33f8f488e473eac3998f9e87030e0479a44a58e8a1d0c223983087030e04252826b05523ad473e4381870209ac1568f3e8a530f3c1eb8605085e1c8a234d49501210e061358381313a19ec23487350e72409a234c26b0702627433d82a911223eb21c0c26b05523e9444c826b055211a41c08eb520550e0602e826b04fe21f41c085291f221e3c506d35b1e5114a659981c903863bdc77185290e5e3c0a43ec7430e825f2a234c8991f9611a40e781c9311e3eea234c8991f96121c32d805d04fe11a441188210f2a21b404895db10fa00b474a8fc31de20e04678489984d60aa433fc7351f4915963a18bd084d709ac79244a98e865cda135c56510d24c14252826b0952226413f8f1b1cea1c9c3998e791cca1d0c50688831cc2551c7384565894a09ac25488990e82159472e8f1b1cea1ccc7328e7d0c0a603c76e4565894a12a444c85651cea1ccc73287430e4e39e433f847f1cc22f4633c87dc8cff09fc3a194b1110639c22b2cf1b04d512a644c867f0952121c02d8564895319fc3f0935b113209ac2548bd11e36622c7c98fcb0e663eea794c6351f252f463a1874117a23be47f387331fad12a679484a927093e567f387271fd53ca61358f1b0cfe1f849ad889931163ca47c9c48d28d93ca67da8fcb0e4e28347e7467f80b6226413f867f08f6123424393851f6a512c2718fc69dbb3ccc218c05107c20f3c218467f84d61d0c3a08bd11e92226433f805b1dba21ac9ad988b04fe512c393946d1e513b76c45827f00b6512c7b6865d0d123b743938f2900622cbc19593e12fca1e3a794c7431f9e220c7e34edda04213a476e4f1b8e861d045e84ea98f1a4ed4a4091968cff09fc02d944b11323db4c4e867f10d221b43c994af1d5219d478d84e91d953c6e44c805b299219fa754c6551d5256746438fe28cff09fc02d944b313a1954028889904d60adc25287450e861d04794867f0ce6405c7358ff70d8e1ccca3c97cb204119fe7948f6d313a19543a287410cfe19d478d86bf23dd19fec4e8ef90cfd3ca63728ff49e371c9cc4e87430e8219fc2748edd17a30decbe54b578dc23ab244cc26b056e3cfa218d5d51cd60bda135d8951e7e559479484a5079e16ac1eb85b104661924bcc826b0cda1a2c3358b5717a2157475a84310b0622625e8ceb51be21c64816489991322f425abc2330c925e642d585b116ae3e4c7f58f1b285615727c9c4851d6a01441f083cf07ba3ffc291852104d2566c1c382f71e652d5e75a8f111fd909ae11986492f32559479487450e8662743168b571f6a00c4ae2827f0e861c747bf8feb04d61f9c5248793141e12d47eb4b579fa61204c4c8b5704fe524475a8f9496af09fc7c98b572a3a408a7e9ceb51fa55596c4a84a5046639a432497991cc2625c72a866900d209fc1f083d70cda19ac73c830f1ce2518c18087e71e2e2084ab25897af32625ac4cc7430e39625e7308e5504fe5714a2c57998e8a1d0c2239798b12b129434082c2b1231d142da83e30b56168c7e78fb52ddf111c9e255ab839e072477b54d38ce639c2a15c5210e563f9a448c727112214847d54fa59d6a3ec2122c741048a22425abc7450dba0bf45ab44538996114a7c8c48d2b553c6e1f083d7061e3dfc7f183011e2f1c646c94f119fa6120473e4a578e32295a75ac3cf07ae1d0421787688c6718cc7328fd709023eea319c6331cba12147da463388fa122c73045558e865bba252c27f0e860aac15a84a50aaa3ad478b97370c6616ac2d88f0d8abe1c7a780cf9f09063e72319c043079e0f74a698f0d0caa1484291838704be534c78685230a42626423d83e1079e1c7c29c8f011f4a1a9c3194f018e6a3e44780942b1e353c36c4c8f1108fe3c347bd8f990e6a1c7c7e585392856623e2928ef09e2362647ce8f7f1e221c7c29c942b1dea1cd42928fe69e2f155415a8f290e5e3d32775cfb10e5e40b275ac4a508f6010c75a8eeb03be154cab78f170365403e1f083d7061e3dec7e386e30602365a775c2b5094a11ec75a94a30aaa3bac75a84a508f60ad4a5198930aa93ad62528eb50aa93b0e7618f349f533cbc78cc47f1e693c5e2d583d7027e4bfa775d88f1f3d3b7e76f847f09063eea76fcfd709123ed2761c4831e753ad679a847b08fe4e14797463386ee0bda2aac2b91e7d129615c84a50c6615547ed4633894a0ae4c4f82ab190e3e1a2aac4a5057209fcc4f930505563e1c2aa8f170e8618cc76980611f0a518c32b9897201d18ce15c82ab094a09fcc4f93051f0e13cc80386630602099a2aac065287a512c7ed82653122401a252d89f260a09fc25285551eda1974a168eb5287a099c788830109e63c622aac2ab1e49129613f82ab056a18cc435935b094a195c32e8eeb3131129615a989f260a1d0c2528ec31eda3b7cc5093b504fe4c14a258fa90e861554392867327523f8a2aac5390aaa11ac39c8fd69f531d0c7d486730e4a)) (q (ReplayFast.packedGroup 6 0x3bd47f3920b101e1a4432b866b0cda19c47f18feb1efe1a74375822d10bd19fe1228f9d0d263f5c33f866d0e623faa33fc2451f3a192412e826b0e8a1d0c3a082330c5a0a844e289c10d5626ea22ac87d0003000422a84a589c63d1222ac2451e690f8e02186cb04d616d42d5986680030974353826b07c60004021807109425fc409f8317113260bc12d400187c6196412e86df0c620a4413583e107ae000472e82a50d1221a4982845511223dea22ac301165d00061f1825d0c620a441358871094a115472097791cea00049ad886b2962183c3938cf11cf10006148826b2892000444293591ca9115614882a5296221ac9ad8454894b0974148863110e20f8c340826b2a3e52c44348557094a19fc17e8301293e3a3a33fc65904ba1b7c7b044a585221a04a8f94b110d2155c1f1865904ba1b7c34e826b094a1b5c17e8301293e3952252c26b0522097436f94b100621b2c1f1886d0f2619fc589813510d2155c32c869d07c20f5c36b84e526f60c04252467f87c20f5c097813d27c2023c1898057094b527c75f43e384ba1b2c318824505223ed44388e9907c652c4435886926b6129422a8e60894b09147da825d0c620a4413584a530ea3f5c3f7880d2b7a3bd2252c06b00de62321f1c24505460a341528f9d1efe0f8c730425d848a09743fe8fde87c7533421b8f9484bb0a4413587450e8608cc223838107c63efc8018f270c9e3a84252862d006e3e1c32b8675200e0c043298e69008601c425097f10cfe0972329c28b026e016cabf43e389c609ac1f083d707c62244307c28d1e490f8e1f1824504663f0c327865331210f8e22382910e8a16d41f185ab0b4608cc43a989b2962193c25293c52052408c78d860e90eb21a4982823310ea405c32784a51f1a3db42728ed890eb21ac9ad829104d61b8c692849d0ffa09ac7f9880d0e6621d2448d37b293d1ff63a287412f59114e01b84528a531ccc2944245848a15a444882450ad21fbe2d185b10a5914a639c8faa848b09143f787fd0a521cd47cf45298ffa1fbc1228d01048a14a2680c7351f6133f602e802d039202423f7ccfd074a3d42122c7ef048933c63a188948fdf3c6c2d185b10a6a09ac1bc81e707690916122829104d61d0c7dd8ffb1e363fe43f78ef72676340a3f7c743112a1fbc7c14bd190e23a823fec7fd1e7d09166788d01048a2f42681c04d2b2134063938cfd91223fe2678c7fd1fe20e9480942459e361c4c1228eea97a31ff41d290130e4e40aa3fec7fd096a16c42d1852d112309acade971890eb3bf4ade901a8ffb09ac34b47e58602340218bc3e1079e1ff2148c47b062e0a449c286330fca0e9478847e5852211ec9c283170c661a4e7f683a58c0a0e922a8c66b0d250e963a0876685230c5c23d826b07c20f3c0218551074a5e4412b8b5b04ba193c3f28fdb1dbe0a4405e87fd82820bda148c06f1efe07a41488f9c8fcb09ac1d28b5b00865e442a8806b00de11ec6788141017a3cbc1eb83e1061a11fc23e8ed31f0e3fc417f81e910e90e9618b847b04d60f841e783a5017a050479a87e508fe3cbc7ae89a905ed10c613584311eb91f9618b855100d6006c2d587450b6a1d0c11987fd1e7d0e962a8806b0b56006c18b87450b6a1d0c11983a50fca3f6c3fec649112218b23f2c551062e01bc7bf826b05223e740f48bd085230a442b2c6831a2d0e962a8809703760d641eb806b00de09ac1f08565090611fc681838f1aea0a44a1e87e516121ff418683a5064e33f26bac3cf07ba3e0c7bd81e53085340e1e783dd17a207a40f298431f312f4618b85a30b623c0421b95b68acb154403585ab062e16d42b28f3f112319ac27a48759f0e35d47d1456587ae0f842a8806b00de0c3404b801b04d61d143a182330c5a095497783188aa3010c18b847b04d60f841e78551088a185c30f825b04ba58bc17b85651dbe1a4c7f88fdb08fa3efa2b2c47b0176187c1e783dd0aca2134a1c90131e321114797455188f609ac02180b907c216d42a8962f027e033a2a8c26b008611ec05d81bb01720c5c3a283e10b6a1d0c1e785ab07ae168c1ee85b10466009c0a28bd12c5e04fc67883592fee05640ee972b2e8a4c4c17b862d2dfe26a476f85511fae3fc474d8fbb1d9e3e7c7c1866b248a00dc0618289045a3e022a8c5511efe3a647658fb51dea08b4030843d10e9154623e8e951d8e3dec7788f990066030c11682ff05123e0218bc47b062e22442a8887d04d65fc41f083d709c604fc189949f270a403a678c26b07c20f3c12b825d0c9e0bda5e8d43f293a0562448c3170702224477c8fbe91230c5c247826b17a23d74678872f0e4e224478d84311ff133c62d584470466168c3a285b507c619549e2826b1eba10c47fd4bd18e863eec3298bd11f9d194e39787271f323c6c7e5460f8e4e40822a8c3171df2397218bc4470e8a1d0c11985510c5a11dc11987430e8a111c2a8862d0cea16ac2d185b507c64f14252887d0912123423d826b07c20f5c3078e551cf239c423984e5062e3914183828d0e32340a307c2330e861d14223862d0cea129413583e107ba16c402197f104b60b64307943f293a056401396690221183e0978ff7027e3b3c7c186e3051a01847564565a93a07a41c3455190fa1224246847b0ca6193c31a843d09ca154402a807d00e239547328e6d1cea) (q (ReplayFast.packedGroup 6 0x3dcc31ed1990556461a2a7c44503d202b48d482a3137914a601b8445088e46e40338501237a120c8dd848720c6080c3a383590a9e450c0b08529124e07a48d4454f804a004c0f2818e8a530d6430b8629088a0d9438891c281cb00dc22284472372019c28091bd090646ec243906308f6006c0098e7321b21ef43e2814110a6228ca4980b70bf24c2c8a181e90dda0d948d4403780ce140423d801b0a52120423e847f23aa41a42a791af006e03440a08e7329261ef43e2914710a6228c2fc930b06ca1bb201bc0670a5211fc280847b08fa475424090690a9e46bc3a380250036004c01090df006e1c8407294932ade02dc8a391650376051c43b9311102a18f2072c0670a0214a423f90df0e8e189430b80e505b20b7c36091e081cb019c294847f0a021204834813f22121d1c86f8721006e11f4012801b002600840728799102618f443bc8530bf22a7231ed2fb261618f422b47218c4a185c26586bf23c1153e00d801303d202dc05d8141027e0ad415790df221246348cf82db311114a6033850108f6111c00d80132396123431a848920ca472429491ab03d202dc05d8141027e09fc15a82af21b644148c4919b1eda4c1cab4452980ce111c28091cb0912472479a84452dbe112429485130e5e47442a787208a53019c22385010a52472a280c47b0c3e185c34744c9872a5c5a229c6250c3e185c012801b002618a40108a9d08a622843c4972f1e16056c4f484050492579498d44538c4a187c30b8629295659f435395af13d10756280972e833360fc78541498a3a5cd2069c22f04620f12041c5c72cc252aa033c06701a6162c04140d394be021e06980870292214c3de92fb1ce6132ca5541498b8e4a12069c0670b8e052404380670b8e111442988550f7a4bec3da972f1ce64c2ca55803b08a61bf435384c9101e15a42c78581268a247c54b8a3101a613e447140d3ae5e057473980d102b622cc21d935d01a6278c3b982f9026e06640ea89ba8a3b0364b03408780ce147427c80868a3b23a446f80670b8e39cc3e087bd1056214c2fb859909a205262fb85d510ed021e47488df010e238c47783fb0b8e2d8c9bf86ab0b325982043c0d10292036406b808682931d1c31286170d7d021e47488df0292167403385c7088a278c43b8853099212dc2c785810a3e247c54b85d7010e147478389bb05f228c2043c08720c521de223844b0bf217dcb1885790bb62a5c48f97e9131d05260a4815b2e5e1ef43e28853114617e498585690dfa5dca0a4c44508960524450882d10ee17e20a4c4450896052498548e99a0211142ff86031e5e3cb498c48df91be019c27c85c70e8e185c314844511d21bb430693450e222284299878902b65cba46fc0670e8e185c3148e2d09f223a4376860d0e021c442c78203004a004c222892702c2063c8a848b187fa10d23bec41708511bb6474860d147113263de92fb16ad019e2648a8b00ce171c5e888532509140699b94aa8993019c041c44508961724041852f04c71bf40ad954a81071114225987080cf0fec1018013004215a4543808300ce237c07b80d91c8e1ef44298e9d151618147578e4080cf019c041858d0b92246413188a92e7e5a3c4c496111411098e222844b0f7a4becb97930b02b6052637e853480cf020c29c8569150e391445885c703ee111c21d80250036004c0108a8b0bea214c3de92fb2e5e39cc785930b2956056c01980d1099203544ee86fd0d4e1fac280859103761c04515816905f23b34aae87a729c207a40f080670ee5020e2b48a871c8a22c42e381f70876009400d8013088a0084544857f151617d442987bd25f65cbc7398f0b261652ac0ad803301a2132406a89dd0dfa1a9c26586b10d521fac37681490efa20cc004858312323ef451582f92aba26dca7080bb0106098c8414e458bba2a242bf8e449cb318147a78e409c8b17645454e418c0a17f43008f51263138b63028d009aeb55f4a554d01888a471a5e8d2fb0f7a11145abd30b27265cba4e2c69f0d460c4a44cc6110c361b0a448c06f293521f6098808a90e3016443848758c6e1a22438c02f03860a6c048485f80b652bc9e984528ffb1004b0a47efa0ce04d4883475987f21ab42df874c8e47100477746938c961d44a0844538c72114a33fc6870d06323a33dc67b22c214fc8e8467b8a7a14ec8b64551a9ea14ba135c63b04d514a639a91ce886302fc21784030ecd0c5e34f97a90d7d0a9e1538d2f0d06348a153c6850d0e38b2148c5cb0eb109ae16e829527610006135829100022d6c18b95bd06f60a9c9c28495095612b4c4e97fd1dda3e8c72c8f9d312619ec7bb8ea91f650a9e13583172b7a10c477b800116b60dec7cf989d0cae0a449c284ad095612547328ff11fae56ac01682a700ba562218bc26b000210c418b86551a06168c2d88530862f10c40008317095614a43918fa28a53000418b84ab086214a421885508a531cd42948ff88aa3402c39b8ff0886310c400044af87f64c7ca5544a59fc6408c29d8ff688ab17bc3b343e3895e4e121c0c05b05162d5a18bd385000109762bc985c848b07a405d4001848a0a44135825d0d4e000422a83171fb63efc734863916222f44252431784d619241c08e6109723d542a8831707c63f8a22ac00104ba0914148826b08aa3ed47ed843d0c72192433f95931e36) (ReplayFast.packedGroup 6 0x4c6420086250c2e1b0c3ae84f91c5a297c27f96b71d3e17a429285ad150e262454485bd13671c64c3749a7abd20a1414f924a934728ac8ca49459c5a3abc52f4295a3fa0a5414c82812459231686d918905c2473245fc0d721cd096e30f8617117e1a44009825b1366006ca3b93b3134e231419b89c0917f5a8c45f493988363f444ce89bb13a522fe77c88bf136638b452f842108223c6c49c88cd30f623ba45fcef9075a10bc20189b31c5a297c45f89a31e46251447a80370bae2aca4d1c8bf1346176c47a8945928a0c7449f48f58b8200dcb688eca917f23d445f4939927227362ec85f710a2214c45287bd2dae27cc7e889cc9e3717045758939928a25acb1689389df33be420196ac93673c6c4d98ef99df2583a78dc9b3075a02b430f86170036100cb5693752e360b0a549c11d062126ce30f801b28ee185c348801304b64ecc4d949dd93ba2a1cb3e8a929e3315e452f4f118af217d2781d6a301f93c062ec96d49df338b43b34ef78e8238b431286170d8226dc3a0876720393a86999967c924f297c2c689269cbb0e8498e4e5994be38b672c892695875884bd24a6b888a112c0bf8e5c94176044b7449d5a146275485840678232019a4eac47f218526de4db8ac313f61abc55449bd9eae1494b5b408792b6021c549475f80fe1b9479e45138202558a1efc41d22590f3631286170d86567c4ea430b8ebe139c1e683df09ee1804289874106164c62289c6010c0a26f418593190c3e185c3478447088a3ea479f45018892111422585150a2638b21efc3df0c3e189436e936314be0f34273875f0ad21b2c2fc8ef7151e5ed477c43df94be1d7c2b4861f0c4a1b749b185f910a2139c3658ed914d50f3627386cb09f6297c27c8ed9079a282c3b6850107bd282e76c874107be282c7504a6b888e11249d1964b082e2612505c61f0c2e111c222868f2dbd0f7ec0e8a6a879b189430f86dd09f6006c009841f1e0216941e683df00fe001c50593e91dfa1a9cb4593ef0eba0bcc154977a9e03187c31286dd0d961d7c273936309f63aa452f85691dfa0ffc77c85f89dfb1d9cb0a4ed99db21d0475f4efb87ee0b7c1044ef990a2214c45292fb2d325f6a77ac00107c20f3c17947cb888e1124b2589748ebf1b2c312861f0dba3bd477c9363124e297c2ec875f115e1f3c4168f0f124e297c2ec8447088a112c4c7841d043a0644c1a8a971d624e2448f475f924e297c22585d90ebe5a6438994250f96264a77cd363124e297c2d689890bb25a64457882d1e1e2a1a77ac6250c3e1b749b1892714be1b2c7578ef509f23bde312861f0dba4d8c3658eaf0bb24e8c2fb83bb083a214c46189392702263a77ac92714be16b44c4841d27453bc62e897729ddb100421749bb937623ba775c3ef26fd3b8ec1d92f92e2d3b7e499803711f13b7640893b29db316ec75781fb263114062228501238d287e4a28037143d3b4e4c997dd142123d601b88f49d9f20ac42b4535831614d2766c4d908513b2e47a96d713f528c6bfc885293ab28c44ea8f0b1291268e4d1893894e316f45384ec7ac52214a75fc5bf0b7a2aa24d1c03713453abe2e085bd12c1248e2bc856b12453ab630b86291eea1c42754c7411d43173c98c4e9b840e1ef4403877c9d331ef4403979e9d2b061472043bf872a1c041f79345113a228c1df93d09d1f1c048f64e7da61e5c5a73ac40f0e2139a61d380be9a03105c6804e65888a112cbe24e63881e085a72ec5d10a69391607893e29c831114225870f1c5b173c29a4d0187d25e74bcf4c818e324cc47684bd1a40e0a2c83f4b578bd65fa2551c44508962a762e7852e951f1d040fd85d326312a2e7468fb88a03111c8e9850108fe47a2524c41b225928e67a88f4f263128ae8398285234d28268ed91ad06c6462a4f4c1910e26158a4f1d6bf230926f65438a8f0c4a185c224844b15261afc3558f41203a16e2185c01b00260c2a4ddc99d0206286a4dbc9b715461ad44f949b78d561ab44f1492789ee22d2474c67b22c5237e2f1855e916b16b452448b38aea15ec49348778842572a40ac3ff2c45204e20f93c88b5b16b440a8483102611ec30f8617088a1a3c8de4815888a204c22391b8902716b423e8489088e14048e547998b9a181a31dc63b31091c8616d971e8ddb0b74266463d85ba62222d6c5ad0a0247522d6c5ad08fe11148dd45ad888e47222a7c2db21f114a66408485091e122c93d445388fa120c84d443b888a112cacc42f9888e112ca97415d8912429a072d1bb2392120483340bb8bea4e740e9406788464bfa01bc447088a019c01b88e901ca02ec72c85ac81cb111c79a847f0a023cfa05dc0bb0892112c2ff86030b7102ee474844723a611f472c91de806f019c23d8447088a140401b91b9237a121c24190632376039422985f910a61ef497d972f261652ac37e80bb03d21cd48d440bb8d4e00cc0ad80d1088a111c8dc843b0036004c05b80bb027e440c16f806301861c84294877f02be057448682f9120914a6116822b0c79114e0728037088a111c8dc80670a0246f424191bb090e418c23d843b0036004c45a85290dda04fc88180630186153c05d89270e42114c8a180331f11114e009801b00ce11ec2228037088e46e428091bd090e418c24191bb0a521bb42a780bb14720394068852508a51c863f387db1eda)))) (q (q (ReplayFast.packedGroup 6 0xdc30b8a66810f021c12d81fd004a004cc2e89710e82173c98c85eb12ca340474a8948810f021c12d8013088e112c2b5981516ae2592043c5690b5a07f4012820307da00dc2b580870e82173c21d8aa326321c3c0ad85eb146a3a6497340878026111c2258ab316ae021a30bc1fd0e82173cbb74535859a187a12dcf750026185c31482131cea29aa012c01b148d004e72c8013004a096c2bc88f884b700942b48ef1004a15a412d818b1cc9096e01285ef0c2e18a4491871104b62a3c2ea85eb1e3214d40128569088e243447e83e92e2e218c402453591de009600d87f10026255c0128ead00361fc40098957004a2a0c2df85f910a64bec9a28a29088a112c2e88534804b006c3f885d9004a29c42fa40258026006c3f88957004a2a3a3f8c013129e61744598933074217e47ba87f0916722cc12d85f90fe3105c42e880b08520fa4511402590a24bdc2f485ed0fe1004e00d8203002617e442987bd004a23d448a88c925ce241412d48f58bde006cb7488cd2b5228a2012c2030036004c01b8edf119a2a0a009c569002615e476f4013804a004c551843b0e1e063a477c01b0af22452471c579119b0e84464c5c11d8a136418548c3aa12214a459c18b1c8118961f4862490c74bdc45292e513d259d23f8c01b122a26144dd8a748c4b0e4c214461f8846582a289d6cf060a44b2224d6dd1fa10f362f5806686170fb43be425b84b6006c1d0839b1451096e00d8915072a2432114c29b10c500863b791de80370f3412d8e2d14be0c2c01082290bb217dc42892f7114a006c46489890892558c8d18a0288933f444bc401b879a38b452f80210bb217dc42888a50452006c12d830b08923f44b1a897888930f347168a5f0bb217dc42888a50452144c7e884488a270f347168a5f1d56096a224d2f7088e1124484841d2c963ac42f48a10879b006c12d8e2d14be16ec2e085bd1ef22582114c2290036096c7168a5f0b7617047bc896a845300844ce841d1c5a297c2ed825b061617dc9d1885125ee087c08093fb060a286a010ce9f003738b452f83cd11c616f400d88ef04b60c2c2ec85f710a222947e882291199006e7168a5f079a238c2de88c304b6006c01085131d5604b2289ce2d14be0f3447185bd11de096c18593fb119a1064c3d450190a217e21e6c3cd2d4638b452f85010b7a144c30f85e9131e247cb9f8a968c3f38b476c8a5e8a2738b452f85ed1db114061e685011c5a17b454787670ba228e2280ce2d14be14042ec861f10a24bdc28989808c3f38b42fb8a5e8a270c2c12d851327f514067168a5f0616189430f8617088e112431487f109ea17542f4850112463b1442892f7114a22cc47a81032e7e284247acfc11da522ce7168a5f127225e21e6c945125a38b452f88f5079a22cc491857912325b2447e43cd9c5a297c49683cd1d2e10744c0492d9c5a297c1e688f50616111c22481fd0bda13d40958ea91dbe613c50f85792b910f3630f862512b618a430b83cd0fe20c2c223844909ea17a452b4501925a23f4b168908879b1c4c0fe84470896295c1e685eb0aba1d0428049b78bb23f424d5c5791415256e12d830b0c3e006c4c4895b03fa51dc12d82cd06164fec20f83ff079a26ac3a083e492b70c2c12d93fb0202262420f8e2d07fe187c00d84350ece256c3a09477083e096c1ff842f0616262416680250c525f24158875f07c923d612d830b11ea23244c4495b9c5a297c389896b133a170420e871913a62ab42b482f891eb23d44ad825b07fe0c2c312861f0c2e111c224862926561fc44db8719306e28424e0c41b30f526de1958a6292b723244ad49ab804a004c314835727e24c6a464c25b07fe0c2c30f88c90c3e006c9ba495b92b626ac30f86291e461c6a4d5c30b04b626244ad861f0c4a18a430b87f10616111c22498370e35262620f934092eb46948f983072221256e7168a5f0616189430f86170c52256c20f84210fe23c6c8d291f322220c1cc37897892b7096c1ff830b085e4d041d688f591ea286c19e89aa91eb0cac19189c091a30ffcb5648c9883e0b34b5694a0917703c417847cb8bb23c421e6c94f006e299a12dc989129e38b452f825b079a22ec47a85c113ba214c3de96e90f96234446483f7040e24160ad8e408f9738b452f825b079a22ec2e089dd10a61ef442892f72d8e1f2c2f485ed13ce26ec4ba47cb9c5a297c2e089dd10a61ef4b638851139a0c2c22384490f9604ac27a48bb920a24b419b88ba927f20b4c3148f59c5a297c4c483cd0bb223d449f89710b7e17dc42992fb2cfa25821e6ce2d14be096c4c4895b136e17044ee88530f7a27cc48296e9079927ce7168a5f12b6170412d898913ba214c3de89b70b820fdc103815b154615a478583cd1416247a4eece2d250a297a4dbc03713f624cc4db87bd10a6618a4dbcf0b1551256e7168a5f1312096c47c896b09f2256c2bb893f0c4a185c2ec98790bf225c442a84030f0a1a0c36185cf2b3e1d744a486fd07361cfa4c4c5d11312111422589b71d5a14b24dbc1fb1dee174498c898913e63dd49a789dd08f626dc009861704be050409786250d8e12d4185844723c241ac8f5918f239a0a6432c93e693bb38b452f8ebf0baa096c2f485f710a64bec4ee85910b5927ce2e88401004251fa4ddc41d1d6126262e88401004251fc0fd8ef70ba2) (q (ReplayFast.packedGroup 6 0xedc1d9837906fa02dc03889a9055e0fac3d2918b239246ec8ce98890271287e05d8deb2d7637043d884fb169a17345308a1f198e179c303876913ce108c1938d96943f02ec6f5839507d21ec4b8b8d01100a380c2f197ce8f6302ec6f5857f1c063dd46808dc083a72f6430385e70bc6331c0d98e03032e287a05dd6a30ba22f645448cc7080207ec530934f25d2056c3d88e0714462d347bc80e71bfa356c2de80bb1b2e10642bc89d326da04040c88e97225a1c4c365962b298e11d449340bba7d20e3c2bc85bd0176380c2ed85f510a2214c42a92f7114a4bec3da967d03a6382c0c887412ac63b44b4c81010e261b2c18886cb02022d34a6384f930f902ee2ed856d032e02ea54bc56d032e10749b64a2397b21ec4703840125d2056cc318f751b8221543da885125ee2a2466385790736075c09a95628f632f643d88a89198e1d94705973f1c06178c3028f750a0a370478a8897268a170c6fe47b18f625a8c5ec47b1817e0e3c5448cc708022a5c70385cd20b24ba40ad84fb169a1794303856909ee37d404481d720e61ec4a4992f7114a288cad24a979512331c20085db30c6214497b96151bfa365c2de8419043e0c149d14a8f90a23c42535c4010b9a415c53592e8951310842008a61150f17b4541d2ff2e26255a53ac21317b129c62e08ec494d761dc5018f6894cf176caa74a6388de60d212dc2cd061a4c9c12d82f082470b3407581232d2d297e6cb93fb1bd60b341898423198e17842de85f710a22294768871325ee4b940c8812f0bde295cb3b8e0294af531c523c4db2ed928e61f68e9a946b14c476d852c8f73075c3dc842894574bdc9724279804e259413c40138bce50dc009822494534d8c6cb4a23aac6519cb129698943f14e438f85730e3245fa447c4171d2d0bb63808395111d0b9e17382ed07c9286e054809f004d2846145944a94070314023801293f74bfc4f9c3c727e527a638797492b3d279e2e585e7081e4ba482b96e7286e0894062801293bb0184a2549cd928a1a7c38386c6938f015c744487d9eda4f64af546758d3e19d4316402b80ae00ac43e437f8bc6537a175c04905d60dfcb6149bb827a4ffa009c0132601267600993dc9327004c94d498f8026530a4c2c01328d1260600994dc92f3004cb98497180265d424b5c0132b59259600994ba92c3004ca06495b802653524abc0131ddd253e0098e809293004c7ee494580262e5a49cc0131d8124ce00996e4925b004c9b4470980261c22493c01326d5248e0099668923f004c75e491980264fb248ac013274d18b6009862c804f004c013490d827e55ca484d7012b852416482906508fa418a482c48b090a46e247ec5bf30791c8e009872291eb4e1c14e44a98b5616c42548f0c8b471d0c2d187410b621c44328852e90c7503c29747e58fca218c6a386ab1a99218e35a86ad1ba91f966eb8d4f0d5e37821d2cf51074a3ad2339c6430d810f8603782b329390f3e33882b32c7d0e9647e83cf1ea200043a089090c1e19cc04082c1074a0f843b384fb161a04d42748eb887c3183c1f083d7061e1f921d2c3a5091e3cea339c673079e2424271890500e223d448681dd0c3e218a486c0011e4a3c847a28f050c6e0194442490587c20f5c187860f000239541608e710dc60c0468348f59ea2138c48487430b561d042d880710952243447a81dd03d2158423c89050c2224541d48710922b12a49e5490d874a243247ac4e309ca01c430f80011e4a3a1c7908eb911ea1112486c6e30dca3fdc80b848913523f1a339c6731ea20e947614673921219cc79a8f251212183ca484673800219cc72a8e511cf2398431b9899202a534a339c0011e9a3c9433986370c6a18c47ac89a91ecd19ce79a9899202a19cc7a249099ea233c41d28f4d0e5a3cea482c7410ed123f61e78f3e8fcb3c943f28f4490c7218c7a28f3f1f423a1a47cc29905023e1a47ac5b50b56168c2d882ff288523be32d8874916b000472882dd1cd9129600088b5094a3d9a45ac2dd05b63a92459c6190d7d218e0008f20879f0f3c319c2b10d2d129616f8e8a879f3d442d185b1079e19bc1d2941f2b1a14b21e7cf51074a1d141f083d7079e19ac4e343cf9ea2155479a86970e821d143f882bb04fe1d0c1e78769074e5dfc25286332a3a3c92252c5a30b62191c964845e879f00041f083cf05e616c42d5855d1ce23fdc2528863090a35b2431c0011ed60b7480b47f18c861afa314c13505ba4f5230fc1412ded111609984448c2f010403681d9016d182e1f685c129ca08222d6c5050afe14b2225c04b2cb9111e1ec83cb0705111614c82db269910ee00980ed28890be617c8b95072a2e4a17cc39b0742342212dc0130c9e3f7201bc0130c16001a001cf8f00064f3a010c00f285d006e00d90690516467a00dc2a5051a417a009c0210036004c2c188b4804b0fa4c2b402194ae00840128e2d0ad6297a012ce2d14be00942ec96752fae22ba010ce2d14be009400d8417151215d474b8e2d14be16f454b401b803638b452f8013088a112c9c48eae803738b452f80250bb217dc42888a5304e1c4c12d82f9004a38b452f85d90bee2144452982710ba202c97b8013088a112c01b92e5003614fc9c489650e620c2a00dce2d04b6006c010425b8b1e004a01bc0370e32264a043c541239100de0098927010e) (ReplayFast.packedGroup 6 0x2e4c463833511d503d646c8a7b066e276204ac0951392281c19a8a16812b02544ec832913dd025618d831f14f5001e4eb8007083e298418f8a00800f004400f80070e82275c07a83a514b6025409d84a501fa03e4b51892f1d3e267cb9f96c9155d04ee00387413001025600380950c3218ac3a0871113ae04ec3808a2082771d041198f6f05ba600480d40f593ae025430c80070e82189c1d286c1127a186431587410e22406c51d833709fa233a04ad2f1134a03d404a800681eb0e9cbd74095936208d4119860f11f23d8a003c0951552004400f8019046e08e420183e501fa001a04ac6190c5604ec04a890513ae26e41fe840112021c440088233003e03d44d680110032242c4b686b5138602dc27d8a99145a26ac4ae49c3895a12dc2994901812a24144dc840107fa26b44eb813b0c42186411a862b046607a41d68711120229d429994752765240630c862b0e220044119801f01eb24040a080f49373275c09d823704720f9411982dd1e3d26b6008802303c6063a482c9d7085e24141198235052a09fc4d2c6210c321a424b6c233147a26944b6493d927a1ad43568a9e920b025409d86190c5608cc1f383fd080224f44dc893b135a171c3888a752642241448049b98d5a18acbd7977f0c4218640088233003e28ec3478901016203d249ecabf0d5e2a92480c2df05ba43b204ac13b127a270c05f840107fa02544dc8900934b05844e849018c3208d431582330e2224044d282dd245526e611a823313ee29d416e90810516482204ac6190022008c3158233012a4fac38889b913ee0b748ca49b9846648ac4dc915893a30b7489f49c3927a10d24dcc2dd151124f609d8237047224f41f2893d085e08cc11a971503f6186400880230c563c7c16e89a525e202549f589f70e222a248a5493d885a24f4119823513c524f621697fb1386269435a89b8920b03444508789041124064828bd08e9f0464186413b80fe04ec9944721a41a0b6c87b413b827619ce13f86210c3208d41198691276504ee20083fd0c3218ac119874f027624ec4d689c3134a1c443808720827710041fe86190022008c315813b085a4fac48087111cc104ee3138235002208dc3158233003e5ebc720977f0ce603d409d91b1231e46848f6830d22160d8c17f89fc920310041fe8011004610b49f58901147a27445148d748e431c848c849018c3218ac388823328351d3e20083fd046a004401182330e9e27444d2893d057a02549f58e5512011d3e20083fd0c3208d400880230c5608cc3a782bd012a10b49f587111cc228a472c4e618466506c4a34e599aea24bc72a8a3c9453189c30c82330d8228a272ac6270c32058436091488e9f10041fe893b135a270c2e38e550f8a228c380874e9cab3c2c4dc4095846a08cc04a4e418c4e19cc315823321c246c48c78a292efe27441b191ec9c5b08dc11c83ff214a60641f24a3b94761c0455f48cf91e21c044674de18842100c9944905852e0a0484540e5920a03926a7d1831a135d2c8cf8285231933c63138619172f102c5cac6bf21492e4e199833f13dd2d86270948696af02b4bfd4b0d8c32004424a845e95671774b3a955711512ab61f997b0955307ec3a0840f26512a8e8d1911293ef274438089f69217242c380892e951327444808161127929d64d687011385297e098907294530b7c16d918e9447029c12582bc943f1c3caad499393264984394926e93271cac39892c092932d8458f8b250d562c9a49fc31312920c323dcc453212d1ede00a800b01ed1e96210986086fb529410e4279855658fa12dc18525f908368da91ad0e5a46ba05dc423286d02061068279041a1edc040820d0429020605d8deb0102365c2098625100e4bec207840b1c16356cb3e8dfc8103096c5a680bb1bd64d8c08e8cc7082a02041e383cb080e37043d2837d06d202b44028a1e8f4b08343d287b7ad822f62040c08114ea1e960e98e0726c6331c05d8deb1a2e1e946e0839107d25c5c3d8c93f10111e9610693e2810308340408279a7c63702040c25b169a047405d8deb26c6331c20a8279041a074c70380bb1bd60df404080b1015a37d45ec8577072618943dc880902b620b410b85bb1d890df6106814284f3083405d8deb07d60fa46ad93491b81096e10680bb1bd6298419383330672365c6ad8d170816096c66387a51bf9096e16682f104965d6409584230626096c9bc827886cb046ca7442eb88460464110420d841a331c51480bb1bd60c9c18d8b4d01e2356a106c0bb1bd60834175832716990bae05d8deb01e2356c18d820d83a602ec10685d31c1637f41758b4d01e2356c36286b50eda47c2175c0bb1bd61e943d8420d86fa101c6e0840b1ab6103c705820d017637ac0e98e07082a37f436286b522923f841b2836123da0bac8c7437d9b2e0df43db8b4d1ab6074c7038dfd0b7a039c05d8deb25d2176c20a8a610bee5f7cc0e885d02020cb4365880b0622345c137843b132605bc6e08a1f8c4a2f623dbc0bb1bd61ec61998d5a86fb074c7038dfd0b7a3de41be8b4c8f4b074c70385bd06fb176c05d8deb082a17dcbef8851020222943b186cb14bd074e05d85cd0f62287c0e9837d0ed1004e211801286fb287c5ec80bb1bd61ec41d0934701a25adc0ad96e7081e13ec5a6841709ee37d4044857b03ae46b483387b90f6e))) (q (ReplayFast.packedGroup 6 0x19a4140823b04c211ec243847f090641c48e291dd006a293402286fb1ee601ac3e99111260a3e12526d1e7047609848728a4d08f6121c23f848320e247148ee8035007e1bec3db95a50ba2102c29192e8949b19a40348281149a41c46438a53805e18dc3c687d310d2023c9d883370d11293631b86690502321c40788690d121b948f789a92a4a471251ecf6d222128ee29591f6806b19a41408141027e439488882db006a3e14c4487e1238a4e0c7a9884923cd28b63ed88172a49287e50f91d09453158c33d8d20943f0a04a2c4a1589ca0c42508d3d9125104f64dd813d0d8a5b9c07d4a018e6a46d24f9c7392369200e35a880293df103cc0f49e9844608842ce89f286f70decab049e78916529a4ebc00f001606d24e8c147037e067a4e5c0432ae126fe30284b50b21132640584c8933f1aac6ba499590a217da4c5c3ed100a201c97b87bd25ca070410347b18b7a606c60d92eb17321054b5b818b1a161ec4312497d816233c2173c00105cd251e2c18a1e9277173c4f449358bb259da229c48508a524a602d8a1086ff15fc1bf45ad9552279a25dc5c90b590f8625d83e091230abc448490f8102315a478c0011ca123ae0fe95d283a3190c0e8436d80020db246ac035201122de14d89ca9167190c73f437580020dd2127c3ab049d1296282858114c508e62de8d10846f58c442888a530a903d676685f480470f1c753401993ae00640588238803300640118a42812b1d04bdc402394020ca4530401993ae008c25280f5046a004411b82330032429417a83c708164fc4186401991b2006404a44a593ae26543a0823987fe285207ac233046e22ec2528953130602c453f82350466555c45487c91209025631388b28047275c04a823911aa080c07a88d5047208dc11988f10b8e008c35394ab11421e2473980d105e210145108fbd116e24a2011c2370406109c4678011004608cc17a92ed01a2063c5108e730f8a228c98586fd0eda506a46ac2390c4e18644cc8b97129508e611b82331176252c11a83ed121e25b42528237047208cc46a8741081a4294178898b0d4e03442e2807f30964c7246ac3ed046612944cf84172aae56ca04ac9d713de235404a8233046e22ec2528235127624d45ab83ab071e251c1f4896c812b23544f7809511d608dc1198a65136210345ab83ab05e229344e889be812b08cc11b88d51176129411a87472aae285404a87c9078e0c3408088eb12f9235646a833f14c123c6478833f157d22ee20588ba93df0cec530496d92da5c5a310c6210c3227ba50bced72ac528563138619172925f64be97e114b527be27e868e9283468c4a049bf81a219ca058c0b113de266427d876e936b0194a25942d23c519ce2e2931c816326644f78673136a02c44df80ff076526fe3398999003206ec3108619046a08cc8d39195136a02b416090730d1e016c017808b08f638fc3c691f5190e138c8e949b58c4218644df869123d21a0c27c89b493ef0a0414c924a93df188430c8235046627bc50a827f0d2227dc215829493ef1d044fb4a158e8227dc4f78999085626c4058c6210c325ebcbfd80b10d1d27de716800693df2984b1986270c421b748fa86d1140126e636891f49333006446a41d38ede59fa00cc019148626640e9833f156926664f78aa9082208d4193833f142e108c54f89990b7a5f7cbae93a292ef1714ad185d92da1006600c8aa9083e28044fb8019155204bc20f97a30c4e188436e823512ee0cac4cc401980321d040038995883e38b200cc9f703a6189c31086190c56006450a89952c5a2ada00cc9f7003210445008a29133226e449a4a2993ee280431386210dba04bcbd1823512ef040c4a0d1010602443200cc9f7025e5e8c20187410c4e188411a801100324ca436e8f432aa225044bb85db2da638b4b8249fd87e6391a0e9c9fd13de0cfc0e949fd93fa1d9452149fd93de3d5c2e58a432d0e584a07ac011003e03dc07a49ef825e27bc07ac237046627f407a840d05e127f611b823308060bc400349f783fa1d046f049ef825e5dd24e4d6b70b963d5c292860693731704c3d496783c20eda4a0c9410da2259a4d6c1dd03d215824d5c8cf1571098e4e4826307fa2762487c3a1121d233e46789ac8c1f1bf430748cf884e26aa04ac9ad0c4218ac2c38095119e172428281850a5e1c742c38b0d06fd233e30c862b0e22161c2f185c90b5a4bf40ed8b0d2c85025630c862b012a1c444d6894b1372233c307954a919f252c4d68095137218643158711002208cc00f85c90b5a4bf40ad972f0f8a228ca5586a7119e27dc17a845f09fa03da467c32d066629d45ab88ce93a30e5451049b98c3218ac3888a3d072a105c1f68429100e1ef497e815b2eb61714552409593720f1c2028427012927262028262916f0cfc45b43858112124a04ac235046e0254b3880f484c708e4119838504c60e0a4dcc239046654f24d6c62b0c421c6c4a584170466299452987192cae2acc45489d70f7a464c16d8e7293571da4b0649a58e2650924b6c80525ee2294482495d8b7e0fbc1ca8e7d268924f616f893c91d7104c47584a5140124f616e90d492170b6c7ea4905aac65d74b4c4901a17a46040de915291f333fc40448eb882a25f2463c5db0af21d3e2df85f48c1f056c97e44a5846a08dc211874e8277174c73140f581ea) (q (ReplayFast.packedGroup 6 0x41c42598345272219ec2b180352326564c8da82891a250d1602891e704c241c41a1c2b9060700d48c942ef84c241c4253805123cd0986001805123ce148c13091932b2647748da852b0e6e47da130c003009e01448f382612aee4742130c2970006148c8ee848500ba1184017826122da19ec0e2846884c300d48d2800300a2479c29191dd273646d41308a3a850300d48d242618c7e00bc4f0836305365732071d16d14064442045ca0321c90146001852b23ee014402ac73323b90146291800384c2022c8c980510006444402a91e701c612c429091f7121a0ad4500424584fe0a8c1224275a3ba09d44f940e380aa479c13091dd0116464c0718275886e09d2071c0e323cd09d639991f684c3000c8888a7b20e201548f3848704c2469402d82a5229a00b404591930006444413a91f3050247bc3728ff506062112140c65500a201548f38e6b0d3e477435f873323f61d448fb42758cba016c0288301110a194c31890e523de0bbc4dd426180aa479c152914d005a022c8c9827523de18c4372826123e6196414091d1090e211402e8689060704dc43690e50f265754a5e91dc8503000c53a426184ea47bc02a91e70116464c0019111229a4f0415491b504c20a94243865b267233f213ac05523ce022c8c980511cd64774399873923ee46d4154837a8117000c888805523ce453401c8299011609d443593831ee6212487282d9009626ea13ad07123ce0a6427291d104ea1b8c52d4275890e23ba045c035234a479c14c804501164e0c43589a923de1b9427291d10cb60d0c43a91b508f60abc486408b85323dcc424952721c9000e0458003095a41c2001c08b08f6000c8c98035234a01548f38299229a00e409a89c706061e3c3c991ef270621b4326884901360b648fb89cd23e6196437188748117000c8c98035234a01548f38299229a00e404582fd060a47cc13a91ef0dca18ec9c1886b050241c409a8302850301548f393d7236a0d0c8e8889305010d0e32d887509060d0a181c05523ce000c8c98299229a00e431d87db0f261b9401a91a5138e0c0c7cd848f22da47447b891dc84eb000c8c98035234a01548f3914d0072022c18291f30cee0bf4326845f00164dd2045c08b20e2015c09a827523de534487284451fb21b8c24391f309c6474213ac2990dca08fe31d82dd10fd022e022823f0116439211fc4450dca514c8f7408b808a00d48d2829929a247bc372863b05ba1f5c3f98345025e0ddcc438651077d000e8a68655000600cc01690e520e212b41bb4003800641c4256938480071954028805523ce453409a82a5011607240de91b522da000c8d28f6d0fce1e4c9f0847b08bd000e15495a700f209d4a3b91d105fa195c243800281170a9443e91a5270a022c8e89359092e0aa4071c9f323b9022e9c2847b054a57ac3c693b500ae52fa02ad14d00aa444404591d101c6469401a881b2325038e2539071026a00b402b95771036012c8c990e5052e0b6c06180e302160bf4a4f82b1236a18dc7d387d52bd5038e061802d0f3a1e7c3cb93830f22038c11f81610055022e8a6959b095643941f191a51ea64e1483891930d6e022c8ee43e3895600d49c2919280ab45341f1807300d601dc03a916d20e247448d28035232600b40a381bd00aa002c145861323ba1b548da82b70d2a5e44335835923e605a4ac0944a8dab00b431b959b21ca04dc71f86e923e50f8e36a91930df60f8c8ee4245848a46d237dc6d52326206c37d91d090370144abb46fb8daa464c7a990710a6e4694145914d039600b402d848528b51b568a68035234a566c27284ab21ca474435b91dd011641c415980451219022e16d8039052e04dc0e5805d200a022c8fb878f27063e9c76a91b48d6f0b6c01c948920e20a5c09b805d0daa0ac48da863728c91a6e0a3953e8c6f073c0e491dd0a4645321dfc28123690d0e8ee852105031cd48fb409383b2453201ac81b20e200d48e88093238a129c8f386370502138c4d491f323de0c0437182dd0d3a2a248888f6d0fc21f8c43993830fe6521435b863b04820d0c2e18039077d098627991d08127024c5449110812700f401a91d1103641c403882810476098417f8061143e439401f8a61025e128427191f30cc6512c3f087e3270621ec31d84cd23de0b6419b869b23ce1bec04991dc8d37190c34d86c294c3206c8388a1f21ca00fc030803523a20a04271814123e6198ca2587e12706133416c80f90182406250fc061006a47441408a612be1206e50f91c5005e00d48e8881b14e9294e4428a4c943f016c01a91d10502287c8f3865d14a6512c7b691f309e64442529c02f0fc24c149c18a531ee618ec23d90e529a247ba544c03514f713948e84a7589ca444240dc2ff006a47441408a750c7647bc53d881b23cd29ee02d82810cba1234597930514a5206e01a881b23a129d602d8a618fa64c14a258a4c943f00d48e884e522220a04acd90e5143e293627191f2943f198cab54035850201a45268a1f006a41c42408485238a4774acd90e50dd247cca2587e127061484aca91f6806b287c23d8a4d0cd201a41408a61238a00f423e91dd006a50a48da8a750fc24e0c31d84cd2b1647bc16c91f71132563253ad44b1f0a47cc274911094c33d4c5264a5b89d247ca50fc461143d29368f38a5b149a55147b94a5ba3ce) (ReplayFast.packedGroup 6 0xc8e2803520e200c404895b922210156048805123ce000c8e294b123e60144001803500b615a427184bc806b016c02891e700aa469401a9193096e09d202ac05b00a2479c02a865b0942474202ac05b00a2479c02a86e30dca47cc8f791fb0d3e12dc8ee8733278647da02ac003238a024402891e726c201448f38003238a00ec01e914d23260aacade91f700aa2802048c05123ce0a9414c82a320e2464c8da8055886e47dc02891e700b612dc02a405b80b641c400191c500a2479c5068090812701448f3865914990246435881d0f1e000c8e2805b20e200c402891e7054a52c44e391f3222213cc8e88b3300ba196c8ee846b1f2214e40dd85910c0a47ea02dc003238a01448f38091234a01bc09e805b012621aca58827b23e5024e00191c5012602448d2806f00b652748a6803b00a21dd48f3405b812602448d2805123ce0aac8c982af236a1cd48fb805b0a4a4532049c05123ce02448d291dd01260abc4f94093a3ba024c09e805123ce038c514955513e504f602891e7027a0a648c9413d81224694037805123ce000c02182a3048a46d421b88910a65038e04891a500de01448f380e3027a072614c82450086464a09ec091234a4d6404891a50556464c09e90e5055e46d4071806f00a2479c00191c509c605048f99493296223d48a6413d80a2479c7d08a4c81c747740718091234a0abc8da80510e72479a071c09126b24692049c05123ce000c8e2803f008643944859192812301448f3828d01224744049945f2221024e02891e70006471431a809123a2405452d40918126024488840938006471402891e70c6a0184529409180e200d48c9804300a2479c00191c50c6a13cc8f9888529620194435916d26b604fc9cc8093016d016e02891e700064714516829c80a3016c8388051011b12e434b405180b641c402883432349022e15d957a80b701448d28003238a02348da805b0902122c8e891dd006a464c32484a280b701448d2828b011a46d400191c500a24694048813d229a07248c982b70116016c484863901c5072602d8641050a242209ec08d236a01448d295930605038ea8791ee811701448d2828b23e6024404691b500a2469402d808b2326564c8a68a112979024602891a50606038c8b6808d236a01448d2805b000647140189593056e45340de828b01221e3c3c6935b260a482c49491f723e65de4a8790e510be47ba071c08d236a01448d280e30116464c32482b712524efc8f940e3a3ba50cc8e88051291a4692046c051234a016c00191c500620a3c09e808d0fce1e4c4108a0f012247740e1916d2866038a09ec003238a00c402891a50902122c8e891dd286613948b690012221023602891a500b60a3c0e4813d23a2138c04641c9827a474402891a509e624a48f9413d80a24694147943c81c74ea48e8408da34a47cc4ba958481170a04028c003238a19c4028827f05660ab41589071232646d4018808b08f6120424591d123ba50cc272916d2222070caf5878f2706562cac691f6811702348a68003238a014415691930c820acc83882b1236a09fc11a808b23a2017446a90e501c61e3c9c1813c81c7000c8e28031138e21c4071413d8006471402882ad2326190415990710116474402e88d521ca00c415891b504fe09ac26691ef05b2525c09e91f31c864442045c003238a014415691930116000c8e28051056641c4018827f138e29d2046c003238a0144159907100620ac48da82ad232609fc0e482430fb61e4caf5911114f6120467e405184c2464c046955320e2000c8e28051229a04d414b911109ca4744240805d04521fd48da8ed523ed0986046955320e204d4177911084870a6c4d7408d8486554c8388003238a01448a6803b068a444402b826110321e54af5808d052e1204245919323a256ec8ee4261868a090caa9907100a245343388003238a0dec8f7886704c211ec25a91b503ea22dc1508ac9232618240a1437baaa641c41a2911100ae090c028914d0ce2000c8e286392b86477425a943923ee482c80284812326474403e8536868b090caa9907100064714028914d007613948e8848100ba02343c7935b241647dc322970685df01d429b4243aaa641c4028914d039206f48da939b22d9022eaa4878e80a301443388003238a0d14838808b096a127c8ee91d10cf601749cd91b50542279c9c791f68117022cabd91dc81170d148388003238a014429c88a723a21204338886723de08d433d939b00f246d429b82ef0542073c8c991110486022a1a2c0510a720f8425c94ed23ba4e4433d405180a2564c8c9834520e212e444843458006471401e939b22da016413088190f2a55ec8ee848b038a0a5c048426180064714abd8ed523ba3df48fb405184c24444028955320e20bbe33891b5000647147a58f4d05420bbc8e8807d2b6214dc26d9193068a122c28a91dc868b219c8f78057000618a48e242ef8ce2219c8f78003238a120401889c70f1e1e349c193b50dda51848c995d923e50986028955320e246d43388003238a01d49e0853723e60a848c984e510ce47448f7848100ba198437693b708d50146028935923a10146aa9907100ba11ec8da8003238a12d48ee8467103a208c9ad87951efa27848fb95bd2325000e130907100a2479c00194892349000e177800300a2479c29191dd04c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14143bc48378d2a10e427b8837151a14744b4936314320c744f8936f104224aa009c40b0f8603ac97480f3002520de27d88ec906323cc28e896e904304bc21e843f0f2f022483391bb0faa47223bac51d1181124621e843f09211a562b4857f0d291bd638f80028d2b1cd452a45ad83f2110c22085c32d7a1a6a21cc5ad0d2a15a42bf87970872295234ac4fb0b5a1bd40fc85e10d2a1dd4975833f0fef13dc21e843f11ba1fdc341857b103746ec8ea946f23911fde27d88b88f2f15a42c6857f0e6a248234ac44308821a523bac5ad0dea109c3b485e509ee2a4427d88f30eea24c404487968fab011403880b68f2f10f421f91d3238e41cc27189a91ea6536a3bac5cd2d4d190635386fd13dd10e62ef8641087260ea2d6c7d50f2e16b49b18329128516b63ba87d50b9616b497584fb2dce5adc9a3840f0e8207f4ad2982128fe0d0c9c687f5898a500a2d6c7750faa16b4211965506520cfc46547d982de0dea3bac7750faa4d8c1948a1c8fab1f5419f88c08fab1e5c49b9655066a25ca3cbc51d0f2e13ec46047978a3a13ec9b183291195020e21e844101051bd63c886f509f60cfc45e46f58bc217140fc844308821fdc40088af104e1bd4b4c4791867e13ec470478f887a11044c68083126d1dd61f785c30e211ce622d96e08e6b105c391c443087e1c64b2b85dd10791c4621e84410d5659849bf470d8b2a20dc2a24709acfa1ad437dc89f1056135a28ec43d0882568c2e2851c8a93110c21f87190a911bd621e84410dc2133a374c3a106151b5606c86c79062134235bc1f9088611042cd87d104391a6e1f797168d2b170c35596648d1302bc0f6467582fe25a232dc5c70b86257a32ac6ab2955020e35580828ca70fbcaf1872b2e2d164e2c9935111566152320c443087e065c2a2463f8bd6590a31cc049004d18de31b929309024aaa31bc48d090e4a0a31ad2f7114a285a318c6090c5b4d5c4fe462b8b864a122cac44108861faa2c9c5950b261c642a1462987f621ba313c40f0ba61c32049c303012518862e5875c85070a0ca3146198cda1c0a309c41707de61742df84290e621cdcb0d98268c1316f49424537881e3bca10ac53f0a7645ca0c7c027031e03ac10a44f388164fca258d17322f214ec8ba42338d3e5daa01fc141007e01ac9f882330c3d099617f806104c90aae15589ca800f001c54344a7800e280a251c0071435128600386748027001c009449d800e2a0a235c00714d510ee003843a88d3001c391445d800e2672222c0072f310f8e00386f487c3001c4c743bf800e5bba1bdc00713090d1600389808687001c4bc4303800e25c2177c00712d50b6e00388ea855b001c4b242a3800e258214fc00712b50a7600389568537001c4994299800e24b213cc0070e11098e0038926846b001c4914233800e24e2058c00712290196003862c804f001c013401980ca518a008c59d0449001e003801100320cb4521401f80721a6a008c011000e189c30c897d01621b043b4823323e2465416e801880230044003c29b000d00464a580b114860a7400f80110ed608cc8ca801905b60b746ba89ab125e170472e4011846a02c414d8010846b02c4467401f93620a7c00f88cf046a266200fc0b112a626c41198a7f003e034473987c511464c849858a210dfa0eaca81401f94fe08cc00f83ab04c62d5c49e94b511b1007e53f86190c5608cc51287110e02464487182db0031004631386190022007c4ec80fd04f21b1c14c90e0853f02c44a582330ed629948ca801905b60b746ba4235846608d4056862105810a7614d8417000e107420d89832dda281a14dc2d900310a16902829b24920a1485f429b853e0a1c844429994fe1ad4536428fa6fe0a3c44b42978d5612ba147c8a52d350a064fb919484f70e64a0c427993b2254c0708a6c84eb269caf4920905264892135c71900050986b0d9854848b0644ba142438a0a15fc2b04229884602520f2c24d201907268898a5f21cd05967ae9708827b146422e8e5e81c741cc14591a6812709bcbde40919812550c66d405ba6b2426202ac7192cae15cca8040518586010c15f403580be030ca7b400380aa01448f38003238a00d4246907108fe4744038848923ba11ec0e4405580a2479c00191c5006a1234838847f23a2138c8f9847b012601c424491dd00b646d402a91930dc602443f087e310e621ec39a91fb23ee21348f7869d10b64394b1782ab28e24692048c05123ce000c8e28035091a41c423f91d100aa464c271848923ba02442a9916d136a469433e8278812301448f38003238a00d423f91d108f6229c8d284e51479015602d91b5006a000c8e2805123ce11fc8e8848923ba1234838843d045600f404881df03ca45b48a68147053a0d843e987d90f56059410184e52222015402f90e50ee600fc0a080c101ed024601a847b0006471402891e708fe4744246907100e2187c872805580a2479c00191c5006a11fc8e884e323e618d4371805480b701448f38003238a00d4246907108fe474427191f300e212248ee847b0c6a07a430f90e50dc658148c98055aad20b6c3eb87f31eca29d201ac003238a00d48388031012201448f3805510d221b49da8793138e444427484e523e6474432c8fc880ab024402891e700064714a5891f309d201448f3805523ba016c24e91d10cb6) (ReplayFast.packedGroup 6 0xdaa395d6b712991a5639d859b129a085c395817f0bb2110c22096b715023c8ca7d89a10b761a5239dc427129a085c395817f2d6e020c39ac5832df11cae9758ab088bb17ac2a340c58bd610f421f887708426204062822508ba012c8dd855323711c462c191de8e1b1604a1246fb8276174cba489ee8be7062c49d813a8bbf17ac43b8421268e5adc25382248b2f160429845478ba6046c11189fb2dce039c14d44d79eea28ca234c443088207e42ed9516844317ac2a141758a1a06ac0ba9202842f2534234822125d6135c0bf96a3042e175c2ef843d0882151c53785f10b2e214c4ed882908165acc26845478bae110c21f874f0a8a2144429883525f65e1c39597d4842f5a8c0bf84d70bbe020c4738a9b010629dc2e882170a8e1ad49b789ea8a8f10f422086fb2d89085e04180d101b6085c20589ea89af23cc553817f01062aec2de85d7087a110426b85f310a620a426880db13f2102c10744d781062aec2de85d7087a11040688546844311a404192eb26de084cb6083c9078e03b4073822109ae177c55385bd1575177e04185bf0b862a6a26bc0d1010610f422184410e1a2aec54d899713d607e42ef86b51002209c26b470d8bae1c3438889a084435504086834504411c8e08689e88e23034407680e701e212441a283648e1310f42208708892310f422089730e122632086c113021a009a177c42105dd11a62348083124a12442de891c8e1b110c220869583f2545a234c4691299151622184410bea1a5442883bd100111a62a2859b08d21cd452246958886110407a83c12a2d11a620093f7032e11a44c685bd092111a60c8846929f1151e2fa8ecf09a111a62348077087a10fc8dc8523239115162cd870d0d2a10fc22185d70a8a4d4442a85f50b7e151c38889a10a922a02388c43f0886175c2a2935110aa17d42de898d0bae10fc221854526a221542fa85bd000e29ba2c9c7190b25001e20780068a8f166c2eb843f088615149a888550a8e17d2386c43f0886175c2a2935110aa17d42de895e8d2b10fc22185d70a8a20fc3e897668cb7098ca0a460f8eda05422cdc08314b9152620080078842001a2a1c40108421272248c65b07821c8a21cc4db0a29020e3078a5508721a542a48083092213dcb518f750b361c342b78443087e1c643ba8543083a20d447d897b11160e6cb4e470d930e5cfc48b459ba0b213dc21e859b0eca3d6ca6891c68b372a442cd89a08dab26f40a446958a92020c30784f712b2258c49b859b883a1dd22a4c08308721244307987708d606444b1854926a222ac9b1968f128510e621c8a448b270e6c39d44918c1e17742f0896308d626420a4c5e50f21020e21c808314de12440a4808303ee10fc2cd856f0cb6164c4c6459b89ee020c54244918292177410181f709ee61dc0c886950a92171c41d9351104a22ac2cd85690b1a1e9454889310daa124447946d5ac225a3c50e459b8bce1c320a4c0830c1e2a52041c1f70b8a1c442cd860f03ee171436a87110bce05243c88ab101062aaa2cdc4fb0b351c4636a84f7088611042ee865b0d2a1fac2b78191115261dcc2a89868dab183c21c84f714d229cc2b7865a8d2b110c22085dd1072152232dc443087e11042ee8719108d166e30789910cb623920a4c5690b8a07dc30798770322166c74f88e50f4a0524558459b8bba166a307c57f0c1d19d623a80b68cb717842e286d48c1f10e452284fb0e22080c2e694fb0cea183c3c787f68c1f1c4410185cd29f611ac2f187910cea183c27b8797130e26842e188370cb61a523cbc5e30e22173430784f7040653ec3c8867520b20344221844103f217843c787970b861aacacb47979522196c498478fad461c4233ac4f709f62a34476865b0cea24aa388c4fb09ee183c3cb85e30e1a1e4440d8711010623cc36a865b0bc220c2388c60f0bc61e44386843d09ee1e5c40d8443088222f44b788030e22196c26783bd11ee209c79188010bc21e3a40dc8ed158225a40a4c43d088205223cbc5e30f22183c27b89591522020c54646d5887a110c22081f70da91ade41787c51e15183eb06860f1541196e21e843f037615ec3cb460f908a1d9427b8a85154e257c32d8683103613dc542857b1042183c2f0841d0d6e22a40c88ed1109b1c4c121481b887a10fc40d4845a0b213dc542843d109a1a0c2bd8844909b5a8c48e4845a376566c8ea483d887a11042e196612cf920de1fa8710906324c479189a090432634791891c90071a9c3558f5b12dd1e462e587650c0d1c362dd86070cb710e432d876512aa1714537465b8cb625bc2e28aa68b37110c21f870c8873166c21c8aa08d8f50847e2844b2d811a5647d96bb12f5183e97d87bd2e5e183c98542438bc6090a2d6c3a50b71166e21c87908a3b117c25d443989f613dc21c8a8d0b361a54476851d12d24bac495857b1041166e21c88370b5a20dc21c859b2d824dbc06886c715811dd62b787228d8f10f4363880312e51b1e2e1843d088611040fc85e10d8d166e3ba84fb0b3620c23bac43912d1166e2e18443088207dc3ba85e10b361f14ad188d68b5b266c560892b0bc20e842d64837906e172434a843909ee13ec41e851d151a25a49b18f7514320c744f8936f1dd2102c49593fd25d215c41a1818f035a2aaa41ec5e709ee23742bd856f117223943bcd6db034e)) (q (ReplayFast.packedGroup 6 0x1d0421094fb2dce17b4ac382da906f1d4429948358f7a201cbd9460f8c1e1f9a419c6090bf215e45f5482f81e6009a26cd3631b3d05eeb5b817b09b24d1a0cfc19f0f5f1ebc004474b8b8216f4636470980f21c2229bc3670e7d04e635e86bb00c9040e7028b49020620cc41a8537083e20bc1d68eed0e9604e241acd570666379a419c1031692020c1ff88332d5a380c19e8d1290672d24418c71f00063c5c1958e0281072d240418de6905f20bc67a83371a5920be19e832f1af104e609c8c768fef1fdc38f8003104f3c5c1918d12904316f471a481b87e60822401c06d0371200607d87ad8f5a439a3fbc3ff26551fc620597c28fd75b4c6ab47d98ece4d7a3bbc60f0eed1f462df85f726aa59f23e6c7bd25e51eb63d680db01b230b23d6cd7101ae31b23c5c5db0f16299a315d7350f7a214c315479782f603ccc4041039c0a040c0418b488f1f05640134083867e380a009c5cd002500d604180348eff020cbaf46ff81061bfa3bdc0830ef5002604180088ee7020c3b947778106210a3bac08310c11d8e04188328c1f020c3bf454581061dda081c10317d62d245fa85452f0a2dda2a2c10317ea2d242a28be10c1e11ac82c96131716011c3b1833717511d8e2f0841d08022fd45f585c3083e0b349968775114a1d8c36593fd129d1dd644b833d268a2e6c1d38bc68c1f040c5a48bb906562fd2081c1030c1e379a39dd54f1b25183e5a48c530e764d8c30793350e97355c9318e028e772d24629873b0e960cac719474baf0a380a39dcdb32f0a36aa307cce32f0a337209cc3371859040e3078de70a8a040c66184f7010237c45a485451bf2107c82c80d10d561cec30280890af61a0c09c91d723aa04044e287f08e775914bb04103969213dc82c80d10e761d2c04481390206364a09cd5630f9a04e23a5ce2b2c5a369a39dcce3065632b2395d1c70c8318148dd460f8a8a11ac6f3454596921514320860e8e1b2d8c7094709aa9a06d22a2c5450c8238ec2a48bf3169231d42e3860d2efa3762320c64126c6151234ac3a7203d190670285bf1c0627046c9463f8bb217dc42987bd0c82270431f46419bb65ba463b463f98765ba46c345458a8a3802305c2cd06d115167028545092317642df84910bed15162a28de68b2f182c09997de8a8b38045a485970a8a330a2cac4011df9151620f854517ee18fc5bb84011dda165497b88a506d224141698f750ba25a2413192e88c7f4cd45d4819917d5151631f841f1dda10047028f7527fa17449a792e9008e151497b88a506d224141699689004d18fe20f863f059a190499a8c528c83176c63c85c106d22a3a31fc5db18a6355c2bc96d48b2f2d24661859717ee2ee4a3392f710a218ac5f545979692330c2cb8b49198636d4a3392f710a2182471a459b995a270467145978b2e4bdc2a24597a8ce364a2cac8510c122faa2a2c851118d14de6ab831d1b25129e45295dc853f108c05d822503420a7a1bdd6b7094e4d1a008d711261a5a540be859f01d60d1400883d102b20dea26cc0eb0fb1125e21085ed0a6e4bfa24ac3a101e9124626c861288d3217440597b288874bdc220c80510a2225c214874f0e6e5f520b2c2572c0605921e0d7670782558a21fc5c70f76225c77d94aa887b1d94b2243e78bde56a21e1ca311e1d0f06041870100be5e84990954b1142051c0b18789033e39cca7887ac8107166c2ec80830b82110c22096e321a50dae2829740842f1ca43a540838b36020c4a641898c8a190c4f740c588ea60d2041c083018a15a42ec836b031215e44988aa70b7a5a8c54094211f8a141422184411eea4dbc51f940f22820e54a1189a103f25af4b8b4189a5d603142bc857501060dac2b48917042e23ec0c496b6842f03142ba8579122e14142ec856903f2107448e85bd0b2a22a410b436b86d615e42b592eb12410dae2b58ab081070314041836a8047008c109436b8ad615e449083c31529020e04185d90b7e110c220821326de5b04a1083c707ce034437e96d90e96225c40081f90921020e0628579010506262f5850502ee06241108fe50536009c238863e844317ac28285d103f6088c97f89fb05360f5ca594083923a020c48186b51079020e0418e391171085e4d28760810704bc2ec85bf010610f4221843f08822474315885110023cac798849509fd031610b894d0b3608841b580c5122217642df84430882545c2c18f36877b102cb1e40c586d616fc2ec843d088610fc22084690782545c2fa83bd10a64bec3a58f2b1e6e3cc424b8f75270a3c7429180c51dca0d9c4bd45258ba214142cb43c18b7e0dac2ec84430882545c1e083bd1d2e23f4389985d14de16fc35a89db0a4a38e446d45258bea215c4128505087a10fcbe8870d14d10dae2df85d906d5135e76385f4878716fc9b796c101a21c244f2436b8bea214c97d934509ad088610b8a550b3625341b582210bbe25fc1e18a4e844325341b5822113422a9c2cd83c38b7a11a21b5c6950b3617641b58a8112622a9c2de83c286d71a542cd894d0e560dac20b85d9087a110c22085450b7a17c44288853100220a426786a713de14ac2928fb68a8b24742fc885d0be6202c3128a2e87870e842a2436b8d2a1cac0ad859b0bb225344898a6f0be6289c1cd85bd087a110c22085f110a2214c40087f910520ef41e184cf0c82) (q (ReplayFast.packedGroup 6 0x5144a12483f8bb217dc42892f7114a224cc3797672d321c4c41f49158a0a2a72489c6432f1124461ec815912311e2e2bc878a8feb185499d4063a7fa13ca026c87d000a0ffc031842f08420f5c1ea85ef0ece01343fa953b0ea655b23fad40500e61292026c5ef0ece21f40268581118d013643e800500c60ffc217842107ae0f543fa806d016612b425b93712d6e06bc02647f5a05e242c2c485fb008e1b542e787f4921711bc2f481af2d6e4dc403c85050b025704161855d0d1612ac381986a870b15dc1c2450b8a161c72484c505048e23ec05b4903a8a614ac3ae404d8b9e1414b70852d029e1d4402648fb80da01c4b2148f798824d1461948c788de158c53194512fb1111e12484468d27538c349486385ee193c35f46938d2619bc16146938586231c15e40ab826a440a031c06301551556160987f26e90ba6887813520dd0a8e431853081570ba400285ef075a13fc282842b0bd2298ca1294c10d261fec26f81fd0546092c05582c10aaa16e42e787668d270e9c1d683ff10ee50c436481af205e0ad44e1869327e906bea1887b7035d0a8e2f4822503560a8a47ac50d12321be2174c00503f610ac1d383ff10fa11542e996b7268e03ac28282630142298ca1294c102aa025417282e9058218643ae47fbae76298a024d34b00920bca0d7c7fb035d0036b8e800d2ca506de0db904720c2073483348f390ee0012477c6112a2923b6a60942483ff07fc9be48ebabf20bd2473c7b72ded23962df85bd17e1238685e8135225d233e32782f704661afa144c2892119224e64189c1191d1ea68ce91c928be441a3c5cb910f162dfa327c2f70c9e0bc222cc6f90bd2509422c83a507c91be62d886f907c919d601384f3019d18ae2df85bd1b6109deb4f82772839165e53186753069116637c855d0ac211d49b941278b12298a002c127000a2d0a093c12708b2548407f8005189a37b43158de482d7233c8f441458b9e251a002c127000a21f457585050b02509438988ca80c7160443e400588b217bcad4812711ce4d8c22c85ef0ee221f42c0847b2ffe14141ac853908de298c8e98063103a1ea40a281bb030a453c002859711c905164499431035e4dc400e8145229e03dc873803302d6165c06c88e091cf049c22c85ef0ede03fcbff850510fa11ec2c0846f14c650948e994c1234e607419c951c91cb0cfc66348e1867e337a46ec66f0ac5236e1938c3e91b315d463548d78b82165a46ac5bf0b823192467c47f23a5232e2ec9828918f19243474229859a08a2460c58306d522f62ba8b50809301249f848b7876621c48db44598bd214e42829521116e160c43e847b08de509453181a31ea23d3c8ef91d300c620749ad8459117a47e438194110cda173c2dc84c509461b5422d84bc917b06ec39b8733236e47a40ee81db07620ac4839914f04fe469c01693cc88b311ec3178459238e51b49cc907303b2453a45cc04528a522de2f7889088cf173c26184c501620a64298406388ce4ea42328063234e198488995df23e91536275854c915707fcba3489f808a013c0f648938f6e01cc03681c891230ecc43895ce910b1054bca487f87422d0a026c2f705ea013448c487d8bde13fa43ac5db1cdd21ce193833f177921c643883a1072a2f02438cbcf073636f2437c579158d21b62bc8ad686af0d5c30e947690d321a47e2483f832220fa435d6e1281e1492434d65d2841219e282983490c3105c20d8d8c90bf499c8bd81c52129216e28585608c6f18dc4ea45a18b42033a422c2cd1089211e2788566908b102cb0e4315afb260d2126c3ab0492027418a4093859a0bc41268092905f217440597948dab06a436a44f381d620ba093c12726de211c7ba840b0bde21142dd85bf0b7a13cc97480eb0a0a098c23a88430ad2216c0128dd690b71dbc4de4847a6de049c7ba88450b7a3792422c41d081614142e893fd1dd24ba40c785e908ea210c2b48e9726da1c4c0c89456908717a4c1a94270ab920fe36594c6907b0dac428483b80e25e4a093c12726de3dd465e85ef10760e841d995ce90772e245c285bd08d311a494248398ede3d5a3fbc0b72ade01ac11147eb8352593a3a5d691265a107c3f882cd03f65adc9a3809502de076c0f3968501d6009c23a85628dab068c013429d92320f92110c2f105ea190cafb41278442102c093829c84433ba4110407780ee009a31fd6d907a2069caa083428b370b6c39d8083169218fcb22874b0bb217dc42886d50b3518fe39d80832c8a020c5a487f705b61cec08180ff0c7d1cee04181030eca380439d82db16921fac62948338c6235c23f5c5d90fd51cee04181030eca38040418833083e0b6c9b1873a9067020c081876505b620cc700463f8c7e31dc61d8b77106320c44db48338e3e314c2e080031c06270478b473b8bb20b3462985c10e7617da418d39f30c51b5697b8a671b2518fe2e0863f17ea27045dc4447888e59241c445ed84924c6c17a875129b10b6e04196a30206020c16d84031692585441842db85b6020c08187650bda107c36a85d3269e100ca3f80c7107117b65a482db0106040c3b285ed1c011b56081808305b62d2441996450daa17b40a848338eca38042f6841f059a20ca41cce01106720cc39dc85106d2330a2f6c5d90bda1cec97b8851106517b666e85bd0b350b6e08185d30106) (ReplayFast.packedGroup 6 0x22da14ecd51063a363214ac333064e34da145d2ff07a616844fd4289826e418213bc40f03a3174cb7393f3274a21da0d7d40b094104a615f82c3008602da024c1fb2b810006002800100925912054c41f059a0ffc77a82f32b6a0f92024c0a9000200142f787670e960ffcb5681af0092606409441af800a000420f82cd27f6204c98986db2b7e14142c180c481530014000841f059a17bc05497650ece1d049f786a700fe4c5c1b7893a81530014000936308aa02a4093c07f2cb65b2a054c5cf0e82141420f82cd07fe0f9443b84590dee153427693fa813f4bec0e8404d8cde1572006cf5f257100060068005053a5a8c575809f0002160caf780a910fa469c026828d23d102a6000800d035d027e14e8001001a00142f785832d4657f457587670b9e251c0d7887d094a013404f8277052a07645ad8914813f0ffc21583a928fa006c04f80a903ba23d409340cb819648bc145909481970a84144404d853a162423785e900025024026968d0ab901362378005053a3c8c00697d90202013420e80ca853b0004afe8505053a0004006800507fe14e40d791a710fa11ec2378581094a50948e991df232e2074411935b0f2a0d5c1b6843308ca1084b66436d876a094c12a83792a6620448a790731f6647a21abc47b232a268c4fb95250966471a172c4a509fd0a7600095fd0002003400285ef0ece14142e781af053a10ac172846f0b0250941da959f07b61af41b68edc853b14142f483570b02509423288fb05391196b4f89e30cda575a1abc697017a5a7a172c697017a006a14ec24701690746b2687cc835f2c4c5838b0f02ab16f44e0412d8da22922050d7bf0539000600080052c1e0282065c87500990286050800507fe00041ab95132e750286000887d08de17a423d827f0a0a1604252855d2982444c8e9945f234d01ce3a29756809b2c044e08af48003013400283ff02aa028400080752e0604b40659375006e0744066861b10ee1afa000c04d0142000443e80b31239000602680a102aa00141ff85ef057a0b0c43e868b09be12d40d78767000201ccb274001800217a4b81803702721d4cb2341af88de5cec28587fa81430b9443e80b301420554026800507fe10bc1e984ad096e06bc4639371122906be23785e9000a0ffc46784a52e164ff40d74347a70a3bfc179431583121a3a172c1550bde21f417283150b12249c46386772f810c5643e84a5000a05541ff842f0bde21f4172876707aa01341eb85e9298201e448593752a7619dc3a9858116c10b9600283ff02aa10bc1ea887d009a17bc15e82c3049609243b384b50956224c46382e50daa131443b42e5800a0ffc21783d707aa242cb7093f30d910556026800507fe055415a82e500d6032a172c155000a0eb402685ef09fe0b9425b88c685cb0284b8593710a1a12b425b88930a5d055600283ad009a1f7c1ab887d0bde11bc0aa82a90562530403c85552eda16042d44155800a0ffc006827f075a0e9c43e846f0bd211ec215842705b214e42f785050b02157444987a928a20554436976d0b7a12fc2db85b507ca0c5416084bd05ca11349f985d9146a17dc38188530cae20a426884cf0c32119440f87f3068e0d0437086e5234644ca30cd1052ad6466a18ac4ab0c3214b2026c45511e607f426f8876801b00140269645001908e6152828b24950036002804d017e08e41d4960f108e0ffc21a842107a60c54109800c862b444c099813521ce41cc58881dd03d20c5211cc04d000a0ffc21a84210822211c32c91f52bfa469c180892b02025bd4839828b047221d4641492ba22604cc09a90e720e62c4405e96cd096e0c5232cc005009a0ffc21a842105b2109c05f884723ea196488987dfae760d5a32cc27f060a04d483982bb055e47a48d386e30cb21f7c7c24927aeda16bc26284ff0b1211bc09385a90daa5304511450b8a16158a492cf730cb20c047414287a33a0a1c8c549238daa049a36ec69f0cd61b72490c64b0715032e065940505e123b6334846c908f17bc27f84e30bd2513c44185050b02157241fd4570aba1e2e0c8856926d91be61ff8ac286af129443e405383ba076c02986d4809b001402681b10f1617bc41f812982520ffcb5685e92d220b3420f86f90ece1d0404a874b00921d4c2dc84ef13124ddc1ab81a3108d20fe1ff96ad03625a44166841f0df24fec40986772b7e049c27f4049859a0ffc024478b8bde001402681b110fa11bc9b1841f059a1d9c04a85050def17a441f812926e6159c37b88830f16262241fc5e927f6204c36d97bb2906159a3c5d373112a159a22cc5e908b21be437b81550e3a11cc2af404d800a1e2c791887d009a0ffc2f7883f0ece5a8c25285cf128e23b241fc87d08de1e2c2c480051e4601341ff85ef2bfa231c44981a903461d9c41f8923085e0f544908876924707740ed801b09565b82151c5050546509241fc239107d248626284a3122f0a640fa437586ea0bc2476d65100191e2e43e84a510fa17bc3b3878b09be01cc7f488778e82245a3c5c04d2bfa21f4002804d0f1624842f7876710ee0ffc46388ed28625b34217969f205e278c1e89791280e06ba476c92111da231a490c4b7096a006a476c3b52d9a40bc7ba81ae8f1721dc237847b04721e2c2828581094a23b43d4491dae76129248bc5cf2805224e237859f2e1a)))) (q (q (ReplayFast.packedGroup 6 0xe940e191df1e9e39a428282d70802174471c804929f64fccad086c509ba137c291814123a647c48fa9113238e41cc3708305090236a216bc0051d3e16dc2de81c30bf2214c97d83733016064422a82d70e26572216bc5e9083221d408082d706ae538c55145b78b7a16da22ac1c308a916d67ba83b48aef1374024455d96d619545d64555975659f45fe45038d561abc5d644c38d561abc65043738b7a101c47b8a0b1b1619546c441d180e609120e1c1d10e8216f400281c30ad2173c28284c308363a442f483730e2615740fe84f12e71130e2bc857517690f7e74f83738ad217642fb885106d618644e08cd90aee2e3a0e1c1d106e621f2039c741009213142e781fb00e611cc23a80b103850dce2de80051d3e0dcc6cb83df198d12964878f0b1ab50f7e2ec85550be90dce2de8e9f08062704652814d8b7a27042ec85f510a24bdc097853903f20f7cc3784a52ece558c239805f098612fc1b9814d2a2d130e43b86e100fd0dce2e785bd0bea214c41484bf0986545c05886ef0eba140c35387a329ae135216bc419107d074623785bd0bb217dc428824509f20004002840305ae174c0fd81d085af13e4000800506e615a416b4245914a4bdc2f4964b2ece091476844a58bb217dc42892f70bd2592cc379767048b16bc122437389f2000400285df01f60dcc2da84a486e713e400080050bbe03ec2de85d90bee214c3de89c106e64d4c252c58121b90dce5778f0b16490b5e2829425094a173c201874103fa10840d5887700e6131416b829b07ca116c2d497bf06e614b22dbc5b7194918662bc8b828ba716f42ec85f710a61ef42e989c119220f0c60145d3993e3c2c60745b79382331a2dac5b501b2036c61145b59ade2b922d4c5cf0e7116861f583ef1aed166e0df88c28a9b013c4814547923219d201fc03f28750a762e0898a852b0a5414e41afa89e06ba031c40b00c5144e202966e892f3a7c24b44cf8c864cfa24dc0010b35125624d87d489270b6c57641b1825e06c21bad32d059a107cb6583ff06e90df62f48b60851717a4ba6425d882a0df20cac5c10a250216368808481ab16fc1f78579092902162bc912c804b5b2470640058a8e02140128539051618ac0ca80d504ba10542ed85f710ba202c31280050c26362a002c5db0bee21744058415000a184c2678d40800b391400244698d565b1212ec62b195632c420b85d907de17dc3e8885310ba324497d880b000a03c4b62862508521a9c651839d2b5e320a0cacbbf1706176446585f710a6217497d880b0ca5035631580d5032a176c20a85f710a2214c42e88cb25ee1ef497d880b043a15343298c40832b097465840d581aa2e0a012c493010a151c23481950b7a17cc2bc80251b0906562348493010a065420a85db0a8e17bc2fb981d10aa21743c2880b0c4a16842bc83a110721bf439f86e31b1116862f9849288d3124c0428547176e16f423485f3175d124e2a384930b3317042de8c38892714e42a38085032a105406a85db0bee2144429885d25ee1ef4405821d0c4a15341f38c3281ab10542ed8bb7120e2db42de85f72fbe2144429885d25ee1ef4405821d25ce49e4185814700be274401980d50f5d06560428547051632ac5c185bd082e17642fb885d1016189465186e90be6300a042c547051617646ce8bb3194e10742de93a31d2217dc32f885110a64bdc3de92fb043a06540c980851b4a1f4469c80051b4a281438a96b11b060e147228c36870b39cca5580df01aa1aa43588776810b151c14580851b39070e13186fa810b2ecc65385d90b7a17dc42987bd10ae209442a8785083a214497b821d0326064420e85bd1d221c4c9d186cb10ea0404a63846108de366c2bb8da3140a17bc3b78683070a124c0de81c3010a1cfc01a86fd040a3d5c61b454d87da4b9c0df97168a8f151c145854d0b3216a42d097e28b5316842de85c1181615e42f98025196d16862bc86350a0116662a685470bb217dc42e880b13821ba4487454d8a8e17642a685bd0af217e442888a51fa2385a2a6c599051632f22a3c54d08260a2c5c385a10b8216f44728b750be62f142a397948b430a2c5c385998bb617dc2aac63510a115365ef85bd13822f922a3c5db100a202497b882d043a17e40c88575094a2fa2285c0df09db051c01a445988b233a2256c5db2c4e17dc6f2885325f612866f6967d1aa100263d58008813f1014aab84ad013d0d5e271945685170d5c250828b1b3209745d844ad84920eda250c4ad0516239425044b5860a6072256c4ad06ad12864e08bd886af0d5c6c643db8fa259f435a85992bfd0d5e145962709410a2e1ed828b096a000420b8357162e2b34267c3eb086512d62f58547176215e44668c3489670c6c61343db85160f6c256c4ad0652243a256c41307da10ca145cd8d05160d5c5a1445d81c22c72145c5eb0a8e117414585790bf2214c3de847b1bc911761458bdf174a16f42ec85f710a61ef47858b7308ba0d5c569428b851631342e084a1938237aa23dd8471899119671c97fe88b30fbc219c57907426162203cb6d177e19545de43db86522f62145d6410009061e11a931a82eb17ac0ba818701da039c086829b0445061e2f58175030e1c8c14d810d0515061e2038187041d0db6753836507a606ac0d6843b2d2e196a1abc001053a000414a42a181fe) (q (ReplayFast.packedGroup 6 0x358c4298d9f0f7a108c08c806705d60b347de85ab061a1c246e344b79d3e09de00285d90b7a12dc54b8cbd0b7a2a5c2b685f510a64bec13b8cc7078619544e08c951992140465244b79bce17642bc8cc30b7a17d442888a5083a274cb4c8e0318a6040436589c10786364c9fd8d568943088c57e814288670464ba782ea879b1c7c13543578b7a379c54b8cbc84ef2a5c6024217ad1e329204fc7192b910016002809f17a507461f784170bb261743098441100e229497d8217304d0016250800500020d5c0fd809f04ee00042d084170865001600283cd06ae12dcb20809f1982027c25083a106ae35541f5877d03a2201225bc09f0942176420b80d51bfd12860c5809f1bc907361f685c10bb610540e685f501ea166c9b64357813e062c25085d91e2221744058356895b0e841f5877c86af37943748c5083170d5c04f8bef0bb212b40008ad7174e61e4b698bf116ea177c5c481d110a25b240c585f8895b0d5c04f8005083e17bc25684b716e912b604f8357000a0f345c4841d025e176448d82fd0b823aac2fb8875174e214442983f725ee1ef410382092ece00cc2764357800a4d8c04f8cc1095a15e42f783570bf112b62f78005095a107c25bd35f07be1d9a256c005013e330409782fd083a15e42fc8c511496214c2e087bd1d564db44e98d55309a064c06e803487834c8444b92f7078112862e08c50880f1abc712409f800a4d8c203809f170d11ee19b8ac688b317bcbda4375a65a0ffc16683750c9e4d2c47583b50d7e0aa434f8988880f027c203885108b217bc3b7847b1e9e091426d887688b317bc04f84590b7a176c2fb835786ae214222cc40710a2001442992fb0f7a116420f8369059a0f7c5d18f0b16e1116620f8369059a176c2f785550fb211642ae447b8b7a10742ed85f710ba202c42992fb1d222f3c3298bda88b316f42fb87d110a65fe45be418f993e1ad4674409f8c12116423d8337013e00040c78c9488f7063c6634459831e027c57c4357914a4bdcab1969902021b2c5238244831f214404f88a525ee17bcbb395632d323b440c881010d961c4c52b4167b0722d620a6c8a525ee5d9c482819102cd027e04f85bd0f95027e42e880b10a64bec0c7814d013e105c3128cb30be60d5a214c40b059a03c432743b7859a22ea1abc4170b7a11642348cc8831f0d5c0a68cbc822b07fc0c7410f821e0454013414d8b7a176c788809f01022174405885325f616f41db841508d20cd4312814d1aba17cc6a1414d90a64bec04085bd08d22174405800508160b34078814d082a18946e1833b263634621dbc09f01020d5c1db84ad081e05321dbc357013e59042de8853076e4bec9f180f109410ede42992fb1bda4d146de429d866a309a0e6c3ed039a0a74b8b87bb038e28aa0e6d2e707da0a740e69716813f0d5c04f847b0851081661283351891027e1ab8005040a17bc3b78891076e03fc04f43b790a6182204fc5ef112216f497d8cc9013e301c2348c0e840b17bc2de876f112210142a180ff076e46dc42888a525ee0b34ab182052ece241408080d1038e0bc40a191df096e0aaa1dbc525076d150e2ed85bd1e211496428885325ee22943de9767120a5a6415882af23d241cc37181bd121e5cbc70544298b7a176421496d10742600a23dc5db0b7a17dc42987bd0af211ec1d08524840b214442992f70f7a5d9c0df820507423132292c5db0b7a17d4429885d0f7a202c23d830b0efa0fac61344298af217642de85f510a621743de880b3006105c21488c907d630021abc00506ae14941efc5f30e82107c77683df2d1204542bb83108a4b17bc002859506ad10ee20f935f2c821d9a1efc40130da4ff421d435786ae00141ef8c050bb2332428083c3192914063a085d9083e0ffc1668f070a0232ca22ac6cb15250f7e22a8357000a107c1ef83cb18b20534487445586ae11540024501aeca12feaa693ef0d4e1af403f931728e608d408a893e88ab107c203885110a60da43de83cb059a3c2c6ad8d5d029b15e40a644078bb63c3a1efc5db06d20f6e2de8994870b1aac31443578e8e00142f787672c8a58541fe87470d8a47c435586b50fca5e8461741c3ac024d120a0c8ab004d021625f8048800b05046c883570282001404285c10386239456b8b750bbe14145c48073070a15a44214385800a05041ab8001010a0f6c18e85bf1aee01cc2ef838519350f6e2e08001063a30aa1c2c2450a010d5e0a08d91000a3a7c0a080850b7617041ab8cdf18163de418f8c9a86af05040e18bef136e5b24457985b17d1070e0a088311bf902160a0808513822fba042c141083602146fe418b8aea2fa20a0c1c306ae062c0a080db06e60cdc6dd43738b7a0f6a0a0c18b06ae05040e1800506e62cda0c5c357028200040e18005162e2e7c69f8d412f0a1aac611986310a64becb5893b9067a34d437e8ceb074e14142e8818b0a4a60221abc14106ad0dce0cc967d0fa222842ea85db105a17e4437854330c62b121abc0010b7a17644e085f710a61ef425242d781b660120a0c4f90b7a00141ef8141000a115474f81c30b7a0dcc2db82d70832602c43a8191020217a4afe8aa328a20d5a1b9c5b5017d0b5e2fc885325f61ef442888a525ee16dc20395631da25a64bb389ff1b3230d402f865f0e2a064c1c24141800a16f41ef8455000a) (ReplayFast.packedGroup 6 0x7e417e812f14b236fc08e82cb01a2174a00ec76f18aa296400e4451995e0fb61b2811b034206941a6c23502850d2e70383291b290aa61f684170616201c06982a8829b129c0a642cb8bc20fb42e2841704121eec3e092f7114a20acbb3821f2d32017c36786cd0dc2134c26a84c102161e743cf82cb0ffe0d341a5877508a21dea154c5e107da171420b830b263a097451c880501be051c97b8035043d0936aac8186803b171400e83ed082e0e3c98e896d01a20aa443c401d823a0bf4097850b0b6e5e6c1e88249049a061c1c1801d0b75142e2f083ed0b8a105c98e911f1472142c12e45d5858a175415e46098b1e07d2219c2eb084604640d081a5086608d42e945f3812e009a2efce372ec5061e16681868bab19c4b8d45d3815a050a2ddc1710302009a2dbc2cd2f3654d4aa68187849a061a2dac33b065234122d5c2cf022116866ac831f1b29166e70383351ab115de23985558b06537a118c00902d108be11782310ffd098638083f504c11516b2b88a925f64d147ba8bc28a6b3a84b2b450387f617748b444fd8d061b9a23dc71917710dd638c8bf6855718d43dd419fad1e067a0d7c3d3068d031e18d83271595024e5eb80c701260aac21e8375035e2fbc5bd8bbd0eca13ec56d847b0f92519c3d28b8e88f71ef44fe80ff179506be155843d05223d6c3b2847b289e06bc36e894523d2474c8d3868529cd11ee155843d0eca26e45d843758eca17944e442ab86ea2eac23d8bbd063a0aaa1bacf5b0522192c361869f0eca11ec1ba89b9176d0dd623d87410eca3d6c148864b0d861a7c350837509f603ec2cd90fd0da216d45cf447b8eca58ca1bad61303f6179428a87988127024c5ec8375174a13ec19b8ad286eb13ec1ba446b8b8a49e21bac335067e2b2a0cfd7672ac6051c083819e855713ec56d42a183222134041409397b22f3c29a8bd92caa031c15084f7012504a620686bd0c8a1d72049c09309f60dd2049c4fb08d6181404940b1881a13f2049c40d059a0d1c05880930f6e5bdc23d80e48127103416682f10c3a0d1c23d80e5017a0aac04982b9056a04a2058c40d059a0d1c2e580b089fb1af40f240b1881a13f43ae86a5016113f63a893db027111ee36d867d142911ae5ee833f15a90a8615080c685f3321429487b884f709ec17c437586ea2ecc4398acc86eb0ca41958ad2818f0dd4063876686eb031c5f68bfb17f21aacbb080c717da2fec5fc86ab0a060dd43fe8bbb0da216aa1bac0c702a2140cbd38b8d17f62fb45fc8b79266a15da063cbd30a060dd45ed80c7175615540cc889716f64bdc452846b171e5d9cc2a8ed1032221345fa40c797b60dd436286ab09fa15142e69059080211aca3f947b2b4a031c885847b0b420c7c2dac33715991686565832b173d11ee2d0847b2cfa225c20f83688b431aac56584f70c3e157609a906a8a8b1aac2d044fd8a8a11ac27e855d063e2ec22aecb81173e17848b483f51eea2e8227ec54508d6100435593e9174659f444b92f7114a2e1c48296990dc6478427e86328a8b2dc43558655033235d406f889711424bdc3c4972f0a8a157474f8b808a8b23fc09782fd2c2215145c045a181f643842cdc59b01b603645b5459b958a0384565437597a62f6427d83750b3616842358ac706562e0a2d0cbdb09f60dd42d0832b15a116ae8f8831723e91686566978516d9166e1ba8bdb09f6166c2d0832b176116862f08acd22d20fd47ba8ace8b3715745b6962d15891576bc2857686eb15741ba859b00262e1a2cdd36316d10dd65ed86ab1aea03441ba455d883e2f6c97a855d20b2584c075841f1dda3dd4131d68904c515de2f086ab07f619546ba9169112e228406f890725ee1e24bb395630adb13b4b97455da66a2dc22a1c8eb07b22482292c1470efd1276205849c8a0714942ae856d17f6150c5f896550d8a140c2bb456d8ada2f3a2cac4f30f8515b62b685350ab915b62ae85250ada2f8c5ef96550d561b142bb456d8aba15b429245778ed247c22b6c33517ae59545d1455d810214922a2d76709da558a29ac33f15a114965e985250a6a2ff42a1cbe7067e2b7229acbd915a25e145b8452589f62f5a280c5bf2d8909de13b850085a70b4c0134501800a03546fc44d9832e32f214ac2951669064e0c983c287770eec72344ad9ad22d8c6b34357832e2be20c9c6af2c3d03560c984270b7a001426c81930b7a0d5c06a41cd87b20f2c1c340d581aa064c00285bd0a0212b46ab40d5832616f400280d506ae2d24b2085bd1c0660744e086cb1b2614d462981cd198503560c9800501aa16f41ab40d581aa2d22280c809105a1f2a06ac4170bb2238c06a8e3918f1136609784b7810610ee38c88ca86af15b438c888e83af2c747858ae88327064c0eb8005079a0b6a0ebc19303ae09de00283cc83af00145a4873b093620020c9c2770b7a00142ec819306ae02040eb856d0be22144452850083af136418f8e391ac5064e13b8e9f0bb200140408f0f10a2214c42a92f710521ed41e685bd1382100409780050bde364c9f4838f0876330c2de89c10bb2558cbb38a511aae017c0c986af30f238149a396b701a2056c26a84d30af213040eb810b006215143ce4277896e09dc74f856d0bae16f42fa8851114a37ac280c9b726c6363225bc2770b7a00142ec84b71c3a317c1e185f71382))) (q (ReplayFast.packedGroup 6 0x2f9c2df841b000a1514081418b84ee062c7ba8103083617645be965702f616fcb6e411384ee044a0acd84507b5044e20d80050b8227045fa810f8e323a4204fc56b0b82027a063c113021e36142de8327018e585c0ac43278876361a0acc10f022609dc5d7410f818e0564089810e82b3044c06383e104ee2f145b78159064e590418d8ba087c3044c2e0800504ee2f1c2b5809e821f0ca418d83211a9a043c68743279bae03545e641598bb20fbc8b48bca8227031c0ac832707c2044c61a43e1864e09dc7ba8b6c864f0c9cb0b83f0864f001413b83e1064e2ee21f8c71f1e2e000a1f0c5790ad62ee21bac8a5087d05660ac80c682f715e42b58b7682b30dd40ac81130636037c613415982b21c7c00187190636037c6ab415987c20564b6c81a702f606041e883c706ba15a41c788c886eb109c2f795a906e90fb638c8e0286eb0fb42328277000a07445fb83750ad657221f6c27711ca074418d8bac87c310140ac96d901de094c1e982f082274c34b4a80ed01ce044a0bdc159030205640d380a303d9031e063817b16520ccc69a849b0ad61c6444785bd1b0905ee063817b07c20fb421396b915d6051425b43ed84ee2b321f0c17b018e124459b43d99df614020bdc0c702f60f6424d83e12d72166421d43e187b2126c2b5800104ee11ec5db85bd111d0f661ec96b9066609dc5cf43d9884e605c19989771a7505ee063817b093615ac20b87190c563a5a193c3e11d3905ee1998d410b7e07446a040c7864e031c1ec83ed07e205ec18d8b1887e32bac18d8b190876126a1f6c327018e09dc56743d9818e0c9c2488b40818f0c9c1ec80c71c92109c00080830bae5ae457583df0bea0f8642888a512690f7e213856b0105031e7ba832715d6104c063800109362b6438c8e96818f09dc06343d99eea0c9c5a78aeb03a10d2e2a091d2868b160c48b42f78146078c3c742938ece27b2139c00f001606e211dd1d720d6072c8a44141a28a44ec0e29046815342d495b8293248502660779412802f005c11d840d0e8202a404c82cd2eca107c25f4099802e03fc11d80a9002e05041d3827306a20262139c3a727420f4c9784099ab3e1c3c2f68fb9046a0d4c04c813904e6599a163c34b0b6a129a054c76f01fe005e0548e9f1b7e005c11d80a92c823154163841f059a37ec66285c506d25f32163cdbf047602a4b2080171d3e31546ca8e071bf633142e2969b2e663ef208bc11d06060c42054c0170376224200ec5e90daa159a00bc01d0126005c05f83a913d9005e00e8093002e02561d482c6802f08ec08b80ef081a007404982f7059a107cb56811d26ce4c4c00b84dd09ce02541ec80a90b4a1d7204ac2cd0e821a9c35e8753127e01fc9e3809485ef381c11d801d022e3a7c06896411b2a3314b4d88a90f7a36fc6fd8c5507e6171410441419c0e05046ca41178476103400e8093068a00740498117047654ec1d682f5081a0bdc27c82a70d2e0f841ef8e070da236521f0c40d0146025c21b81dd29361d742cf891087bf050c27491e2822f08ec35386bd0ea6045a0a0c3251a29045e7038093003a365411d84f91d3e1d04088811702820c9464641418da25a6c45683250f0e13f469141178bd216ac1d680ad0286175408b84df049605021ecc2cd2d5a5dea1a2d6ad023a134a0acd6db2ab20432089c3450b3e1674112822307a2044c08683e102b10d760f5816d815a5caa07ed84901fa0a640b6430bae7a0c2a171c31b187908ee11d8e0685ab13e434b42c78806571c2174279815e182211dc2791d3e08ea13cd5a904760b1c13c8f23022109e613c82c784763a7c1d9859b17c637241cd95ce8477356411d85a104f2100cb5683311a2909e60dd801c8477356466283ed0b420d740498f75083e100c6fd8c550d5e0fdc78580e12e7e1eec3e08e0106d209143f68331058e0f6416a847305c6345413c823b28010d761f685a117ae107c1ef8dbf08660fc420e81f91bf631543578f0b01c25cfc3dd87c10f7e38044528369048a1fb43c29699058e11bc17186e30ffe37cc1ae857b0e7d0f7e5eb973f07be3802219c39b1b7d0fb62cd8de88597171455641718e325864b4741118e3e5ca400140df8222046c07780a3028500766fd8de90126037c00e8e0702e23314155c2cd086505c619a8c9c803b037c049801d19ca36dc234810f064234ba087c0ad07d9007606f8093003a16d4056832908a1007600e85de81bf007404980df1c0e177c087833b1a29043e08783ab02e1043e08782d905963152087c40b0fe203c410785d302de043a06fc01d0eda024c06f8e3d1b6e0fbc2e184691c7231ec1558ee104121d3406886a709960bd48e384f9270911a618d8d7a81bf17842ef84d501be11a226ac0f10816083c0b787f1123e050c2d58187822e009a0b8c18702e2144a234cc7d187a0fbc8b440df8b8a178420b812f065236e450986ab08d235d444b88a101be4bdc3c497670ada087a269c2cd264e0bc4bc78142898303a411a86d5012e07ca1a5cd1b1b420c94710401d9bd200741a58e06894f34bc1908db686970d2c2da953526c60bf4b20812f094e0aa419d8c8c894f0cec60e41119d4e0d941e981a1034a0d1411a811086970d2c697832d1af50aa60fc82a886970cec19a8cf6803b024c1a5859b003a4d8c662401d881a59043a0801c8597) (q (ReplayFast.packedGroup 6 0x40407a81a104d90b5e2df85c1186109b6002856b0aea040c6af95590437128c07d975882fb3dd40be810126c6086c0d08aeb0bb617d442987bd03ad086e5818adf15e606960cc8afe82fb3dd4080936302fa0686b48800482fb23540d085db02fa06943e896d518b906962ed85f510a61ef461497351ac1068664b8f01180d05f663296d51ad104067ba817d020206841ef81a515c20cb457141a5882a15a40d28b15160a066458741a182022bac9b181d11605062e37e951882fb0404575817d0bb606842fa88530f7a4bec1cf8b1515c20f64582417d884e4d8c57841018202235c0be4101884e4d8c2f780fb02021dac873417d86720ccc608410185ae4f9464d40f5800a03d40a28f75031615a407a800502fa0ea41c7826d0bb606140f68191084604040e4c38316a5040646a8005030a07b40c885ef0ed603ec0e481010435108ebf9825c85a70664666426d800a4d8c169817c8343176c2fa885d1016068434d9824831703d4002817d075217bc39a40f5800a05f41d49363010609b42b580052d720ea404185d7071e0b4c07a818b2fdd03d62eb80f5182e2c2a169c3a915e109b61ac800502fa0ea404182fd0bde1dac38f9073000615ac0dd91df12ce079c8b7914f028e01642a0802d23a64d648d386672b0609b20c5c339065a2c6a07ac5d70f6210540c580f4834b176c19c832d029a5f4c2208b268343176c20a80f506725f4a0c5c3eb19d905f6002930926c600140be8145030a567c38781eb071209ccb49417da6c600142f7818b02fa5a54ad2982103d606e42c484fe831715a49b18005030a160c2c781eb02061a5c0c585d7303617d442992fb1a32345c67693151829062ea0e969f00f206e4a3b800f2abd049617581a50342046421180a3015a0b4a08fc11f024a062a228c851114a24d446a41d783ae2d4a223c33506622c2a21dcb4f2da6357221bc415021d09de62683871aa1001613b800507762f5221ac3bb02050be6bc0885282bb321417c852908a60572219c271022d10861998cf8847308e4b9243bb8a720f32169c2d3262502d603780b4870f0fdc2e08206832b1a2c346806481ab0b342028ea2812b0c9c0ca83bb0bde03541d480bf012a1d9a06ac38701aa05545fa441398020c7c60743bb832a0eec00243e1842e08720a5c3f902950f6e05185f2877717bc0a2985e870f09dc5f543858aea316a1c1c00115d22d640cc8b1c869f0fec2ed89d326da17d49ab82168687034c10b43218aea13e464c414b859210642ed81f90bea4db474b912d11fa214438b87150da61acc3ff876302960d3a0cac1951c060c9c7ba8387032a0ca42ed8e1d18be0f9c70f83fb0e190656193838706863dd41c18385065206542b485750bb6001427c8e2907b60c8497b8d2525ca02b40c896f2832b10640ca849118fd0e1619383851c4a318c1dd857509f2383a1ddc3fb0b7e29e420c85db26da274c2fa88530f7a085c0dd8276870b176c1dd83e10aea13e470883851c190f862ba96c918b50eee2f787710e2200121c3c007064e0e1c6718329199d0e1e003832706863dd41c183870652303c67485c103a10e1e60383870aea13e4665438799a617040964383828a00121a1c08300020a5207cc0f901920122193c1131b0108c641e8f0e82db0dac3dd41678b7e1e0c3ac4113822608c41d483fd02ce16fc0038ca50bb60c9c0c2816d25de0f442088383070e0fc412986fd2ab2160c26081ef2a7606443538749043905b61d4818507fa4bbc1f883d10b0605b49844327800e059c65285bf064e26cc24d4327800e044c0b38231194a176c2df96a3064e2c5c61183fb1a765b447234327994a176c19381992da62cc2193d6a3194a176c3e88c38863315ac081423182ce16fc0e88d8c842f017c292820682cf059c089418b8b7607d20b3cd99028a0fc2063c851114a085a008c0330461001e063800700223a7c6c64011800e031c0b380110316360a008c01103173c8c1f840118bb22cb46ce85bd03160004041856b0be2214442988a50f7a0044b2b83bb186d062e2ec8b2d1a725b4c7598c3682cf001c089c2771761027e30e9782800f027c74f809f0226001c06385d9004631142e09617064e371a089c09f1d3e001c063818a813f027c24d80010799027e003809f02ce2cfa04fc113000e0c64791841307c2027c201932a813f0c6400381131e46104c1f08403084210d439d809f06850f86081809f07c1104e2f794b7092e1d9a1f0c32b18910d0e1918c128633001c063831d1a89093e6258c2530f23122089c0070225062e13b8bc282cf059c18f8b1882cf0cac18e8d4c822709dc567832b179503fe07f8185080a0eac2234007818e001c0898e9f2c2e1c7c00187191bcd0566631831f1851044e00380c70226056421096a11e46027c39d41598226170420d81590002043c041415982b2106c08981f7163a0fdc164818b01065a3c45492fb078a0d2418c83ab1d92059c5a9418baab2069cb6c834307a20f1c127831882b3044c20d8159093605ee2e0810e82b3044c2ec96d31aa1044eb938eb315d2176462e85bd022600041938c5e82270c746144007818e044c0038e9f04ee3dd45b940078226031c13b815903161764003800516ea2ddc2de968f02f65b720acc2770bb200145ef815901050c9e2b596dd2d1d062e0c5827716e6) (ReplayFast.packedGroup 6 0x1adc070405f825a329a004c10700be00242b585691bfa380c0b684a4824338a40cc8e308013041c02f81bb0242170419a8009066a10542ed857509f235ac4178f0e8013176c0088d471e1e5f7c428885325ee1ef400492e4820f008c663805f066a008c190405f80be17042de8c71066a30aa02fc05f082a176c2fa885310ba1ef4405817b02425e5400881071a9905ee02f85db0bea217440588530f7a10549b696cf03760cd4bca800880bf008c0bd805f193e604c66f41698b8216f4605405f80460cd464a400980be004410289cf25ce49e4019814702d2030c00440e1992e334c66680e1032505f620a882e82f7008c6078023066a3002090c29d121d008e01183bb02425a8c79180fb16921cec3d641218776008c04185830a0a069c06280112db6048414c81ed03de18fc05383b082f314142c1846710ed05c631685f682975b4c2e08b3d16760384b68846a82272bbc571831f15c9008eb0b802326c6355c6c9831f1c05008e089802326c6001c2e0814b0ad63a7c1f981f710c235446c6965701c20b2445483c50f7a082c1af835b02e1052e74f8de48047008c9b18c35184e0c7c4874113882e05ec0119363096630d2083c3351e163752082cce9066a335207ac18504f1031e347861d086502063b3960e8023001475980c70b7a170400883590102001c60540c786b2020404a856b06b202040038011012a175c06385f480230d6404080950ad60014759801102fa03d41ac80810226235418d82d6802300147598359010202542eb85f510a61ef4089841926da066c42889d3020e04140be80f5000a06ec0d0831b002231944a8814a80235d540bc982d309a29f400841a188320d6400281bb034230c4c2e8c2883435d540bc8207041227d4008417d86b2020404a856b000a5a8c07a97ff06b200141d483fd0102044c20c818526da06440be835d07a210ba0bec3590102044c00296a301ea06ec20c9841169e05f4469834e81eb0d640408095034215ac07a41a186b2001475981a10102044c2e084b3189903d61ac80051d6606840408113083202542eb81bb13a617d4082885110a64bdc3de80f50636313413b984d01ba085a07ac0051d6603d461341a1800a17bc1d48ec907a210c20bed84115cd03d61ac8081012a044c20c817a810302049b180f5000a3acc60240f582fa03d404093630b82062e0e88cc882fb4d8c0408005028a32540be856b198503d6040800526c65a447598c97180e06941694091912e228497b878903e1020610d8081055a086c1ac80051d660694bf98415012202042ed81bb05ae03d40d081cd04da4b942b4818b0626614c6164313882a176c0bc8440855b0cd41968d1684db176c0e685f504a3170461341cd90ba202c67681cd073e4eea10dc091000a3accb488d51189a17040d2821b04a20664c298e12834b17bc0d28004842f087c10e805f028e05a43d38a410ee502460408359000a3acc0dd8583028a0244bf9821704da0cd40c582ad065a307a156c5bf082a176c21f81791455062e00281850f7a1f1440388a3301a5f541c7818a84db0cd41968d32842f5fcc20a85db05ae068497280f50392105442888530f7a05e467681cd867630ba07acd7f067633ea048c0051d665a440a285db012203d41fc81cd112e22843c48deb06b20014b4888d50bb64bdc0dd8b6318ba10740f8c21d02f34bdc0fc821f045e085a07acc6507863862048c5db185235a41fd84ad1ac102061ac800501023accb4885db030a17bc1d580ad0122069413684152fe603d40bc82ad0e9e15a40f8819108864b92156c3351c1505e642987bd25f60cd470585bf2d8a3bec0bc40f5882a176c0dd82d703424b940c881f10ad2357407a8c2684db23546a8821b30a6379a128d8531c3d086e42992fb1bda07363ac8dea834b5a44ad44091800a020405683ab1d66176c0c28583028a07c40c88091082a5fcc97292f703420cd42208e0a83434bdcbf984411ab9024600296911d66051404885db11aa17da048c85110a64bdc97d92e51bd637b462693151aa102060408091066a0ccc5a640918102001404896a3040607340d2408181220684040833f163502460e685db01225ffc2fb4091800a02441d581cd030a214497b821b084e1054972819103de160c0818451021d086e0d08853039a176c97d87bd043610ecb6b93151699086e62c8759121d06860d08d50839b1c3c002818501220eac1c68ec92a0607341e8835306a2094418182ad062507ae0fa878b03d507262ed85f6834b176c6f69879121d05f69b18a7110a61ef47858cc082f30cd448740f5882a0fec2ed81f90bea5b3c9b688530f7a0d0a069c5db0bea214c0fc83fb01a60d3a048c00501ea024420481852b3e1c3caf683892fda0e2c0f483d106a214cca67804505590406bb380352ac502467ba809102fa03d4002817902065564080857504362d72080c005030a04040be809102f2040c0e483a90ad2546437e936304da0694575985106d6225a0d2cb03034a2b7a0bcc56b02f902467ba8005030a05f42b4810101ea09b404885db06320ff41d481792a321bf41c1821b2da623621c1c5bf26ca614218cc0050bde0c64aac821b0ed603ec45f8384812309b4002818502fa15a408080f526c60e0c1fe83a902f2546437e8575043602421c1cc0705a70b4c66a426d82fa))))) (q (q (q (ReplayFast.packedGroup 6 0x160415140238b061de2008c0df0011001e15580068013009402580092d46008c03a85db04a200442fb8851118208dc0bd8d4880eb00446498c01193618c4579404b89f2012c2ed8009004a5a8c12889b3010235b403a8d6a8103012c01280092d4609444d985db0aea17d442888c11aad01d62c1823080970414012c08100ea012c01285db2da6170420e96c902c5012e02580092d4617bc0428c7f0ece5a8cb07833118410216012807500125a8c04296c9046e31da042c33700125a8c03a8025010203ec57581132eb226cc24985051246060c2d4408189f20092025c5bf0e8e002403a85db2d4600440be824e804b21f400485ef004a020401280ad00120eb403a96a30bde100c21893e90822012c2e083f7027607ac2b4815b01d9012e487831f186900960978075004a012c04280911a66066469440918b82176c06e85f6810b01d40258025025e06ec00885ef010a024411e8767232a05942b48107024102461fb85c10bb637446e78759083a0242042c0250bde1a5c3b3868723d1012e012800900ea5a8c072804b18320212072c0f918d1012e01280110bde012c799825722e20964a988165001618442c184790ece18da025c01100125a8c072869702b1009600480750bb6004420185cf0d2e5a0402583f7004a04040b483c31a3d05a62e085db0aea03b42fa88550f0a15948c683610a6d040611e8331231a1a1c6fa402580961a5c09781010aea00940838d0e8203176c6e783c30202041a012c12f0aea1a1c8ea85830049012e34b84032d4603940ac8c1f063e012a0acd6a3047a0cc4634868702b215d42c1921c82b331dc38c871f244503966248331182501d60118cc7004601d407285d907865b4c57f40e580460024b518075066e2b7a03ac0750046331a03ac0092d4600442f781a72c1e0eb4072858f0bf6060c3b384310806173c20f81a100e903960d380ad00120eb4b07827f2d46008c00885ef0ece10c4201841f0d2601d4799816902b203942b4858302da0fc4c098412834f0024b51802306622ffc2ec83c3191106964c991ee80eb02b416282bd0ce24dd403a9849028506866d797c70eb9064e2ec8449194905f676385f682f72d244198c2c82e34ccc4db416d99be322409696ad1955007623a801c810b1764042416782ce0b7c87541678a9e487a0acccd702aa32a209dc5c10bb607ac0f9815b032251ac1c340dd9382037207cc5db30f231aa076c5db05f217d2073c3691d75021660f81671841012e60a96ad186900962e085db0bea21444529855020e376a004c00900963542004c0090022039c0bf80ed0ad203e42ed80250b7a04ec06d85f710a620a42b58085010504ee02580e701da03e445e856b2d92020a012c0f901da039c025856b0aea009404140f981da00240bf80e70096008c6668afb01b615ac2ba83730106332c66a85a90e8203e409d40ed801205fc00880ed0b7a056406d85f910a620a40b68583010b50847e285a3089a0214268415981da16f4073804b00462bec2ed85f510a22294c2a88c1010503b600480110046012c975817081cf012c00485ef01da4bac07386c50ee205648f840e78ad615d470980e71c1903b6004817f282a03b40b680e710d105b600880230096002497581712c4e05b42fa885325f659f46f64171ac4e33346e28e190bb6135a0b6c5d70bb6333a0acc6b5080d01ce28280733069012e0b6804b002205640b885bd0bb623e444280111a8505c66a3895d1aed05b6025810580463252073c17f1f8a05c4a0a845b01ce1b52025c17b0bb604142de804b002205b41998b3882f7012c0118333066a2c020b8c17f0b061414109941503de07b41e480e7012e0bda082c1050012008c008815902e2176c02594211f8a503c0bd833312ba2cf20bdc3eb1bae0e54a91825c80970414025800882e305c4025c17f0b063f14a0a804b01ce21a436a868882e30ccc57f410580124bac082817d03a24bac7024105804600249758105002210dc2df85bd1a02375a082c17b2fc617bc3b580110d8a47c408286b502e105f62df882082f70cd46714171996e1c642b582ec82b34bac004414b997626dc193400980460044004814b02b217040bd8c97163a35846a285db02e105ee0118009029605640bd85db2da6176c2e096d103ad05ee0088cb515f618c46664163821e2d220acc14b001230a4574833718c5052e011801102b2052c46b8333193618c4649414b82b2170400481630022052c58c817d0391052e00481630bb605642e08011029605b60be85f68297176c0a54163804600240088af7106a601a0acc1590666309a0acc00915cd051e25a97de820315d46e640e1affe07446394009801203842ed810118c6359c1e18e16820304040708009028e05646b081551a7105662e085db078627046ce414782b230da083c5db0b8217d409680dc8203051c08380e1001215a42e085db02023584787986f10a24bdc1b597670a7e358a080c5c105fa176c09785f701bb214497b976710a61ef42e083f7070e613406e8100828f002407081070b82176c2fa88530f7a214417e812f0022051c0b18d44828f214c3de885125ee170417e812f07ee0e1cc2680332ece04060a3810082c70fcc40d975b02c6057c080d2f703f210741178100820f002462640c583520312070c0090046301c64b85c1199a) (ReplayFast.packedGroup 6 0x77434b97eb0502143c12a811704d9014e1d483ab003601d49ac805307b60774a20963f2fd6047433b97d880a705ec16a80170ee2034c38f92d9054a434200dc5e900ea025c0d481dd03c21b540d1823509f2050c144811d00a64e1412595fd0d2e057400d815e80a7005c0ee86d5034606a411a809900a60bd4477864d0aaa4dd4475829307fe0ec204cc4050132094cafd97f484c31a5c13091e8812f025c03a858303da0a7423a8298853b160c4334293899e0b02144c47509ca0d3213cc4db0b71025e2f48075015e025c05683db293607a428696af306a15841aa84730e3900462c1801084ef0f24b7e40b5855e02d2118c489101a210411840018002541a136c001058d005e000801681270004049426180020a9a0a8c00102a109760008e3684b30004a8d425780022962128c0011a79093e0008db8849b00045b24245800238f211ec00116a908de0008b5e846300042be42298002365210dc0011bf5085e0008e088427000470d420980023312103c00119a108160008be283f3000471141f1800238520f5c0011c41075e0008d4a83a300045e441cd800237220e4c0011645069e0008d58834300046be419f800235ca0ccc0011ac9064e0008d7a831700045ce4187800234320bfc00119ed05f60008c8c82f7000468a41718002346a0b7c0011a6105b60008c6082d3000463341658002349a0b1c0011a5d057e0008d2282b300046d64155800230f20a6c0011b6d052e0008da0828f000463d413d8002381a09dc0011c5d04b60008e26820b1fd499f4095812a0412092d073037a453a090c2cd2f6e4c9a08cc5cd261a012a089c015098a04f2088c7430e8a0192087c6490931042614490d681fb0f1ca9c40df8bd21552060c0010221023e0008c5480cf1c8416e82df21d100b60768001005a13ec700402d800213ec00b80df05b204bc3b5810f0432044c1ca812105fa0bac08c8067024a034c38f91390286169c2ce90d124ee015c19681e103b64b348ad856f005a023c3c6879b0212030407e41218002005c090800129320c6cbc68db88227000400b8ddf082e14d46e9410f8002005c089810f18fa30346378260821f105c00083950e32043a090c00105c5044e00084171bbe311c1ba9656810f19ec043800281bf041c27d80df0002105c6808c75265e38ea087d78d0616339a06fc001082e06ec6ec8a371bbe352c62387190bba595c45488af0f7a1f3c08780df1971043e1fd85c7082e0f8473b4107800213ec00b400d820e00347af92690e624b52083c6fd10963d7c95d873724d504168ed810523c9012e02580070d8e0b6a025d2eb000e0b6c2c4817f0a0a012ca1241058e5a000a080c0011be503e6000829281df00045a540ed800237a2003cf75000d031e2f3829e800f5a8c00385cd25d6031a003c00701cf00046df4007ad46340400340e5914a59e2003c00101ca001c70a80010b8609849d540e5a5d600046808e2281c3000430640dd80025c8a069c0012e51031e3b496a8800f5a8c003401dabc21092004c00113d9001e9b78294800b164c445888d114a1fe4b3d876080030074002800900021c7c1358009000e126a024c04905b502c65a78eeb168d0256991800281235f9c6b040818e82173c145403586560cdc19e8cea803b001c002401183de07cc04b8298800f13e40088009003a0aac0038cbf0b82107408785d90bee21444608df0803b004400e8d8f02aa37ba00ecdf50023004400e8009059a4cb41c788d1083e176415580070b8215d401a867f0be221543c2873d0e261c64661811d0bd25d3ca2340358bb21704073401d8bb2002400882ab000e17040dd8575006a1a0c2f8885110a6217445292fb1016020406e8095083a615476880d31b8638143898091049a55640a682450a9601d400e8026812b17040708008810317bc3b7800923d21a5c05880c6806b15d42ec80090556001c2e081bb0bea214c42e92fb101600d406e8081083a034c705408199a607446744035800e17042ec8009055617d442987bd10a2229497b81bb025e331c20e976730aa558c01a8e03028a370202fc5cf0a62153429640118022001c0dd812f0aea3a7c02f85d90b8210749b689d30bea043c428885301021ef401a8327025a370202fc575000e17040c98cc68023176400385c1037604bc2ba80110bea214442988a50f7a017c20e936d13a661540408035064e03940968dca806b229497b85c103ee0fcc40d975b045e030c019815f0069017e2ec85f510ba202c42888a500be5ecc49a80950295017e02f8cd281cb0c9c2e08146806b067c01a40e183163354aba8cb481bb001c99097b31bd9001e487800700120ffc06e891f01e2083c3cb814302de01d40c340dd81c203740728c3518b205c4b5840e581c2037400385ef064e1d9cb0780bf07520c9460940e181ba002422c800681bb243c004964101ba03840aa8c3481bb00240039641059a107c06e85db06d221447878c5081c30024b208c5081bb590474f8c04800f00249b78c4d121e001c06e85db07d2314478784c910b9037606e80090652037c60140dd80120aac6024007921e001c06e80e10bb63c3c42992fb1dd63162070c0e101bb0f9c62140078012001c60240238bd6008a06ac5e70939024607780d4810b07f4114408186b2025203ac0e90b55012e2e8886a804b)) (q (ReplayFast.packedGroup 6 0x674061822d0c1e0062154c2a92396475414091bc8463089434b809903d2078c15582ad03c6026411282ab0d2e0e940dd81e303d214e4118809903ba180c14542319dce3cb479e82311e710ab68ef91c7054a47a2155c045043d0aa6154828f054a46e2154d1c9051246ea143d1d50a7e4592112c4f70131064e2e48550827f09541298c8e81c3078c0ee80990bce08941e383d100860ec41c58f090e1e1da2057c13f29e5028e45397f1050d026607080ef01320ea410e817b03d2078c0c9853301463d4c15440a383c607a429980a3015e53bcb1f419382f6026410e83a92a6203840778017013e58fc057819327650aa6a9893b28133038407780af002e0262070c0e1025e5a8c06e40e181c20ec2080c48b02010a9e2468100854b122408042a38af60402150c44f02010a7e2b88100853b15bc080429b890e0402149c48502010a3e2418100851b1204080428988fe0402140c47d02010986231810084af123c08042558d0e0402129c683020103e635380f8806f09fc01b420b8b9e082a087c671021d012e097804a835706acc15411182220f8a128cdc11516359a0d0c73b01065a94081415182a203ba073c08f0412095c0d080e6835b12e40d64087810e23a2127c2cd07fe107c1f2411d91b6318a044c0890201045e08e8116849b45dc92f81c5212506de0fa81b70125054e0a98157028307b40a0420b8e0e4f6a0c6c18d0415091615c869681d3514c074845e847b005c06941ab8356172c069421580e2136c08d847882d704040b591c6840b1c645a441619f7a05843d9417193ae4eba066c171042a081203bc0cd00ed017e387840900bd00161cd85730e32177400242398a0a52b211bc6e523d108d62c68092845f109c3b84227845e4b5c11392e0845f08bc3938733259908be96c87292579089e39692ca839b178420e92f7114a5d9c3b09855054105060a0809282e305c41ce8397039905c60b88393030d040608084fb044e378c080822f1bee1d945a282352c8a37d41958d8e845f37d411a82271bc604041178c4f0a9232fc20090592c2607ec5a2962d1b1e0e9420f932d059a0dbc97a81ff26de0ed413784f2846b2d146a983371be908be1fd8b451bde391c3e288a30caa37d2113c10109f637d419f8b44843f2d9c22f421dad46004406e4097812e093a06ec075011e0824077813d2c5a0374114841f0436038407383f31c8e0cdc3dd860b034d084e2e6943525d25bdc035822684171c3cbf641f98046020a0bac061260a05d203ac075018107ae1cd8dc083a3100cae841ad85761a5a0c5c1ad07360e640c541ad830e0e8c0e841ab8b96005a0c9c09f2871063e0c7819330ca34aa0c9c6ad10c9063e6fe8cf90d6a34ca0c0c1470a3905d633194c482db15fcc1a4091819e024406b8c5c828f12ec02792fc825713dc1d2411b8b92500a06dc0db03260cac12840db866e04f2067c0d901b6309a03ac0cf025601d409e832b0451033e03a85eb2e72037203ac0ef005a37f40778e9f00ea046c0678023012600b46e0841705960db40a340fd802e03ba067c0d3019e008c04980d31d3e02b40698e9f025e01d420b8175005a005c0a3818f04ba12ba052c24905e63a34bb8891880eb08f40f5802d805a3a7c9b1815c805b4d8c0fc8e9f045e00b410e8180805b00b40fc822f18de3a7c9b18011012608740f881cd02da19541fa816111421e241058ea706ca034408d8075078e0f4c14d814305e203f4052978e805b00b4067c07502363a9c1b283d3035606b414d965f069900b674f81f926c608bc0c080cf01a200b410f8d748303052c0f882130a0605b2067ce9f26c60d9400b80cf021a0924136410d880a0bd42a182f0819f101400b814f019e002c0c081b4819f0434067814300da009a117c22f01e20ef408d807506ca13e40a1829b014a4e42117cf790b3a03c41de811b0941087e1948096843b0ca4114421583a20e440c541f9a6c63a7c00b816280370fec147801a83ef0ca4154401b8bc2006a0f0c21524b504a62e58128837b459c83581bd2291072602a8cce828305040e481bd0396458a0e4d06703824152074c6510c41033e16780e9019e131c43141a199020f020ccc6051379063e00b824482ff0f345a441698bc6161c3c8403380660cec198819882bb05740cc832904a1058e0fc8329049d057e3b388b082bb0c7c19a814a803707dc355801a82ab068400b81c8829b068c0b996ae8277000c38c873a825b005c3b3411d8986326c3568ce0822f063c66f40f992923d6c11b81c90d5e093207ac197198d00deb8a80f5001600da07ad7152f224f7c733828d1ca5034e07080ee81973dd402540ad83760962029c0170ee100ce0b8817f066a058a016c1550652051a00dc3fb0caa07546ba889700664bdc117821d09da087a008c0530022135401680ad0036034c065901f271622ccb3640cb81a6101426a80ad0022014c00d801701ea0b3408e83470eda050c068813d019603e409d8169133e04b2065c0cb02f503e64538637116655e207ac05304d9034e00d80f4815b014c00b80af015a02663b882608023006c03a8011003601d40d486d501460d12029c01b002e5cb200dc01b00a6005c07c8e390059025e0a686ab02b1014e00b83ab07521dc40bd8053012e0b5411c409780a60eac1d4801702f61dc403a80af07b6) (q (ReplayFast.packedGroup 6 0xee15882bb0c92190c322868d04fe0b2c01d823f058a42b484590c70c7618f444387d320864c14a2584e921950b2e826904b2092413c034803d0c7618f43e99033260a512c2749050847f08fc16542cfa60a50f2165c2b105761924321861504fe41dc84290a901360afe3e993050aae0a8485584e920763e143338883215d0a86370869d0602198c36b423f80760ac415d86490c5e09fc11f8457101e20649828781013641d403486691f0a512c81b84e920f908fe346828105620aec13f810709fe08fc04d87d3260a0a84a1e908685430ac415d827f0c0a50f4846423f8576192483c82258c0a4202108c06911d90466370823e81ab005c27f40498d1a13fc08382b109ca138c0248189025203ec06a40498b92139415884e30d1a041c15082bb0c92191c32186450c5e09fc02482bf01ab0c4448982948093136c27184e5074a17940fd811901260124ad0889b0a2a0844974840b2b49012618883a5071e0a5420582f307a60a8c88d80490112421c85a90b7207a42e4112907880932cdc59680d500920fbc7718af4857f1edc25d889a820f041c27d82be8593180c2d642bf89ca0ac42718311128208a2083c107057e0b2435584fb042d0b2615d86470c861a34104414d829a42a414090b4858f0a8c2e181c38e02070a162d217051a41fa15fc4fb02790ab60f48d6084fb608c978425f8c0a0aa212dcf391e5a040403b4249a51249fc149909e847b1d44afa420d841a08f4147829b216908f685482572539016e2f1935900b6237a106d0bf256e0a4c9534209a0d646fc14691cc83cb41cc8e381d3851a474a0d1d0c9255e0a3494a418382e642d484e82a5217d05ce0b9928704ae4a3a0b9c2a702024ada0b4c169215242d4140909c82d30534943829324f90536080828d2539051e833828f20c901de834807720cd036e86e90d9054a437a016c0db005a27bc20f870b0e0e0c0c31340db81de036c016c1d3045259fc4f7840f03f61a94166823d0e82107c12782ad0de607941818f1300c9006e016801b04110436068815b0492043200dc08f002e085c097841d0036086a09bc0f1044104260b382931189034e1e3948a81932af4bbb40a1811241ca04fd0c3054a428a03bc2a520c5014685e90c3051e42c2025d0650502418a01ac04b055600d403b83ad01420144084800280a3014427b810480a30eb438f87eb04fa1fd472b812f2c72014404f825b04bd02860258035075a02fc3b282ab0142000c38f87f50de21c0ca0885c90a0a225433681851f1614bc9c282be8143012c01a83ad017e1d941558713019202841d6820c814306c405040c9825e1c6408140a18c8a17241bf8243088a138201ac04b014205a401a40a18096032413582c4806b01dc01a804b26de17241ff80c9055604bc06985e3048614140d18137085e0f4c1ea83d7014216e209bc04b0192034c1bf84e50a0a090c2e482ab0132076c81781830a5e1944ace40c980ee52e402582ab025e00d4a28968d0192027e38f81690bc61724282809f295a3bd2064d52928fa1d7c683409f8e3e1414b06936f0b9205a42f185b9013e0f441e9842b029a02861ff94ad2a760bcc06487b70c71027e38f85e302d21fd41ff92ef085e504497e814703b605ccb2180a108e2060203bc04b0556107c977986100ee10bc1e5809f01a604dc3fa968d28221a6209bd37b06fd027e02580770556027c34c810900061c7c08284ab0975042699291b30e62476a04fc04b00ee4cb4b51841f30c24bbc155812f013e1c0c001820d267a02cc07d81090e6204da106c003041a1cc439791d480ef0eb404c804b083e618497782ab00ee07b42e481830b46027c38182c706fe139427181b106f90b1e025986101a5060e97e80d280ef076c16381db075a0264025841f30c24bbc15581730306034c2f182430fea12a4a088f4700ee0ba2163c3ad0132012c20f986105561bf406985e3048612ecb2187f52b3a139481740d3825e10d2025c12f01a6012c06e42c5825e1cec08180bf0e3e61841d68003083e209a003c00705b508ae115906320d20a2483242ad881a1d44bbd42ab8b0616340604137a0ce04dc86e40778b921414b2180770b7108c6631832b186d00d601a82311a7e0cbc6834231863a0c8c67c422d845a0ce419e832f1acd08b61168337067e33ba116c4211a3908ae11591bd051a472a115c29b054e46e2112c22b0cc6277434e87e10fd21bfca96412d825a13fa0f4c1e9163e0cfc6fe41e989f6067a0f0c4b103c249642a0926483c314f40f0419da0c246b40e2915c83375a8c049413f8b9a001cb1d82da81c309648db40af897a0aa204cc09909ee006604c801903c60ea405781690bc603844d687f528224bf2070c505015f026427d80190d2e02640f4814902061c7c14e80af0e324aea057c25304aa345a051c2531699006604c81dd044a0064a7980af01c255ca00cc225011a006404c81dd03d20e9409f8f3d23aa028c14e8ce319160cec66740a38b920a2a00cc225046200640518045013207740f481e328a6117c2e481930c2a13ec0d0890d010e532cbec40a3808a026403884fb0171006611281e901460aa458880188147089434b40198462089404c81dd03d213ec15494170006020c14384e5003214fc152915e803301c405c8029282e000c4539163220e467405190dd0336) (ReplayFast.packedGroup 6 0xec3238645253204f439b872a823300c432186450d3a1b84330813d1b82094436b84fb11663f3202bc27f09ca138c09682b3114e01f402b90a32422448494b8135005e0c1408c405789b6138c1d281490dc24b7c91490cd226e4094080813500ae4b1c0f380adb10602b20a4c4db027a13ecb7d8b4d3106238439b81de825b09fc1888aa3025a0524904925324a20d8c16e86e11a7e2a2c6e04149829205343318266829b099489b41498fc21f8c9c1887b0dda0a84914412da476448494b82a111022772094c6110c2a517410840d3a5620a3486640678d1a0e9401d80310c92191c321925724e23ebc907827f0dda1f4c2ab806705664254146810124ba499c27184db114e49ccc4186e10279019e91782a124e6138c2748224808f1384c19403b808e18143228643007600c43fa81a480771a3409686430c8a00ec02384fb00ce06ac0c4862102521d940a48031036e13ec14a84fb01f65d64069826f0299056625d9454829b0a64438414985660a54069c3cb078e034c18740678ed2011c27d803b0d1a00c432486470c8619143088615097614cc39d871b00ce08fc50480030a7614fc0a48363029a185c8b5414982b24624a76905c80cf00c4324864504f9011e3218645008d00ee32186450076011e3b381d10edd00ee01d80310c92190c0238769102a13ec018868d01f200d404982a32359011e27d80310c92191c32186450d1a06243108149025203ec0338046857f132c17082ac80cf0f2c1e384fb0566019c15682bf0dc20a5492a80d389d2034a15fc4cb057e0c3414a423f8ed220543f2403b806219243218645007608fc09e8605027a0b1427d8b4c858b1a341d280310c92191c3228047027a06c430891a914120a0410a91aa857f139401f90f3050243d20acca090202461a01dc0310c92190c322823f0d1a191432382bf027a13ec5a682c50076056427287370fdd00ee01d84e505d10b1615f82c506c6192439b918a858b1a34322864700620afc8e1813d09f62d340d883a50c9219143088a09050208548e742bf8c0a04f211fcdc10356608c9788768844b4974917920f0c7a447a0f3c02f0d72562a083c107219d077e86781012531056602590670e560a348e4404b8096040414991b8829b470c837810123b5011e8d69061020246a201dc0470075041e94c828d256503560ef80212add017602e829302024a0a02ed0b10502428a023c04721420a048564049851a4a92023c29302024a0201dd28b25420a3485c40318c860aec02380310aba00c4023803b0562190c2718049060a0bfc92640498076139415884e3062201741c786450d1a1a0406a8107009213fc1d683a70522024c59482c7166d03560ac84fb166100c6023805d00760ac415d864904fe0354018905d20be1bb4983814c80630354324868d00624654096c605025900c602e803101aa09fc37687d30fb64c1440b804700ba00ec158827f029a08948d3414d8c2218547c286670fba000a06ac04700ba00ec15886490d1a035408081352316467416e838109c6476206ac03b008e017415882bb0c9209fc82e905f0dda1f4c98289dd09c641b2055c4e3258d011e01d80d50156011c27282b10c9243fc88082dd07024e5a06ac4e50c86442a055c05d0076139415882bb0c92190c13f9039206e40fc37687d30aae138c1509040808f00ec27282bb206a1a3402e8031020200ec27282bb0c92190c13f90ff22161fbc37687db102e011c302911280bb00ec272864700ba02ac02e803b056219243238643237e461c8cc82dd0702138c8e0405d8576191c831403b80ba191c01d91b880bb191c02e803b0576418a02ec68d05260174323803b0c821a3406a876700bb00ec15d864721464a0c321864700764a5401d86490c8e484430a868d0c86191c324803b00ba09fc017863b0fa64c14494884f224213a494b405d85620aec13f9235210647fc017863b0fa61f6c9da879324760ac491882bb21060a4c919805d04fe181409e86e1246e220c274923922321994af5846d037614e44df403b85621924321868d04fe00ec1468031029a079c900923f0dda1f6c40b9241044b181402341e7829a1a3401d828d0c92190c13f81e7044a181495889290fc24e0c1174225807600c4346828d0c92190c13f813d057e1f8449492ad044a08fa15fc03b00624d6c023423f8dda1b8490a41e7829a079c3f0935b270608fc302803b0062011a11fc03b0d1a0a34324864304fe08be90d86ed255d079e274868d00760a340f3822f0fea4ad2117c66710b244a20f3c14d007600c4346828d0c92190c30a827f0c0a220c0f3866710b2445489286ed044b1f6c40b804683cf48648f7912705ba1bb417f81350fae03bc3f98017045e0d020a6c68d00760a3408082b105761924321861504fe053491e92130dda1f4c9828929253e13a48918f850cce220c951403b85620aec32486430c2a09fc01d9077210a42a415f86ec808f1a3431782c480770ac415d86490c861a34317827f050200ec11f908720ea422401e86ed0fb6205c16282bb05621814846403b80760aec32486430d1a1f4c407804720f641e40f382251c9e23c409e85910dc2147ca0184dd20f9011e15d86430d1a18bc13f803d099a1bb4ab482d9116a3d0485a9031008e0b1627f810708ad011e02384fb0bca5a0a11fc27f059d)))) (q (q (ReplayFast.packedGroup 6 0x56000965526de00141d988710126004c04181b30e3e004600d871f03661c648bc84d9067e03d2004c00900020054b2a936f000a0ecc438840b002600b40088027108a0dfc336871d0e06082c1348620805b020c0d9871f03c1009e00080112d1a0dfa008c001015e13dc0084015800213dc00a401b8e320d5c8bc4015800259549b78005076621c4049840b0e8217340fd8011002a0c542f28047003610e4974401b849a028c0449091054a423a00ad36f076621c40498741001211dc000936f081617340fd92e9033a13849c640118002102c77480e880130664000400580024164075932d2c264dbc13180010026584c0ad841f30c20024b2a936f0126204c4c484ef00220b6c66480051965004600085cd03f6178c282812b0b710026000800902464cb49b783b5083e4bd4000905901e603ac996841f2c2659549b7840b059a02d40138e4d03fd0026000841f30c259545a780012caa2ce40009655168e170cb09815b265a0e3c0fd8701113a0d2427b83a5049d00060088009002a00b40778e45003600b40778053003604f40478033002a000401680fd046e058c1368d75021a075200dc067027a00b400d80ee80cf04bc01680ef01fa057c1e98015080a03c41078379117500ce008802d083e03f40af4015800204f401680ef01fa097436291e109f2094a000c015000200cc158812e802b000401982b1002a0382019c02d01fa1d9c0008671002a00cc087938f2a1a019c1da83fd2c2a5822033d8690f8e062c0334033802a00b407780690066033402991b6806701a400086710d2222cc019406984da01a40008671021e543493a803280d300541dc40178d2e005c3474015800219c400a801701da1a3a00ac011005a03bc000821d079e19c4a479477028600540058f02801306240044001800201a415d813480d30234000c681027a00b407780fd01c604d40348001045201d42008097056e04dc06e831f02a9037609e80dd0b860c7c0cf40dd875a024c1d3838f01ba03b415140dd827a070c18f81d6812f00b409e80fd02de059409086ab1eea00b407e816f030e5e2c747407581c605ec0008135074e037403a80e6800301a409e815d00d204f401680fd02c604d4034838f027a01d404b86a70292023ca558897114a00040a5969b040d000603a8001095d0526321802d01de102c078814d2b26083a04bc76f029204f48f88329012d052609e944d03e101a609a802d01de054403482b702923adcb394149805a03f410b81a702a204f4356818923e101a603a80e302fa00b407e816f026a0e3c0ac969911524bec0c481492956023c3fe8068831300b407e876682b300b422a80ee82a3190c01680fd02a24d0c36086a32d6a00420a8c02d01fa5ed4008414d805a03f407786bf05a222ea0a4c02d01fa05bc09e86ab02c9038601680ef00a60382025c04b20ce472414691ba826b0044097c02d01fa5cb204bc02d01fa025a090c02d01fa23bca8640e3805a03f43b380e280d300b407780fd0eda00cc20580f100d2048493940ed805a13e40774067805a03f4362825d24e10046008813d043603b412c806701ba0fbc98f8eea802300b40778011027a03b419a81a6825b226c00594a881bb00b407e821680cf01d4033402d825e05443b78767005a0372064c1d9019100962e880248247066c060c4f7011100161fa8701000900b63b2812f005a03041bd82e4805b1d9409e812f02460cac0164123825a1af43b2813d067a0cac3b284010452107c09193fb10260b34181937902f6009e422826f004d04b63b2813d066e069a094c40d2cc61d6c09c86f110b504661168b1b088e2d32083c25702024a4a04fc09f217903e6011817e81a745f429f92b4807701b401d40ada4da495c144925c80d303c420583b70852340c1074067883a105c10340618d2e005c9d6405781f21b148f7403d814e031a01dc5c9016e275c2bf8908806700cc09e403181a64a5a00bc03b006202fc033868d074a00ec32486470c86191413f8017252a4b74913803d2b161f4c3ed93050f26015c89a84e509d2068c95792db0566551c9274057a52a09fc02b81a3255e0acc92786691f09015e7a0827f09c6136c96d89dd249e0acc45390c9020257ac05692c2802f04b401d80670c86191434686470c9200c402b801703a641ca00bc069025a00ec03380170c86191434686470c9200c402b827f0566469c8ca80610dda18f43e993050506056495a4069825a00ec03380170d1a191432186470c9200c402b827f025237f426581490fa64c142ab806909d2041c159803f21e20a8487e41078d1a00ec32286430c8e1924018806700ae005c09681291bfa132c13f81490fa64c14034813505ba13a42ab810701a60d8c08c91d2826b486c877828d0269052611786ed051a445c8778135807e4202094c03b0c9204b413f86e102521f849c186ed222e13a49144129825a00ec03380170d1a191432186470c9200c402b86e100d213a40699229007e244c15f90fc80d300ec324868d04fe44a488b828d0dda41143e982b3276a44740348283025244e2096c03b00ce005c34686450c86191c324803100ae18bc13f929924220d8c16e8241025a1f4c3709305252e04d42749120802f054412c80170022097209ad28304fe1d5c27d84bb020609847c2923b05660174395412d80ce) (q (ReplayFast.packedGroup 6 0x46c05b8009003102de034842d11d61b1200cc7691172514c00595f3028219343a880ed00324d8c090401980e608f4283801902720a5200cd3852be6514c00c87470ea2193407680b7113104ae85d92bb05364a8a05bc2d9016d006632687690ea203b400c411babe622e40db40b780521c7c00191db2316451437583670e0900fe00b88ef0ea219bc0198057007e14b2010c021275d019604a875100ae00ccafa820b0d761af403280b7007e02ba05bc66f00ae02dc08cc14b00ed02de02b814d00ed025602b8e5b11321b143a8820b016e1c6c04a406b80ae0aa401fc509001a015c0308e5b002e23bcbec87510eaa14cc025806b007e010448c403f857200fc17840b58066015c0128b2129590036004800c80330a7439d400d8d2e006402b800d015e136c01980250d4e01fc08c80b50ea21aec35e83bf012902d63b480b500ae1a5c00c800d02321a9c03f80af00660e9403488ef0c464d6401a8047028207cc1d4842b2bc22c241738d4e82331b140348118801b003405a801900ae1a9c9c2807f02561b14034811a825757cc0db812b085a1d543b4412ba8a65344af981b70c9a0d1c475818d02b1046ea29800b2be605040db812107620514095400d874a00cc05a93630032003402b95f30282046c0db94d10c9a4e1401281fd02a6137c293815b0d8a01a414a415b82b610b420283b082b709dc475838b02b301a41d841538c9a08ccbcb92e3035e1b0a08dc1fd09ca011cbcb92e3035e2262006c0230d2e015c05784e50e3e53a4a8887690ea214cc0ed800c816b006402b8093023602d40a980090112028a05ac11b016a00640198057074a57cca29800f001605040fe814702ab13840da41538d2e01da08dc09300321a5c02b811a816b024c00c869700ae02d408dd06923aa072c0a595f3228d02d604980190d2e015c01281470012028c26d80891c9601dc08d95f328a6145c05a80210281006600488b90066015c1d281530c2e00642d98155008e20dc477415591721a5c088401982a6185c02b80bd0032559c019824682a702f400c88b90d2e015c0f796ab00e20aa20a8d7d90a0a141c28d94cb0019053612b82a701c1052e8ea81012379051e0a38257053647220a4c08d00e62422089c28d216d03be94f8249020242aa064c07500e6018a059c0f1019202cc05380ef0a5607640894143811a1b542ac813f84020bea09bd103220e0a9488440f1819204dc059809d00f2023428280fd03b20a641d29395040219e4078413780f2141407e81d910cd032609b80c8827b19bc00b40c9811a01e400480730a0a23ec12380fd019202e209bc08d00f2002447d9536822702d405b850500f202340628a6305320e9408980ec82570234095404d811a005c082804c826b141407e412f802e041446e412b80e608e2094c8ef2a1a02cc00b4123819a02dc33c8702824309cc0dc815302190006094800082370b24000405b80b6000201ec03d000104563ab8000807700ec000411184be0002087c13f000104360c9800081fb541400040f5846a0002079c1cd000103c610a800081df087c00040ed83020002075c11b000103a61098000818f031c00040e7887a0002071c72b000103863208000807f00fc00040dd8f220002066c243000103061bf8000817702ec00040b78976000205ad2fd000102b61488000812f3d6c000408fac6e0002046c5e3000101f62fe800080f3161c00040758bca0002039c5c9000101a63b2800080cf13dc00040638c0e000202bc605000100ce3018000805b180400040258bfe000200dc5cb0001005609580008027081402b40118b160002004c4fb0001001600280010816173403193f2800b0004b2a936f000a0044004827b075e01bc03e80150026024c012802c802b000420585cd25d20004004801500fa01e4282816c802b00040bb859480230004004827104de2114002965526de102c166801303f621c41d98015003600cc2d785b107ca0c242a3850d02ae143c39280108067000400980050036002413780330e3e15fc00080090816004c002826f003600cc38f85e326de173403397690abd019e38f800500364dbc1d98871108a156c000965526de20ec0ce4033800259549b783b310e2102c2e69769000217340fd80110bc615842b38585074a568200dd36f012500569b7800904de211420582cd07a20f7408a8014802300440414009a6de024c000936f000a0ecc019801b00260024033960d0365002600280090ed1019eb35885f039e071c82d40539202014cb90905a80a7072c0e2913c80670004b2a936f0126006c002801310e20ecc0138025804a03048304025800206cc04183b310e218141ab917a80370004b2a936f003600942c580bc804b000400d858b0002211400d965526de102c16685cd30e602dc188830d00e24ba4004800526de148c43883b30db64c0c00b80ac803700149b7887100020024b2a936f0026006c422803300a65c2c036814f004a02da029c0010066006c422965526de14142cb40338002006c422965526de20ec9b780050766000400d88452caa4dbc002803309ee61ca019c0012caa020c009936f036607842f285cd03f60c44a2a86d90db61374088401b800259549b784f701790056000840b2cb10026000936f0026002400a802700365c2c0a796b6804f15fc000401b80e6) (ReplayFast.packedGroup 6 0x13e85e829b254a3ff400483a509ca19e4035912f0126229c23c84e3248e4b1c32e830700b1007e003802522de007c028825705264aaa00fc04f00860e940358077270a229c037827500a6095c84090cf003e414a029d2d7244a007c8ab404f9cf6095c8084007804a010c029804f0546010c00490bd257a0a6c04492a5169a3a4c00386df01550096004805d08c2009406180530a56219c057829f00c9030e02e8009018604bc05b806580ca041496640c380ba00248b7853d025e02de05c808280bb00248b780b7027a42c40e2812f0172020c082805c8173004c04940b7827a4a9202cc059021e1edc87d81310186042c3d0950a80f301cc14540658a8214ec8c04003819202d40048057010601e406a804500ca33cca2a8002816b0aa402b816a816737f405a8dc0815f020c05681028153002405e40a7abf60bd2051c3ff044102560338016810f0774036407b83b201b203cd07323d20a6c8e9406d80ce016e02d80b3282e002415580711136004c0418003050e094c1f6405b80b6041400482ab002601b202dc2ab0012004c02d806d8ac6021c041405b80b60aac088889f08be0aac433945480bb034c952405b85560322009c2ab002500d638c8cc2803314841154013802600640048035169a016c03680bf0e7601a438f8205168e017403c92c5062e47bc3558b4e80f31b8c37092bb025247ba02ec0670539004e00c8009006a01b4996805b017e1c7c009401980ea017400c806700f2016c00488a7012a02a202ec05b0e3d006603c805b0032019c004805d006a081200cc07501ba028c03d81ed0012005400c806e80f701ec272951080f7029c0ed807b00b6019c09040a78146016c0fa81f3009e053c03d82ef0371028e0338079001200d4051805b0e3e081494890c102024aea03cc07900b6029c004813a8033049c00c40a7817e0eb404cc0670d2d01e6033810480b701e402d8067011b1414026405b8166016a036c3ad0131016e01a8009169a01b41d483ad011a2d6c03c8b090d0a141402d8d08811b01e4057812300da01e40ed813480db01e40f981a9002a02340398505027e0d12007c067001d00ae0a3906923aa0a4c8e5400f80e60aac047800d2b3e1da4155818507524c240f7806d001e0434177970e801f002400780a700565c9c40140b58b8a0582054c08301ba040a009c0690025027e07480410c2e61cca74409d804e0522024c0492205026e22e8ae881170bd404540958e3e1c6402ec05d0255022e0b38b1a80ff436486d828921bd01961a5916e805f01143fb402b8a0a009c039808d048e23ec05c400b80ae41ca003c0070052002c106805725a60a6c957400b8016001c104400b8c8e002c01588890476024a015c00b000e00a4017959b00124e14af3802b282a1a5c08482f5075a2c6c06782ac80170aac291864719e6003c00580f5037a009c0da402fab364382014c0070052083485a90a90012041403991ef018214ec0d0402babce06da014c0572191001e003813d089a060c0178f411cda00a403e84db0a2a0192014c02d00f603d401581bb005100be15391e0800f001c01790031f86191c222402f800e3d0426d807f01d63d0403b938509ca138c453812d050a01bc017407f800e04f4947402fa44244c4967924925a245544ee93070135001e7a08007213a39b401790c700ef01d426d8526805f00bc39990b480df01d426d8518805f00bc2a9852300cb06f407a402f8d02229c8448e6d1e824e14291907b050a413c03985210a2201d427890c70b7240fc04d84eb0fa605d486240079e82019400380730a2200ae03a84db0b59001e032800704ae3fcc7a0807509b6146411d400784ae1a0407a800900de229c054924309ca138c8958093270a4afc003921f1f2e1f843f39383005e1e4c424802b05b203ec87c406f84ae03d47f98f4100d70234039850504f10196340817300ae4a5201cd149037a06ec032801122ce06fc8d88009011602f48f0827f055e0ad48d0918f285a00e43f093831ee6212487082d929d501968b381c123ad017602e90af051e430202ec29304ae4aa202ac06f29fd00c63708030807f009400681690dc200fa024d10505124422023c07702320a9c12b91ba8087027c08392bd054e4a3201bc03725564a0c15390b0807f03bc1248281022500de01b82890536428a01bd0c3051a4a4a012c05d251a012485e401d882e015200cc07f07aa395c97783ad006e063a006c057004a007400c806911de005c31186c50d4e003427284e327f601fca71803f00e20b04161814106e210ac173403f803a006403488ef0c461c7401280cd08f1009600e801900d223bc35383a5006601fc023401d803201a447780170049006600c803f003900a60ab8154803b009400e809300120064006827f09ca138c04a82d9026e00a405a80fd04b6010441d402980e60e942d9850530fa1cec14f80e1233a47648ea82a713ba01dc3f0883b270600a402188492315009600c82a8803b0064019801d004a1d44035852c804b006400e80650066009435383a500fe137c03585b880cb00640578033004a08cc35f864b2de214cc0f18150803b1da400e801900c9007600c84e309b613940068033004a0e9407880a7013a11e44ef861d11de2264ba985b90ea21d5429980ff0a12076448c8223003900669c2864d29a2))) (q (ReplayFast.packedGroup 6 0x2602b90668003086400481bb0002019cb9f80730366000a000c0670012001c000401384a647a4129805723a9002600080090126004c155806704a6005c019876900323cf403380150556141402e801f09c2050c029802a803304f408280de802f023c8f4859f009900260008067017201c414e809304a60aac8ea91df00c2007437091d88003243c00080670406010c0048013002201140278d54802301fc87340098012009c0258d5a801335440178dea8003019c02480091bd600440048001009237b2008c009009201646f2400980020024009809300fa0a8c10c801120d2094c00b82550d2a345a00bc1eb0165004600480110026024c03e82a304061a5c09e8061002e19c4acd88ef131200a402f8039098a00dc12582bd071e0e9c059803f00ae00c2008c3ff0022006400b88ef2a76028c15b8696803308ac272806c8013004c1ff82030152021c00480110032092c03d80b48033004c101808707fe0bd4178800d27f100469c280a680130914051400180ce0024009809300fa0a8c04b86bd015a000429094fd20cd000603380090026024c03e8069040608640009073002608640108002800301e407380ad00d21d0400c8011005a000200cc079020a007a008c0130032021c0328046801301240408051008a0aac0dd840d00ce1d0400d808f001a5744008829d00121414385804d00aa00f474280db21be53f403b814680231034033801b01020aac047800d2ba20124028804503761d0410190dd1e72112c008805b00c61314075800900d609aa040c04900ce080c6f28045004a01fe049807d0546015c037d0dd010e419a024c42701021eec03780271bf9003e0078084808f01fc0238048800311cc00d874109c20002007c0270105001e003800e8013002405b408b8012027a044c00902e10086004802080eb002404e400180ea0002043c00911cd00ee004807500750216118800e810704740074081801203ca03ec089001d01ee004883a80f306c4007407380121cea038c009010501bead1800e80db40bc007406580125baa031c0092f55017e004971c80b35e14007404f81ae003a025c333001d011e099800e808b03640074043801203ea01cc07509e900de00480f6805f0cdc0074027867e003a012c009001e024c873806711ce028200ec00d00ae475a008c04b006e011a007c067004a009c00483a5001e004c0498b4d0546094c039808d013a3fbc03c84e10055003e0048b430012003c0498b4d005e00440138253003a2d22017c009169a00bc0338252805f0024007809300722d242b9802f23a900761d0801c805f0254004800f012600e45a485730c3a184430d80430cde19ac0178045013200240d68b4d032a0adc01f83770115011600780930ae60e848d6402f80ea01cc0178062808700240218b4d00ce094c0048b47169a003c0498039169215cc95b86af16364af41d084270ed21034ae886fd0e7e039444540438012003c0498039169215cc5a6806704a6003495e4039884e00e40078067001214140498b4d04a60a8c0268769257900e60048505001e024c1d08427169a019c032805f0765003e004800f084e07e420b96570012003c5a688a925f602c401c8329066a0cec5958b1b1612031c042824b04ed003e040800900ea01145a6800f084e010c5a3833516360a5c581840d0036013c01c82ab00c6019c0069326801f003c03840458012013c17e8039169a2d1c0fb8335073e0e5458d804500d9013e0048b4d06522caa022c00916124d24595403d85561c2c1bb804f0a0a00f403d804d04b605e201ec0750aee041433c80b4807300240688b4d168e01bc01c8417008a19cc19d8329071e00241558af916562c2401e8058808b00240658b4d15be05fc194958f15c900e60408009082a109c06580fb00de37743db80d105562d345a385c50ce649e419d838f0f764bdc4528b09008a1a9cbb396790322020c033803880df00240688b4700fa1054040806f0ce5020600480cb15cd01f600480d101962d1c20b80710ce603e456f4071801201be1ca8b3880db002459c406b820a528c05a406584a60a8c026925e80330064015401f803e033202ec0270101016608f80ba805b00b4ad0405585560312029c073048d01460098de4809f009c09a4045880a0292021c41d0012105c57d40418012024404d8b468073000c0978253001a478201bc49f027900be033800c804b00240bf401f80e6138406040078012141401381bb01120a8c129809d009a42ca001c037005e0024001800722de06ec05e8025003e0abc0dd80bd04fe05ac27180710c3e47a48d3919523ea24948734025837600bc0048003000e0094020883b02d50096012916e805f0024003916f005e00dc0dd80bd0576009201bc00700da024a017c00700f6024c003800900f602f415d82b9008220ecc398055000602fc8db91c723a6469c889919531124ef419b887e804b46dc0df914e80070024001401f810e0ad405e40038192001c4d4804522de0aac290807d092a148c08a802f013a024ca549385015e000c01c81970df2045a003c0070556009400382ab0126007c8f4813d03c9007e003801f00fa15a41d28681008600dc73d843880870a9c07140258a46024c00fc12522dd001e8b780250086001c00f90bd257a013c95e829b254a3ff41d28077044d) (q (ReplayFast.packedGroup 3 0x60038005000232f2003c0270002331a002c0b90007019c00282a300fa000c833400580fa002c001c0670376000c03a86f5000200d2001c1bb00ce000c01d952a8007001c002800326c6003a003c06700fa0a8c00281bb01160022002c067000200346698003180e001c1298f75196a0e6c0e4841b194e00140178c96801b009c487800380ce0064038857300fa00240dd8015003201c42b9807d0152080c04380130572000c101800d00220bd400b4019802a019c00340178406011402781e90081002600490728007000c0449072802b00546fe804500ce01f41518203037601ba00acdfd008a06ec10180570049) (ReplayFast.packedGroup 0 0x14000802300050016002871f04d601c2001c0030125)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38032 : (runProg 6 (evenMask 217) (s38032,get4 s38032 0) p38032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z6654,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4374 u27 27) u91 91),Z7492,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2472 104),(R (R Z5693 u27 27) u91 91),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z141,Z3825,(R Z6805 u64 64),Z141⟩,⟨(R u24 Z990 24),Z4547,Z7738,(R u24 Z990 24)⟩,⟨Z1822,Z5193,Z1822,Z1822⟩,⟨Z2628,Z6034,Z2628,Z2628⟩⟩,⟨⟨Z300,Z4062,(R (R Z7069 u16 16) u80 80),Z300⟩,⟨(R u24 Z1155 24),(R Z4780 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2096 45),Z5330,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z2959 60),Z6224,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z499,(R (R Z4208 u27 27) u91 91),(R Z7382 u64 64),Z499⟩,⟨Z1353,Z4922,Z1353,Z1353⟩,⟨(R u106 Z2270 106),(R (R Z5509 u27 27) u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3328,Z6422,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z6692,(R u65 Z30 65)⟩,⟨(R Z771 u80 80),(R (R Z4422 u27 27) u91 91),Z7552,(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z5086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z5743 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3878,Z6845,Z177⟩,⟨(R u24 Z1006 24),(R (R Z4607 u102 102) u120 120),Z7779,(R u24 Z1006 24)⟩,⟨(R u104 Z1851 104),Z5220,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2713 113),Z6080,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4099,(R Z7136 u64 64),(R u103 Z341 103)⟩,⟨(R u24 Z1206 24),Z4807,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2176 106),Z5376,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6296 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z539,Z4247,(R (R Z7418 u16 16) u80 80),Z539⟩,⟨(R u60 Z1432 60),Z4953,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z5537,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3388,Z6510,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z6744,(R u65 Z63 65)⟩,⟨Z905,(R (R Z4469 u27 27) u91 91),(R Z7604 u64 64),Z905⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5113,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z5956,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3983,Z6872,Z194⟩,⟨(R Z1038 u88 88),(R Z4715 u120 120),Z7824,(R Z1038 u88 88)⟩,⟨(R u45 Z1880 45),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2782 u120 120),Z6126,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z4134,(R (R Z7191 u16 16) u80 80),(R u104 Z392 104)⟩,⟨(R u24 Z1222 24),Z4836,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2209,Z5429,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z569,(R Z4300 u120 120),(R (R Z7449 u16 16) u80 80),Z569⟩,⟨(R u29 Z1475 29),(R (R Z4979 u27 27) u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5594 u27 27) u91 91) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,Z6550,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R (R Z6782 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z936,(R (R (R Z4498 u27 27) u91 91) u120 120),Z7713,Z936⟩,⟨Z1765,Z5143,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z5996,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z267,(R Z4015 u102 102),(R (R Z6941 u16 16) u80 80),Z267⟩,⟨Z1114,Z4752,(R Z7852 u64 64),Z1114⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5283 u102 102),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u24 Z2844 24),Z6170,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z471,(R Z4156 u102 102),(R (R Z7298 u16 16) u80 80),Z471⟩,⟨Z1321,(R (R Z4872 u102 102) u120 120),Z1321,Z1321⟩,⟨Z2238,(R Z5455 u102 102),Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6378,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z601,(R Z4334 u102 102),(R (R Z7474 u16 16) u80 80),Z601⟩,⟨(R u93 Z1497 93),Z5006,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z5648 u120 120),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3500,Z6586,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z6662,(R u1 Z18 1)⟩,⟨(R Z695 u16 16),Z4384,(R Z7500 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),Z5063,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R (R Z5700 u27 27) u91 91),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z159,Z3854,Z6813,Z159⟩,⟨(R u24 Z994 24),Z4568,Z7750,(R u24 Z994 24)⟩,⟨Z1832,(R Z5199 u102 102),Z1832,Z1832⟩,⟨Z2651,Z6046,Z2651,Z2651⟩⟩,⟨⟨Z321,Z4068,(R (R Z7076 u16 16) u80 80),Z321⟩,⟨Z1191,(R (R Z4787 u27 27) u91 91),Z1191,Z1191⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5341,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2979,Z6242,Z2979,Z2979⟩⟩,⟨⟨(R u106 Z503 106),Z4216,(R (R Z7402 u16 16) u80 80),(R u106 Z503 106)⟩,⟨Z1357,(R Z4928 u102 102),Z1357,Z1357⟩,⟨Z2277,(R Z5517 u120 120),Z2277,Z2277⟩,⟨Z3337,Z6430,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z6704,Z35⟩,⟨Z776,Z4428,(R Z7563 u64 64),Z776⟩,⟨(R (R Z1629 u16 16) u64 64),Z5091,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z5757 u102 102) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z182,Z3882,Z6851,Z182⟩,⟨Z1017,(R Z4616 u102 102),Z7785,Z1017⟩,⟨(R u104 Z1855 104),Z5225,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2742,Z6088,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z345 103),(R Z4106 u120 120),(R Z7144 u64 64),(R u103 Z345 103)⟩,⟨(R u24 Z1210 24),Z4813,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2180 106),(R (R Z5386 u102 102) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3055 60),(R (R Z6308 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,Z4258,(R (R Z7434 u16 16) u80 80),Z547⟩,⟨Z1451,Z4960,Z1451,Z1451⟩,⟨(R u109 Z2319 109),(R Z5547 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,Z6520,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z6750,(R u65 Z67 65)⟩,⟨Z920,(R (R Z4476 u27 27) u91 91),Z7618,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5123 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z5966,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3992,(R Z6877 u64 64),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),Z4735,Z7830,(R u29 Z1044 29)⟩,⟨Z1934,(R (R Z5256 u27 27) u91 91),Z1934,Z1934⟩,⟨(R (R Z2786 u102 102) u120 120),Z6134,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R (R Z7197 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1254,(R (R Z4843 u27 27) u91 91),Z1254,Z1254⟩,⟨Z2215,Z5437,Z2215,Z2215⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6340 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4314,(R (R Z7454 u16 16) u80 80),Z579⟩,⟨(R u93 Z1485 93),Z4986,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5603,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3462,Z6558,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z6787 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z959,Z4515,Z7720,Z959⟩,⟨(R Z1788 u39 39),(R Z5153 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6008,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z4032,Z6948,Z276⟩,⟨Z1131,Z4757,Z1131,Z1131⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5308 u120 120),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2893,Z6178,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u42 42),(R Z4175 u120 120),(R (R Z7303 u16 16) u80 80),(R Z483 u42 42)⟩,⟨Z1328,Z4904,Z1328,Z1328⟩,⟨Z2242,Z5462,Z2242,Z2242⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6386,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z611,Z4350,(R (R (R Z7478 u16 16) u64 64) u80 80),Z611⟩,⟨(R u29 Z1501 29),(R Z5012 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5658 u27 27) u91 91),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3506,Z6594,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z6670 u64 64),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4400,(R Z7530 u64 64),(R Z719 u80 80)⟩,⟨Z1553,Z5073,Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z5715,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3861,Z6832,Z165⟩,⟨Z998,Z4583,Z7757,Z998⟩,⟨(R Z1840 u40 40),Z5208,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6058,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4075 u27 27) u91 91),(R (R Z7080 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R Z1197 u88 88),Z4793,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2164 106),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2994 u124 124),Z6260,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4231,(R (R Z7408 u16 16) u80 80),Z512⟩,⟨Z1424,Z4938,Z1424,Z1424⟩,⟨(R Z2293 u124 124),(R (R (R Z5523 u27 27) u91 91) u102 102),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,Z6440,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,Z6726,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4436 u102 102),Z7588,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5100,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2523 49),(R Z5784 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z186,Z3934,(R Z6855 u64 64),Z186⟩,⟨Z1024,Z4687,(R Z7793 u64 64),Z1024⟩,⟨Z1859,Z5233,Z1859,Z1859⟩,⟨Z2751,Z6102,Z2751,Z2751⟩⟩,⟨⟨Z354,Z4115,Z7158,Z354⟩,⟨(R u24 Z1214 24),(R Z4817 u102 102),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u106 Z2185 106),Z5410,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3062 60),(R (R Z6313 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z560,(R (R Z4266 u27 27) u91 91),(R (R Z7439 u16 16) u80 80),Z560⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z4967 u27 27) u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2323 109),(R Z5557 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z6532 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z6760,(R u65 Z71 65)⟩,⟨Z924,(R (R Z4489 u27 27) u91 91),(R Z7629 u64 64),Z924⟩,⟨Z1731,(R (R (R Z5129 u27 27) u91 91) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z5976,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4000,(R Z6883 u64 64),Z247⟩,⟨(R u93 Z1077 93),(R (R Z4739 u27 27) u91 91),Z7834,(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),Z5263,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2796 63),Z6146,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4145,Z7254,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),Z4849,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,(R (R Z5443 u27 27) u91 91),Z2223,Z2223⟩,⟨Z3195,(R (R (R Z6348 u16 16) u64 64) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z586 u16 16),Z4318,(R (R Z7459 u16 16) u80 80),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4992 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5615,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3467,(R Z6566 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R (R Z6791 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z969,(R Z4520 u102 102),(R Z7726 u64 64),Z969⟩,⟨Z1800,(R (R Z5161 u102 102) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z4042,(R Z6970 u64 64),Z287⟩,⟨(R Z1142 u88 88),Z4768,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),Z5317,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2921 113),Z6196,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4184,Z7323,Z488⟩,⟨Z1341,(R (R Z4909 u27 27) u91 91),Z1341,Z1341⟩,⟨Z2251,(R Z5475 u102 102),Z2251,Z2251⟩,⟨(R (R Z3316 u120 120) u124 124),Z6394,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z615,(R Z4355 u120 120),(R (R (R Z7482 u16 16) u64 64) u80 80),Z615⟩,⟨(R u29 Z1505 29),(R Z5027 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z5666 u27 27) u91 91),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3546,Z6632,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z6678,(R u65 Z26 65)⟩,⟨Z724,(R Z4407 u120 120),Z7537,Z724⟩,⟨(R u29 Z1567 29),Z5078,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z5723 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3874,Z6841,Z173⟩,⟨(R u24 Z1002 24),(R Z4602 u102 102),(R Z7767 u64 64),(R u24 Z1002 24)⟩,⟨Z1847,Z5212,Z1847,Z1847⟩,⟨(R (R Z2680 u120 120) u124 124),Z6068,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z334,Z4084,Z7097,Z334⟩,⟨(R u24 Z1202 24),Z4800,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2171 106),(R (R Z5361 u27 27) u91 91),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6280,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z521,(R Z4238 u120 120),(R (R Z7413 u16 16) u80 80),Z521⟩,⟨(R u60 Z1428 60),(R Z4943 u102 102),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2303 45),(R (R Z5530 u27 27) u91 91),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,Z6496,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z6735,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4452,Z7595,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5106 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z5809 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3975,Z6866,Z190⟩,⟨Z1031,Z4702,Z7820,Z1031⟩,⟨(R u104 Z1863 104),Z5242,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2757,(R (R Z6112 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4124,(R Z7172 u64 64),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1218 24),(R (R Z4826 u27 27) u91 91),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2189,Z5420,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R (R Z6322 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4278 u102 102),(R (R Z7444 u16 16) u80 80),(R Z564 u91 91)⟩,⟨(R Z1465 u124 124),Z4973,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),Z5579,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3437,Z6542,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,Z6770,(R u1 Z90 1)⟩,⟨Z931,(R (R Z4493 u27 27) u91 91),Z7698,Z931⟩,⟨(R u106 Z1752 106),(R (R Z5136 u27 27) u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),Z5988,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z4006,(R (R Z6936 u16 16) u80 80),Z262⟩,⟨Z1095,Z4745,(R Z7842 u64 64),Z1095⟩,⟨(R Z1950 u40 40),(R Z5273 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2829 103),Z6156,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4151,(R Z7291 u64 64),Z455⟩,⟨Z1307,Z4857,Z1307,Z1307⟩,⟨Z2231,(R (R Z5449 u27 27) u91 91),Z2231,Z2231⟩,⟨Z3207,Z6364,Z3207,Z3207⟩⟩,⟨⟨Z593,Z4326,(R (R Z7470 u16 16) u80 80),Z593⟩,⟨(R u93 Z1493 93),(R (R (R Z4998 u27 27) u91 91) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5638,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3493,Z6578,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,Z6799,(R u65 Z128 65)⟩,⟨Z985,(R Z4537 u120 120),Z7734,Z985⟩,⟨Z1815,Z5181,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4052,Z7017,(R Z296 u102 102)⟩,⟨Z1146,(R (R Z4772 u27 27) u91 91),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z5323 u120 120),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u113 Z2939 113),Z6210,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4200,Z7351,(R u106 Z495 106)⟩,⟨Z1347,Z4916,Z1347,Z1347⟩,⟨(R u60 Z2261 60),(R Z5495 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,Z6410,Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4363,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5047 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z5674 u27 27) u91 91) u102 102),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3564,Z6644,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z6656,(R u1 Z4 1)⟩,⟨Z671,(R (R Z4376 u27 27) u91 91),Z7495,Z671⟩,⟨(R u93 Z1530 93),Z5059,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2475 104),(R (R (R Z5694 u27 27) u91 91) u120 120),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z149,Z3829,Z6808,Z149⟩,⟨Z991,Z4548,(R Z7740 u64 64),Z991⟩,⟨Z1826,Z5194,Z1826,Z1826⟩,⟨(R u60 Z2645 60),Z6038,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z308,Z4063,(R (R Z7072 u16 16) u80 80),Z308⟩,⟨(R u24 Z1157 24),Z4782,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z2107 u42 42),Z5334,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z2961 60),Z6228,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4210,(R (R Z7398 u16 16) u80 80),(R u106 Z500 106)⟩,⟨Z1354,Z4923,Z1354,Z1354⟩,⟨(R u106 Z2272 106),Z5510,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3331,Z6424,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z6696,(R u65 Z31 65)⟩,⟨(R Z772 u80 80),(R (R Z4424 u27 27) u91 91),Z7555,(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5088,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z5745,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3879,(R Z6847 u64 64),Z178⟩,⟨(R u24 Z1007 24),(R (R Z4608 u102 102) u120 120),Z7780,(R u24 Z1007 24)⟩,⟨Z1852,Z5222,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z6082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4100,Z7138,(R u103 Z342 103)⟩,⟨(R u24 Z1207 24),Z4808,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u106 Z2177 106),Z5377,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6298 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z542,Z4248,(R (R Z7419 u16 16) u80 80),Z542⟩,⟨(R u60 Z1433 60),(R (R Z4954 u27 27) u91 91),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2316 109),(R Z5538 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3390,Z6512,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z6745,(R u65 Z64 65)⟩,⟨Z906,(R (R Z4470 u27 27) u91 91),Z7613,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5115 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z5958,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3984,(R Z6873 u64 64),(R u1 Z195 1)⟩,⟨(R Z1040 u88 88),(R Z4716 u120 120),(R Z7826 u64 64),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5252 u27 27) u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6128,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4135,(R (R Z7192 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1223 24),(R (R Z4838 u27 27) u91 91),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2210,(R (R Z5431 u27 27) u91 91),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z573,Z4306,(R (R Z7450 u16 16) u80 80),Z573⟩,⟨(R u29 Z1478 29),Z4980,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2337 45),(R (R Z5596 u27 27) u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,Z6552,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R (R Z6783 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z946,(R (R (R Z4500 u27 27) u91 91) u120 120),Z7715,Z946⟩,⟨Z1773,(R Z5144 u120 120),Z1773,Z1773⟩,⟨(R u49 Z2588 49),Z6002,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,(R Z4016 u102 102),(R (R Z6943 u16 16) u80 80),Z268⟩,⟨Z1120,Z4753,Z1120,Z1120⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5299 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u24 Z2847 24),Z6172,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z476,Z4167,(R (R Z7300 u16 16) u80 80),Z476⟩,⟨Z1322,(R Z4874 u102 102),Z1322,Z1322⟩,⟨Z2239,Z5458,Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6380,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R Z4336 u102 102),(R (R Z7475 u16 16) u80 80),Z605⟩,⟨(R u93 Z1498 93),Z5007,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R (R Z5653 u27 27) u91 91),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z6664,(R u65 Z19 65)⟩,⟨Z696,(R Z4385 u102 102),Z7516,Z696⟩,⟨(R u93 Z1534 93),(R Z5064 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z5703 u27 27) u91 91) u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z162,Z3858,Z6815,Z162⟩,⟨(R u24 Z995 24),Z4572,Z7751,(R u24 Z995 24)⟩,⟨Z1833,Z5202,Z1833,Z1833⟩,⟨Z2664,Z6048,Z2664,Z2664⟩⟩,⟨⟨(R Z323 u39 39),Z4070,(R (R Z7077 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1193,Z4788,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z5343 u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2989 106),Z6254,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4218 u102 102),(R (R Z7404 u16 16) u80 80),(R u106 Z504 106)⟩,⟨Z1358,Z4931,Z1358,Z1358⟩,⟨(R u106 Z2279 106),Z5519,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,Z6434,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z6708 u64 64),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4432,(R Z7565 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,(R Z5093 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2519 113),(R Z5775 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z183,Z3883,Z6852,Z183⟩,⟨Z1018,(R Z4679 u120 120),(R Z7786 u64 64),Z1018⟩,⟨(R u104 Z1856 104),(R Z5226 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2748,Z6090,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z346 103),(R Z4107 u120 120),Z7153,(R u103 Z346 103)⟩,⟨(R u24 Z1211 24),(R (R Z4814 u27 27) u91 91),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u106 Z2182 106),(R Z5388 u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3056 60),(R (R Z6309 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z551,Z4260,(R (R Z7435 u16 16) u80 80),Z551⟩,⟨Z1453,(R Z4962 u120 120),Z1453,Z1453⟩,⟨(R u109 Z2320 109),(R Z5553 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,Z6524,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z6751,(R u65 Z68 65)⟩,⟨Z921,(R (R (R Z4477 u27 27) u91 91) u102 102),(R Z7622 u64 64),Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3995,Z6878,(R u65 Z232 65)⟩,⟨Z1065,Z4736,(R Z7831 u64 64),Z1065⟩,⟨Z1943,Z5258,Z1943,Z1943⟩,⟨Z2787,Z6136,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4142 u27 27) u91 91),(R (R Z7199 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R u29 Z1260 29),(R (R Z4844 u27 27) u91 91),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2217,Z5438,Z2217,Z2217⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6342 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4315,(R (R Z7455 u16 16) u80 80),Z580⟩,⟨(R u93 Z1486 93),(R Z4987 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z5604 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,Z6560,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R Z6788 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z960 u27 27),Z4516,Z7721,(R Z960 u27 27)⟩,⟨Z1789,Z5155,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6010,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R Z4034 u120 120),Z6952,Z281⟩,⟨Z1138,(R Z4759 u102 102),Z1138,Z1138⟩,⟨(R u103 Z2015 103),Z5313,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u49 Z2895 49),Z6184,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4176 u120 120),(R (R Z7304 u16 16) u80 80),(R Z484 u42 42)⟩,⟨Z1330,Z4906,Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R Z5464 u102 102),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6388,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4351,(R (R Z7479 u16 16) u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5023 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z5659 u27 27) u91 91) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3519,Z6596,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z6672 u64 64),(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4401,Z7532,(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5075,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z5719 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3866,Z6833,Z166⟩,⟨Z999,Z4584,(R Z7758 u64 64),Z999⟩,⟨(R Z1843 u40 40),Z5209,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2677 u120 120),Z6062,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z331,Z4079,(R (R (R Z7081 u16 16) u64 64) u80 80),Z331⟩,⟨(R Z1198 u88 88),(R Z4795 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z5357 u27 27) u91 91),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2999,Z6266,Z2999,Z2999⟩⟩,⟨⟨Z513,Z4232,(R (R Z7409 u16 16) u80 80),Z513⟩,⟨Z1425,Z4939,Z1425,Z1425⟩,⟨(R u45 Z2297 45),(R (R Z5526 u27 27) u91 91),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z6444,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,Z6731,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4447,Z7590,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5102,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z5803 u102 102) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z187,(R Z3938 u102 102),Z6863,Z187⟩,⟨Z1025,Z4688,(R Z7795 u64 64),Z1025⟩,⟨Z1860,(R (R Z5235 u27 27) u91 91),Z1860,Z1860⟩,⟨Z2752,Z6106,Z2752,Z2752⟩⟩,⟨⟨(R u24 Z356 24),Z4116,Z7159,(R u24 Z356 24)⟩,⟨(R u24 Z1215 24),Z4820,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u106 Z2186 106),(R Z5413 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3066 60),(R (R Z6314 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4268 u27 27) u91 91),(R (R Z7441 u16 16) u80 80),(R Z561 u91 91)⟩,⟨(R (R Z1462 u91 91) u124 124),Z4968,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2324 109),(R Z5573 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,Z6534,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R Z6763 u64 64),Z87⟩,⟨Z926,(R (R Z4490 u27 27) u91 91),(R Z7631 u64 64),Z926⟩,⟨Z1735,(R (R Z5132 u27 27) u91 91),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z5978,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,(R (R Z4001 u27 27) u91 91),(R (R Z6886 u16 16) u80 80),Z249⟩,⟨(R u93 Z1082 93),Z4740,(R Z7836 u64 64),(R u93 Z1082 93)⟩,⟨(R Z1947 u40 40),(R Z5264 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2802 63),Z6148,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R Z7277 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z4850 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,(R (R Z5444 u27 27) u91 91),Z2224,Z2224⟩,⟨Z3198,Z6350,Z3198,Z3198⟩⟩,⟨⟨(R Z588 u16 16),Z4319,(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z588 u16 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z4993 u27 27) u91 91) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),(R Z5620 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3488,(R Z6568 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z972,Z4531,(R Z7729 u64 64),Z972⟩,⟨(R u103 Z1808 103),(R Z5163 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),Z6018,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4043,Z6983,Z290⟩,⟨(R Z1143 u88 88),Z4769,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),(R Z5318 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2928 113),Z6198,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4195,Z7344,(R u106 Z489 106)⟩,⟨Z1343,Z4910,Z1343,Z1343⟩,⟨(R u60 Z2252 60),(R Z5476 u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,(R Z6398 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),(R Z4356 u120 120),(R (R Z7484 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),Z5042,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5667 u27 27) u91 91),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3547,Z6636,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z6680,(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R Z4408 u120 120),(R Z7538 u64 64),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5079 u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3875,Z6842,Z174⟩,⟨Z1003,(R Z4603 u102 102),Z7776,Z1003⟩,⟨Z1848,(R Z5213 u102 102),Z1848,Z1848⟩,⟨Z2681,Z6074,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z335 103),(R Z4085 u102 102),Z7100,(R u103 Z335 103)⟩,⟨(R u24 Z1203 24),(R (R Z4801 u27 27) u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2172 106),Z5368,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6284,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z525,(R Z4239 u120 120),(R (R Z7414 u16 16) u80 80),Z525⟩,⟨(R u60 Z1429 60),Z4946,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5532,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3382,Z6498,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,Z6739,(R u1 Z44 1)⟩,⟨Z883,(R Z4454 u120 120),(R Z7596 u64 64),Z883⟩,⟨Z1659,Z5109,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z5855,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3976,Z6867,Z191⟩,⟨Z1035,Z4703,Z7821,Z1035⟩,⟨Z1864,(R Z5243 u120 120),Z1864,Z1864⟩,⟨Z2769,Z6114,Z2769,Z2769⟩⟩,⟨⟨Z380,Z4126,(R (R Z7173 u16 16) u80 80),Z380⟩,⟨(R u24 Z1219 24),Z4827,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2197,(R Z5422 u102 102),Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6324 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z565,(R Z4280 u102 102),(R (R Z7446 u16 16) u80 80),Z565⟩,⟨(R u29 Z1468 29),Z4974,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z5582 u120 120),Z2329,Z2329⟩,⟨Z3451,Z6544,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z6778 u64 64),(R u1 Z91 1)⟩,⟨Z932,(R (R Z4494 u27 27) u91 91),Z7703,Z932⟩,⟨(R u106 Z1753 106),Z5138,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2578 49),Z5990,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z4007,(R (R Z6937 u16 16) u80 80),Z263⟩,⟨(R u24 Z1107 24),(R Z4747 u120 120),(R Z7845 u64 64),(R u24 Z1107 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5275,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2832 103),Z6158,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,Z4152,(R Z7292 u64 64),Z459⟩,⟨Z1310,Z4862,Z1310,Z1310⟩,⟨Z2235,(R (R (R Z5450 u27 27) u91 91) u120 120),Z2235,Z2235⟩,⟨Z3208,Z6366,Z3208,Z3208⟩⟩,⟨⟨Z594,Z4327,(R (R Z7471 u16 16) u80 80),Z594⟩,⟨(R u93 Z1494 93),(R (R Z5000 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z5639 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z6580,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,Z6801,(R u65 Z129 65)⟩,⟨(R Z986 u91 91),(R Z4538 u120 120),Z7735,(R Z986 u91 91)⟩,⟨Z1818,(R Z5183 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R Z6026 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4055,(R Z7021 u64 64),(R Z297 u102 102)⟩,⟨(R Z1147 u88 88),Z4773,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5325,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2942,Z6212,Z2942,Z2942⟩⟩,⟨⟨Z496,Z4203,(R Z7352 u64 64),Z496⟩,⟨Z1348,(R Z4917 u120 120),Z1348,Z1348⟩,⟨(R u60 Z2262 60),(R Z5499 u120 120),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3321,Z6412,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4364,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5049,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z5675 u27 27) u91 91) u102 102),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3566,Z6648,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z6658,(R u1 Z5 1)⟩,⟨(R Z693 u16 16),Z4377,Z7496,(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5061 u27 27) u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2478 104),(R (R Z5696 u27 27) u91 91),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z156,Z3830,Z6809,Z156⟩,⟨Z992,(R Z4555 u102 102),Z7748,Z992⟩,⟨Z1827,Z5197,Z1827,Z1827⟩,⟨(R u60 Z2646 60),(R (R Z6042 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z314,Z4064,(R (R Z7073 u16 16) u80 80),Z314⟩,⟨(R u24 Z1158 24),Z4784,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5335,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2971 u42 42),(R (R Z6236 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z4212,(R (R Z7400 u16 16) u80 80),(R u106 Z501 106)⟩,⟨Z1355,Z4924,Z1355,Z1355⟩,⟨Z2273,(R Z5512 u102 102),Z2273,Z2273⟩,⟨Z3333,Z6426,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R Z6698 u64 64),(R u65 Z32 65)⟩,⟨(R Z773 u80 80),Z4426,(R Z7556 u64 64),(R Z773 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5089,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2516 113),(R Z5748 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3880,Z6849,Z179⟩,⟨(R u24 Z1008 24),(R Z4614 u102 102),(R Z7781 u64 64),(R u24 Z1008 24)⟩,⟨Z1853,(R (R Z5223 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2731,Z6084,Z2731,Z2731⟩⟩,⟨⟨Z343,Z4103,Z7140,Z343⟩,⟨(R u24 Z1208 24),(R Z4809 u120 120),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2178 106),(R Z5378 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z6300 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z543,Z4254,(R (R Z7421 u16 16) u80 80),Z543⟩,⟨(R Z1434 u27 27),Z4955,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2317 109),Z5540,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,Z6516,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z6747 u64 64),(R u65 Z65 65)⟩,⟨Z907,(R (R Z4471 u27 27) u91 91),Z7614,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5116,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z5960,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3988,Z6874,(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),Z4733,Z7828,(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5253 u27 27) u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6130,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z4136,(R (R Z7195 u16 16) u80 80),Z406⟩,⟨(R u24 Z1224 24),(R (R Z4839 u27 27) u91 91),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2211,Z5432,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z574,Z4308,(R (R Z7451 u16 16) u80 80),Z574⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4982 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),(R Z5599 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,Z6554,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R (R Z6784 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z957 u27 27),(R (R Z4506 u27 27) u91 91),Z7716,(R Z957 u27 27)⟩,⟨(R Z1786 u39 39),Z5146,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6004,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z4027,(R (R Z6944 u16 16) u80 80),Z270⟩,⟨Z1127,Z4754,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5303 u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u24 Z2853 24),(R (R Z6173 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z480,Z4168,(R (R Z7301 u16 16) u80 80),Z480⟩,⟨Z1323,(R Z4894 u120 120),Z1323,Z1323⟩,⟨Z2240,Z5459,Z2240,Z2240⟩,⟨Z3306,Z6382,Z3306,Z3306⟩⟩,⟨⟨Z606,Z4347,(R (R Z7476 u16 16) u80 80),Z606⟩,⟨(R u93 Z1499 93),(R Z5008 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z5654 u27 27) u91 91) u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3503,Z6590,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z6666,(R u65 Z20 65)⟩,⟨Z714,(R Z4387 u102 102),Z7517,Z714⟩,⟨(R u93 Z1535 93),Z5068,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),(R Z5708 u102 102),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z163,Z3859,(R Z6817 u64 64),Z163⟩,⟨(R u24 Z996 24),(R Z4575 u120 120),(R Z7753 u64 64),(R u24 Z996 24)⟩,⟨Z1834,Z5203,Z1834,Z1834⟩,⟨Z2670,Z6050,Z2670,Z2670⟩⟩,⟨⟨Z328,Z4072,(R (R Z7078 u16 16) u80 80),Z328⟩,⟨(R Z1195 u88 88),Z4789,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),Z5347,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6256,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z505 106),(R Z4219 u102 102),(R (R Z7405 u16 16) u80 80),(R u106 Z505 106)⟩,⟨Z1359,Z4932,Z1359,Z1359⟩,⟨(R u106 Z2281 106),(R (R Z5521 u27 27) u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3351,Z6436,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z6712 u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4434 u102 102),Z7582,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z5096,Z1645,Z1645⟩,⟨(R u113 Z2521 113),(R Z5779 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z184,Z3884,Z6853,Z184⟩,⟨Z1019,(R Z4680 u120 120),Z7787,Z1019⟩,⟨(R u104 Z1857 104),Z5229,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2749,Z6094,Z2749,Z2749⟩⟩,⟨⟨Z347,(R Z4108 u120 120),Z7154,Z347⟩,⟨(R u24 Z1212 24),Z4815,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2183 106),(R Z5404 u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3060 60),(R (R Z6310 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z556,Z4262,(R (R Z7437 u16 16) u80 80),Z556⟩,⟨Z1456,Z4964,Z1456,Z1456⟩,⟨(R u109 Z2321 109),(R Z5554 u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,Z6528,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z6755,(R u65 Z69 65)⟩,⟨Z922,(R (R (R Z4478 u27 27) u91 91) u102 102),Z7623,Z922⟩,⟨Z1712,(R (R Z5127 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3996,(R Z6880 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z4737,(R Z7832 u64 64),(R u93 Z1070 93)⟩,⟨Z1944,(R Z5259 u102 102),Z1944,Z1944⟩,⟨(R u63 Z2789 63),Z6142,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4143 u27 27) u91 91),(R (R Z7200 u16 16) u80 80),(R u1 Z421 1)⟩,⟨(R u29 Z1261 29),(R (R (R Z4845 u27 27) u91 91) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2220,(R Z5439 u120 120),Z2220,Z2220⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6344 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4316,(R (R Z7456 u16 16) u80 80),Z581⟩,⟨(R u93 Z1487 93),Z4989,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z5608 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3464,Z6562,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z6789 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z962 u27 27),(R Z4518 u102 102),(R Z7722 u64 64),(R Z962 u27 27)⟩,⟨(R Z1791 u39 39),(R Z5159 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,(R Z4035 u120 120),Z6956,Z284⟩,⟨Z1139,Z4762,Z1139,Z1139⟩,⟨(R u103 Z2016 103),(R (R Z5315 u27 27) u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2901 49),Z6192,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z485 u42 42),Z4182,(R (R Z7305 u16 16) u80 80),(R Z485 u42 42)⟩,⟨Z1335,Z4907,Z1335,Z1335⟩,⟨Z2249,Z5467,Z2249,Z2249⟩,⟨(R (R Z3314 u120 120) u127 127),Z6390,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4352,(R (R Z7480 u16 16) u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1503 29),(R Z5024 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5661 u27 27) u91 91),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3531,(R Z6600 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,Z6674,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4402,Z7535,(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5076 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z5720 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3868,(R Z6838 u64 64),Z167⟩,⟨(R u24 Z1000 24),(R Z4599 u102 102),(R Z7762 u64 64),(R u24 Z1000 24)⟩,⟨(R u104 Z1845 104),(R (R Z5210 u27 27) u91 91),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2678 u124 124),Z6064,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z332,Z4080,Z7086,Z332⟩,⟨(R Z1199 u88 88),Z4797,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z5358 u27 27) u91 91),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6270,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z517,Z4234,(R (R (R Z7410 u16 16) u64 64) u80 80),Z517⟩,⟨(R u60 Z1426 60),Z4941,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),(R (R Z5527 u27 27) u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R Z6448 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R (R Z6733 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4448,Z7592,(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5103 u27 27) u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z5805 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3954,Z6864,Z188⟩,⟨Z1029,(R Z4694 u120 120),(R Z7796 u64 64),Z1029⟩,⟨(R u104 Z1861 104),Z5236,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2754,Z6108,Z2754,Z2754⟩⟩,⟨⟨(R u24 Z359 24),Z4122,(R Z7166 u64 64),(R u24 Z359 24)⟩,⟨(R u24 Z1216 24),(R Z4822 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u106 Z2187 106),Z5418,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3067 60),(R (R Z6316 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z562 u91 91),Z4274,(R (R Z7442 u16 16) u80 80),(R Z562 u91 91)⟩,⟨(R (R Z1463 u91 91) u124 124),Z4969,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2325 109),Z5575,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z6536,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z6764 u16 16) u80 80),Z88⟩,⟨Z927,(R (R Z4491 u27 27) u91 91),Z7693,Z927⟩,⟨(R Z1736 u42 42),(R (R Z5133 u27 27) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),Z5980,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,(R (R Z4002 u27 27) u91 91),(R (R Z6932 u16 16) u80 80),Z256⟩,⟨(R u93 Z1083 93),Z4741,Z7840,(R u93 Z1083 93)⟩,⟨(R Z1948 u40 40),Z5266,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2805 63),Z6150,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4147,Z7278,(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z4854,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,(R (R (R Z5445 u27 27) u91 91) u102 102),Z2225,Z2225⟩,⟨Z3199,Z6358,Z3199,Z3199⟩⟩,⟨⟨(R Z590 u16 16),Z4320,(R (R Z7468 u16 16) u80 80),(R Z590 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z4996 u27 27) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R (R Z5621 u102 102) u120 120),Z2382,Z2382⟩,⟨Z3489,Z6574,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z6793,(R u65 Z126 65)⟩,⟨(R Z983 u91 91),Z4532,Z7730,(R Z983 u91 91)⟩,⟨(R u103 Z1809 103),Z5178,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z4044,Z6985,Z294⟩,⟨(R Z1144 u88 88),Z4770,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2029 103),Z5321,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2933 113),Z6200,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4196,Z7346,Z491⟩,⟨Z1344,(R Z4912 u102 102),Z1344,Z1344⟩,⟨(R u60 Z2259 60),(R (R Z5477 u102 102) u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,Z6406,Z3318,Z3318⟩⟩,⟨⟨(R Z617 u80 80),Z4361,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5043 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5668 u27 27) u91 91) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3550,Z6638,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R Z6688 u64 64),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4415,Z7546,(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5083,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),(R Z5739 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3876,Z6843,Z175⟩,⟨Z1004,(R Z4604 u102 102),Z7777,Z1004⟩,⟨(R u104 Z1849 104),Z5217,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2682 49),Z6076,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4087 u102 102),(R Z7106 u64 64),(R u103 Z336 103)⟩,⟨(R u24 Z1204 24),Z4802,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2174 106),(R Z5369 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z6293 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z530,(R Z4240 u120 120),(R (R Z7416 u16 16) u80 80),Z530⟩,⟨Z1430,Z4947,Z1430,Z1430⟩,⟨(R u109 Z2313 109),(R Z5533 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z6741,(R u1 Z45 1)⟩,⟨Z894,Z4462,Z7598,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5110,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5864 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z192,Z3979,(R Z6868 u64 64),Z192⟩,⟨(R Z1036 u88 88),Z4704,(R Z7822 u64 64),(R Z1036 u88 88)⟩,⟨Z1868,(R (R Z5247 u27 27) u91 91),Z1868,Z1868⟩,⟨Z2778,Z6118,Z2778,Z2778⟩⟩,⟨⟨(R u104 Z383 104),Z4130,(R Z7187 u64 64),(R u104 Z383 104)⟩,⟨(R u24 Z1220 24),(R Z4829 u102 102),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2198,Z5426,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6326 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z567,Z4296,(R (R Z7447 u16 16) u80 80),Z567⟩,⟨(R u29 Z1471 29),(R Z4975 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R (R Z5587 u27 27) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z6546,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R (R Z6779 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z933,(R (R Z4495 u27 27) u91 91),(R Z7704 u64 64),Z933⟩,⟨(R u106 Z1758 106),(R Z5139 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2579 49),Z5992,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z4011,(R (R Z6939 u16 16) u80 80),Z264⟩,⟨(R u24 Z1108 24),Z4749,(R Z7847 u64 64),(R u24 Z1108 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5279 u102 102),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6160,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z460,(R Z4154 u102 102),(R (R Z7296 u16 16) u80 80),Z460⟩,⟨Z1316,Z4866,Z1316,Z1316⟩,⟨Z2236,(R (R Z5452 u27 27) u91 91),Z2236,Z2236⟩,⟨Z3209,Z6368,Z3209,Z3209⟩⟩,⟨⟨Z599,Z4332,(R (R Z7472 u16 16) u80 80),Z599⟩,⟨(R u93 Z1495 93),Z5002,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5643 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,Z6582,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z6802,(R u65 Z130 65)⟩,⟨(R Z988 u91 91),Z4545,Z7736,(R Z988 u91 91)⟩,⟨Z1820,Z5185,Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6028 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4056,(R Z7033 u64 64),(R Z298 u102 102)⟩,⟨Z1148,Z4774,Z1148,Z1148⟩,⟨(R u104 Z2074 104),(R (R Z5328 u27 27) u91 91),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2946,Z6216,Z2946,Z2946⟩⟩,⟨⟨Z497,(R (R Z4206 u27 27) u91 91),(R Z7369 u64 64),Z497⟩,⟨Z1349,Z4919,Z1349,Z1349⟩,⟨(R Z2264 u42 42),Z5501,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3323,Z6414,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4370,Z7490,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5052 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2466 104),(R (R (R (R Z5676 u27 27) u91 91) u102 102) u120 120),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3585,(R Z6650 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z6660,(R u1 Z8 1)⟩,⟨(R Z694 u16 16),Z4378,Z7498,(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5062,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z5698 u27 27) u91 91) u120 120),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z158,Z3847,Z6811,Z158⟩,⟨Z993,(R Z4556 u102 102),Z7749,Z993⟩,⟨Z1828,Z5198,Z1828,Z1828⟩,⟨(R u60 Z2648 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z317,Z4065,(R (R Z7075 u16 16) u80 80),Z317⟩,⟨Z1167,Z4785,Z1167,Z1167⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5336 u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2978 106),Z6238,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z502,Z4215,(R (R Z7401 u16 16) u80 80),Z502⟩,⟨Z1356,(R (R Z4925 u27 27) u91 91),Z1356,Z1356⟩,⟨Z2275,Z5515,Z2275,Z2275⟩,⟨Z3335,Z6428,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z6700 u64 64),(R u65 Z34 65)⟩,⟨(R Z774 u80 80),Z4427,(R Z7560 u64 64),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z5090 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R Z5756 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3881,Z6850,Z181⟩,⟨Z1009,(R Z4615 u102 102),Z7782,Z1009⟩,⟨Z1854,Z5224,Z1854,Z1854⟩,⟨Z2734,Z6086,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z4104,Z7143,(R u103 Z344 103)⟩,⟨(R u24 Z1209 24),Z4811,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2179 106),(R Z5385 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3054 60),(R (R Z6306 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z545,Z4256,(R (R (R Z7422 u16 16) u64 64) u80 80),Z545⟩,⟨Z1450,(R Z4957 u102 102),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z5545,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3412,Z6518,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R (R Z6749 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4472 u27 27) u91 91),(R Z7617 u64 64),Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z5962,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,Z6875,(R u65 Z226 65)⟩,⟨Z1042,Z4734,(R Z7829 u64 64),Z1042⟩,⟨(R u109 Z1917 109),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2785 u102 102),Z6132,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R (R Z7196 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u24 Z1227 24),(R (R (R Z4840 u27 27) u91 91) u102 102),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2212,(R Z5434 u102 102),Z2212,Z2212⟩,⟨Z3158,(R (R Z6338 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z575,Z4313,(R (R (R Z7452 u16 16) u64 64) u80 80),Z575⟩,⟨(R u93 Z1484 93),Z4985,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z5602,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R Z6786 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z958 u27 27),(R (R Z4508 u27 27) u91 91),(R Z7717 u64 64),(R Z958 u27 27)⟩,⟨(R Z1787 u39 39),Z5152,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6006,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z4031,(R (R (R Z6945 u16 16) u64 64) u80 80),Z275⟩,⟨Z1128,(R (R Z4756 u27 27) u91 91),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5305,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6174 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4174 u120 120),(R (R Z7302 u16 16) u80 80),(R Z482 u42 42)⟩,⟨Z1327,(R Z4899 u120 120),Z1327,Z1327⟩,⟨Z2241,(R Z5460 u120 120),Z2241,Z2241⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6384,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4348,(R (R Z7477 u16 16) u80 80),Z607⟩,⟨Z1500,Z5010,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z5657 u27 27) u91 91),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z6668,(R u65 Z21 65)⟩,⟨(R Z718 u80 80),(R Z4388 u102 102),(R Z7521 u64 64),(R Z718 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5069 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z5713 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3860,Z6829,Z164⟩,⟨Z997,(R Z4576 u120 120),Z7754,Z997⟩,⟨Z1838,(R Z5204 u120 120),Z1838,Z1838⟩,⟨(R (R Z2675 u120 120) u124 124),Z6052,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z329,(R (R Z4074 u27 27) u91 91),(R (R Z7079 u16 16) u80 80),Z329⟩,⟨(R Z1196 u88 88),(R Z4790 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5348 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2991 106),Z6258,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z506,(R Z4220 u102 102),(R (R Z7406 u16 16) u80 80),Z506⟩,⟨Z1413,(R Z4933 u120 120),Z1413,Z1413⟩,⟨(R u106 Z2283 106),(R (R Z5522 u27 27) u91 91),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3352,Z6438,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R (R Z6716 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4435 u102 102),(R Z7587 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5098 u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2522,Z5781,Z2522,Z2522⟩⟩,⟨⟨Z185,Z3885,Z6854,Z185⟩,⟨Z1023,Z4686,(R Z7790 u64 64),Z1023⟩,⟨Z1858,Z5230,Z1858,Z1858⟩,⟨Z2750,(R Z6098 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z353,Z4114,(R Z7157 u64 64),Z353⟩,⟨(R u24 Z1213 24),Z4816,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u106 Z2184 106),(R Z5408 u120 120),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3061 60),(R (R Z6312 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4265 u27 27) u91 91),(R (R Z7438 u16 16) u80 80),(R Z559 u91 91)⟩,⟨(R Z1460 u91 91),Z4966,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2322 109),(R (R Z5555 u102 102) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R Z6530 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z6759,(R u65 Z70 65)⟩,⟨Z923,(R (R (R Z4479 u27 27) u91 91) u102 102),(R Z7626 u64 64),Z923⟩,⟨Z1725,(R (R Z5128 u27 27) u91 91),Z1725,Z1725⟩,⟨(R u113 Z2555 113),Z5974,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3998,(R Z6882 u64 64),Z244⟩,⟨(R u93 Z1076 93),Z4738,Z7833,(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),Z5262,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2792 63),Z6144,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4144 u27 27) u91 91),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),(R (R Z4847 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2221,Z5441,Z2221,Z2221⟩,⟨(R Z3183 u61 61),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z585,Z4317,(R (R Z7458 u16 16) u80 80),Z585⟩,⟨(R u93 Z1488 93),(R (R Z4991 u27 27) u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5613 u120 120),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3465,Z6564,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z6790 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z968,(R Z4519 u102 102),Z7724,Z968⟩,⟨(R u103 Z1796 103),(R Z5160 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6014,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R Z4036 u120 120),(R Z6958 u64 64),Z285⟩,⟨Z1140,(R Z4764 u120 120),Z1140,Z1140⟩,⟨(R u103 Z2019 103),Z5316,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2907 49),Z6194,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z486,Z4183,(R (R (R Z7306 u16 16) u64 64) u80 80),Z486⟩,⟨Z1336,Z4908,Z1336,Z1336⟩,⟨(R u60 Z2250 60),(R Z5469 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6392,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4354 u120 120),(R (R Z7481 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5025 u102 102) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R (R Z5663 u27 27) u91 91) u102 102),Z2435,Z2435⟩,⟨Z3545,Z6630,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z6676,(R u65 Z25 65)⟩,⟨Z722,(R Z4406 u120 120),Z7536,Z722⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5077,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2509 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3873,Z6839,Z172⟩,⟨(R u24 Z1001 24),(R Z4600 u102 102),(R Z7765 u64 64),(R u24 Z1001 24)⟩,⟨Z1846,Z5211,Z1846,Z1846⟩,⟨(R (R Z2679 u120 120) u124 124),Z6066,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4083,(R Z7094 u64 64),(R u103 Z333 103)⟩,⟨Z1200,Z4799,Z1200,Z1200⟩,⟨(R u106 Z2170 106),(R (R (R Z5359 u27 27) u91 91) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6272,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z519,Z4235,(R (R Z7412 u16 16) u80 80),Z519⟩,⟨Z1427,Z4942,Z1427,Z1427⟩,⟨(R u45 Z2299 45),(R (R (R Z5528 u27 27) u91 91) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,Z6494,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z6734,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4449,Z7593,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5104,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z5807 u102 102) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3974,Z6865,Z189⟩,⟨Z1030,(R Z4696 u120 120),Z7818,Z1030⟩,⟨(R u104 Z1862 104),(R Z5238 u102 102),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2756,(R (R Z6110 u16 16) u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u24 Z365 24),Z4123,(R Z7169 u64 64),(R u24 Z365 24)⟩,⟨(R u24 Z1217 24),Z4824,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u106 Z2188 106),(R (R Z5419 u27 27) u91 91),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3068 60),(R (R Z6321 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z563 u91 91),Z4276,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z563 u91 91)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z4970 u102 102),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),(R Z5577 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3436,Z6541,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z6766,(R u1 Z89 1)⟩,⟨Z930,(R (R Z4492 u27 27) u91 91),(R Z7696 u64 64),Z930⟩,⟨(R Z1737 u42 42),(R (R (R Z5134 u27 27) u91 91) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2575,Z5986,Z2575,Z2575⟩⟩,⟨⟨Z261,(R (R Z4003 u27 27) u91 91),(R (R Z6935 u16 16) u80 80),Z261⟩,⟨Z1091,(R Z4742 u102 102),(R Z7841 u64 64),Z1091⟩,⟨Z1949,(R Z5268 u102 102),Z1949,Z1949⟩,⟨(R Z2810 u39 39),Z6154,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R Z7282 u64 64),(R u65 Z447 65)⟩,⟨(R Z1304 u91 91),(R Z4855 u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2230,(R (R Z5448 u27 27) u91 91),Z2230,Z2230⟩,⟨Z3205,Z6362,Z3205,Z3205⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4322 u27 27) u91 91),(R (R Z7469 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4997 u27 27) u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z5623 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,Z6576,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z6797,(R u65 Z127 65)⟩,⟨(R Z984 u91 91),Z4535,(R Z7732 u64 64),(R Z984 u91 91)⟩,⟨(R u103 Z1810 103),(R Z5179 u120 120),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2614 113),Z6022,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4051,Z6987,(R Z295 u102 102)⟩,⟨(R Z1145 u88 88),Z4771,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5322,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2934 113),Z6208,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4198,Z7347,(R u106 Z492 106)⟩,⟨Z1345,Z4915,Z1345,Z1345⟩,⟨Z2260,(R Z5479 u102 102),Z2260,Z2260⟩,⟨Z3319,Z6408,Z3319,Z3319⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4362,(R (R Z7486 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5045,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5670 u27 27) u91 91),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3559,Z6640,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,Z6690,(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4416,Z7547,(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5084 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z5741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3877,Z6844,Z176⟩,⟨Z1005,(R (R Z4606 u102 102) u120 120),Z7778,Z1005⟩,⟨(R u104 Z1850 104),(R Z5218 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2708 113),Z6078,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,(R Z4088 u102 102),(R Z7127 u64 64),Z340⟩,⟨(R u24 Z1205 24),(R Z4804 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2175 106),(R Z5373 u102 102),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6294 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),Z4246,(R (R Z7417 u16 16) u80 80),(R Z536 u27 27)⟩,⟨(R u60 Z1431 60),Z4952,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),Z5536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3385,Z6508,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,Z6743,(R u65 Z62 65)⟩,⟨Z904,Z4463,Z7600,Z904⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5111 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z5954,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z193,Z3980,Z6869,Z193⟩,⟨(R Z1037 u88 88),(R Z4714 u120 120),Z7823,(R Z1037 u88 88)⟩,⟨Z1871,(R (R Z5248 u27 27) u91 91),Z1871,Z1871⟩,⟨(R (R Z2781 u102 102) u120 120),Z6120,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u104 Z386 104),Z4132,(R (R Z7188 u16 16) u80 80),(R u104 Z386 104)⟩,⟨(R u24 Z1221 24),(R Z4834 u120 120),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2199,(R Z5427 u120 120),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6328 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z568,(R Z4298 u120 120),(R (R Z7448 u16 16) u80 80),Z568⟩,⟨(R u29 Z1473 29),Z4977,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),(R (R Z5593 u27 27) u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,Z6548,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R (R Z6780 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z934,(R (R Z4496 u27 27) u91 91),Z7712,Z934⟩,⟨(R Z1761 u102 102),Z5142,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),Z5994,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z265,Z4012,(R (R Z6940 u16 16) u80 80),Z265⟩,⟨(R u24 Z1111 24),Z4751,(R Z7850 u64 64),(R u24 Z1111 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5281 u102 102) u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2841,Z6164,Z2841,Z2841⟩⟩,⟨⟨Z465,(R Z4155 u102 102),(R (R Z7297 u16 16) u80 80),Z465⟩,⟨Z1317,(R Z4871 u102 102),Z1317,Z1317⟩,⟨Z2237,Z5454,Z2237,Z2237⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6374,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,(R Z4333 u102 102),(R (R (R Z7473 u16 16) u64 64) u80 80),Z600⟩,⟨(R u93 Z1496 93),(R Z5003 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z5645,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z6584,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3824,Z6803,Z139⟩,⟨Z989,Z4546,Z7737,Z989⟩,⟨Z1821,(R Z5188 u120 120),Z1821,Z1821⟩,⟨Z2626,Z6030,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u102 102),Z4061,(R (R Z7068 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u24 Z1154 24),(R Z4775 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5329,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u60 Z2950 60),Z6218,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4207 u27 27) u91 91),Z7381,(R u106 Z498 106)⟩,⟨Z1351,Z4921,Z1351,Z1351⟩,⟨(R u106 Z2269 106),(R Z5504 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3325,Z6416,Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4373 u27 27) u91 91),Z7491,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5057,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2469 104),(R (R (R Z5678 u27 27) u91 91) u102 102),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3589,(R Z6652 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38032 ok38032)
