import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 1153056756349190192) (lf 57349)) (node (lf 11611185285) (lf 6420169578360718196752) (lf 11611185285) (lf 11611185285)) (node (lf 8523341871) (lf 9298059833138968330294) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 1153022669072302092) (lf 7852597349) (lf 7852597349))) (node (node (lf 1253509) (lf 3391869) (lf 9076861048134287851600) (lf 1253509)) (node (lf 8707655931444491223180) (lf 9372080975723843518480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 1130531059349127182) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 1153052356020912142) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 963859940656201752) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 8264916049926136627228) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916691) (lf 140754334023716) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 954862087988478004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515703) (lf 7896107278036934131756) (lf 1515703) (lf 1515703)) (node (lf 1827019) (lf 1130517868967493702) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 8781695104366632828964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8707800052675719594040) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7895981161854204739600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 9298122889031309770816) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 6493920524759159963662) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 684626312694005776) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510351) (lf 7822194189957278826520) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415749) (lf 1130512368053829652) (lf 14027415749) (lf 14027415749)) (node (lf 7449944113) (lf 1153018271562596372) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 810737553593761820) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9297969746852769595420) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 1130534359494672422) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999036600) (lf 1153055655092715542) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 101165338640532) (lf 900827140743299136) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007659) (lf 7084369475098456277038) (lf 1007659) (lf 1007659)) (node (lf 15101305045) (lf 1130534362313244752) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1153030369411907652) (lf 1613957)) (node (lf 7181017131) (lf 7822230214356251344912) (lf 7181017131) (lf 7181017131)) (node (lf 11953940565910847266882) (lf 738675560435449868) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638257831) (lf 9076536752677232869390) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119757) (lf 900799095143686160) (lf 11611119757) (lf 11611119757)) (node (lf 3288719405) (lf 8264952076524132401176) (lf 3288719405) (lf 3288719405)) (node (lf 990906280788394124) (lf 1130504671606538262) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9224480056519836713138) (lf 8781713109969049321492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 1144000075715338268) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 8265096193911231774748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 1062946279485440048) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513900345131196) (lf 8781442902787499622436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 532509) (lf 963880277192015939) (lf 532509) (lf 532509)) (node (lf 2056347) (lf 9371909855430677545006) (lf 2056347) (lf 2056347)) (node (lf 794705) (lf 1108015261108060268) (lf 794705) (lf 794705)) (node (lf 3260709) (lf 7231952435987167510576) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3375473) (lf 9076734941847163109446) (lf 1368199)) (node (lf 59926672416805) (lf 9298023783451228373008) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 140754333827084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976939) (lf 7674728318260832927758) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667176464518) (lf 702645109250031640) (lf 95667176464518) (lf 95667176464518)) (node (lf 11879686289) (lf 9298059816646293913624) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 792723704772952100) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 6789194535126662774806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838675991) (lf 1144008874291871788) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558581) (lf 7822230229749414133804) (lf 35737953558581) (lf 35737953558581)) (node (lf 5704851481) (lf 1130534360702631992) (lf 5704851481) (lf 5704851481)) (node (lf 17249067261) (lf 9076680879959936892964) (lf 17249067261) (lf 17249067261))) (node (node (lf 6510092313) (lf 1144037459110920259) (lf 6510092313) (lf 6510092313)) (node (lf 16980123837) (lf 7896107282434980642868) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 7231862344203410636812) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 9002902917461288992816) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548871) (lf 3473729) (lf 8781532985775163473976) (lf 548871)) (node (lf 8412526040113556504708) (lf 7379400270195359711248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9298167919530025418806) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 8560181039900245147660) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490135185) (lf 3506557) (lf 8781713156148537688168) (lf 13490135185)) (node (lf 1433647) (lf 6715317487938654404632) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 1130538755930636302) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 6493992585651732906004) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 1008913529116033048) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (node (lf 16577896681) (lf 9002902903167637831702) (lf 16577896681) (lf 16577896681))) (node (node (lf 1677910037) (lf 1008905279020490804) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 9371900847131911159852) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 1153051257985663012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3457359) (lf 8781713129760258621496) (lf 1597587)) (node (lf 15637815463) (lf 6641611572038928285712) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151792) (lf 9372081002112122585152) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 7674521152677973508110) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652990688889487364) (lf 878287698908119056) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 9371720692151699734552) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624713357) (lf 1130533258775068692) (lf 13624713357) (lf 13624713357)) (node (lf 7315529777) (lf 8707691946493453205524) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 140754334040102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 7305658340891777351716) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 963875884313002048) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 9297978763947629002798) (lf 1548459) (lf 1548459)) (node (lf 1810645) (lf 140751448268880) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 7674737338654227218470) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 1153035866970128452) (lf 11074183301)) (node (lf 11611234443) (lf 9371756716550672252944) (lf 11611234443) (lf 11611234443)) (node (lf 14295834821) (lf 792718755963994124) (lf 14295834821) (lf 14295834821)) (node (lf 16577781959) (lf 6789194530728616263694) (lf 16577781959) (lf 16577781959))) (node (node (lf 139279) (lf 963849490866135056) (lf 139279) (lf 139279)) (node (lf 35737416605713) (lf 8264961083723387158552) (lf 35737416605713) (lf 35737416605713)) (node (lf 1062970472298741900) (lf 1130512368188047382) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 9298122869240100470812) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1098975076504469552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089087) (lf 7305739405685070168100) (lf 2089087) (lf 2089087))) (node (node (lf 794649) (lf 1144024264971190339) (lf 794649) (lf 794649)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1130538762373087342) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211559) (lf 9076626843361478115376) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 8265042144118633463824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1130493675953225742) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8560181040999756775438) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 783715955561054232) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 8265105198911463276568) (lf 1466419) (lf 1466419)) (node (lf 663569) (lf 1130511269615927332) (lf 663569) (lf 663569)) (node (lf 69826975031351) (lf 1153018271696814102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832446984199) (lf 864786796906020910) (lf 47832446984199) (lf 47832446984199)) (node (lf 11511056563710617616408) (lf 9371756731943835041836) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549291054145536024) (lf 140754334187576) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 17249067201) (lf 8707755005684329529380) (lf 17249067201) (lf 17249067201))) (node (node (lf 319523) (lf 6346364587667236257808) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 8265096207105371308084) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1153011673955860492) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 8707800048277673082928) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7674737348549831868472) (lf 1138821)) (node (lf 10846928735012479320070) (lf 9297861653864642740240) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1144019871287656622) (lf 7896107289032050409536) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3408255) (lf 9076870070726705397868) (lf 1138699)) (node (lf 61026184060943) (lf 8264843990133075312664) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012101) (lf 738675560972320788) (lf 15638012101) (lf 15638012101)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 1144003925751349272) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433429) (lf 1130512369261789222) (lf 7852433429) (lf 7852433429)) (node (lf 16577798329) (lf 1153035863883120662) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 864791194952532022) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 9371954890327439704108) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1130538759688732742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 7305703377987562766374) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1153052358839484472) (lf 2483134469)) (node (lf 1515685) (lf 7822203192758487072784) (lf 1515685) (lf 1515685)) (node (lf 581699) (lf 9371954905720602493000) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 6789140487533087719438) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 878297594512916496) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959783715651750) (lf 7895990173451506008088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027366541) (lf 140754333892628) (lf 14027366541) (lf 14027366541)) (node (lf 1657385142991847472) (lf 9076680871163843870740) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 83418980840614172431630340) (lf 963859940924637212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 9298023790048298139676) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839052823) (lf 882802294390292528) (lf 5839052823) (lf 5839052823)) (node (lf 2072701) (lf 8781397866791225835556) (lf 2072701) (lf 2072701))) (node (node (lf 990878240020267148) (lf 1008911876090257472) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 9371810776238875213870) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 1130534363923857512) (lf 1810589) (lf 1810589)) (node (lf 3473695) (lf 1153030367398641702) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3309923) (lf 9003074065242245660740) (lf 1543626759)) (node (lf 15771984011) (lf 7896026197850478526480) (lf 15771984011) (lf 15771984011)) (node (lf 8412670170696942895236) (lf 1130512367516958732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8781442890692871716878) (lf 1908841) (lf 1908841))) (node (node (lf 122887) (lf 1008885487811190800) (lf 122887) (lf 122887)) (node (lf 11215908654132681342992) (lf 7822284261949826400280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747471) (lf 1130533258909286422) (lf 7449747471) (lf 7449747471)) (node (lf 16443662549) (lf 7305649325995941199894) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136348821) (lf 900827139401121836) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 9372080982320913285148) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272597) (lf 140754334122032) (lf 6510272597) (lf 6510272597)) (node (lf 14093884496544902529086) (lf 9076626836764408348708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946361873) (lf 1135023662652096579) (lf 1946361873) (lf 1946361873)) (node (lf 4094074909) (lf 9371765743541136310324) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652176) (lf 140754334695542) (lf 140752589652176) (lf 140752589652176)) (node (lf 3326247) (lf 8560172052492199690288) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187975) (lf 3252619) (lf 9076861042636729712710) (lf 1187975)) (node (lf 130304007577771) (lf 8265096187314162008080) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436416071) (lf 1130500273023090702) (lf 5436416071) (lf 5436416071)) (node (lf 16980484331) (lf 8707800029585975410702) (lf 16980484331) (lf 16980484331))) (node (node (lf 44533509398543) (lf 864780748853870616) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 14027399313) (lf 1130517866685792292) (lf 14027399313) (lf 14027399313)) (node (lf 17114783987) (lf 8560117995003019984918) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834823) (lf 1008901980485607470) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 9297978762848117375020) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 680011) (lf 1130517868833275972) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 1153030367264423972) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1466531) (lf 7084234350616960499728) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9371954894725486215220) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 7305703363693911605260) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1153049059767681072) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 9002902921859335503928) (lf 1138823)) (node (lf 12282355879) (lf 6715389541134645952528) (lf 12282355879) (lf 12282355879)) (node (lf 106115691389105) (lf 7896161332227578953792) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 9076861010750892507148) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 6641602569237720039448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 876619) (lf 792718756500865044) (lf 876619) (lf 876619)) (node (lf 1144045712696983726) (lf 1153011674492731412) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 7379508363183486566428) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130531060959739942) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248886969) (lf 8781713111068560949270) (lf 17248886969) (lf 17248886969))) (node (node (lf 10268893333) (lf 1135007172595253302) (lf 10268893333) (lf 10268893333)) (node (lf 499763) (lf 7822230230848925761582) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1130531063778312272) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 7231952430489609371686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3178841) (lf 8707755023276515573828) (lf 4630814725)) (node (lf 1908921) (lf 9371729694952907980816) (lf 1908921) (lf 1908921)) (node (lf 1630403) (lf 9371954913417183887446) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8560027918612425900046) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279629) (lf 864780748316999696) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 6715425574329711493144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611397) (lf 792718756635082774) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 9002902902068126203924) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1008913529384468508) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239992635415) (lf 8265042150715703230492) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 936845489918836784) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 7305703376888051138596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 188431) (lf 1144019869408149568) (lf 188431) (lf 188431)) (node (lf 1466523) (lf 8265096203806836424750) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1071986464089030764) (lf 17114587351) (lf 17114587351)) (node (lf 3277089) (lf 9076861025044543668262) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764917767) (lf 3260777) (lf 8560226107782356140102) (lf 4764917767)) (node (lf 24741897609229) (lf 7379562399781945344016) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 1062934733606715404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 8560117990604973473806) (lf 15638257865) (lf 15638257865))) (node (node (lf 783705509597364358) (lf 1135014318145765392) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460911) (lf 9371810764144247308312) (lf 12953460911) (lf 12953460911)) (node (lf 1504262754050588742) (lf 1130538756467507222) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16980549813) (lf 1153011674626949142) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230220957683957892) (lf 1008900885470511148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 7822203208151649861676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272537) (lf 936849887965347896) (lf 6510272537) (lf 6510272537)) (node (lf 9445881521099734106302) (lf 8560172045895129923620) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509797393) (lf 1144031961552699459) (lf 6509797393) (lf 6509797393)) (node (lf 8389107741) (lf 8265006135112823734324) (lf 8389107741) (lf 8389107741)) (node (lf 827427) (lf 1152999579327774732) (lf 827427) (lf 827427)) (node (lf 3457325) (lf 7674737344151785357360) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3449251) (lf 1153055658313941062) (lf 1646727)) (node (lf 103915460010125) (lf 9298122862643030704144) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 1130512367651176462) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 1153049057485979662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219409) (lf 900803493190197272) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 1130533259848810532) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 7305793441184017317910) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 1144009971319988270) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1130534361507938372) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 9002947946860493013028) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927599370608674) (lf 8264825971336519286800) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4228309039) (lf 9298023804341949300790) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1153018271025725452) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 1153051258790969392) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7305793459875714990136) (lf 155653)) (node (lf 15369347237) (lf 6641530507245635469328) (lf 15369347237) (lf 15369347237)) (node (lf 1040447) (lf 9371846809433940754486) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 7305793435686459179020) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135173) (lf 3416479) (lf 1153051260938453072) (lf 13490135173)) (node (lf 8707709976289488486540) (lf 6346382606463792283672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 1062934733740933134) (lf 128106595147973) (lf 128106595147973)) (node (lf 1040495) (lf 1153055654555844622) (lf 1040495) (lf 1040495))) (node (node (lf 14026940559) (lf 963853888912908312) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 792724804284579878) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 8560181045397803286550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 954870335466537012) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 1153049058962374692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3375433) (lf 8781587028970692018232) (lf 1335435)) (node (lf 11879637157) (lf 8264916043329066860560) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118384) (lf 9371909865326282195008) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 6051207674188580175886) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 878285499884830736) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 7895981166252251250712) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906513099) (lf 1130517865612050452) (lf 15906513099) (lf 15906513099)) (node (lf 7449747505) (lf 7231952420594004721684) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004465171) (lf 819744752848519196) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 9371756723147742019612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364932) (lf 1130537658029604902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753864818872) (lf 6494001601647080685604) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1286299) (lf 954868685058244672) (lf 1286299) (lf 1286299)) (node (lf 11585104751533025017898) (lf 7379517380278345973806) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1843421) (lf 1098992668690514000) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 8560172046994641551398) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 3154468875) (lf 7896017190651223769104) (lf 3154468875) (lf 3154468875)) (node (lf 11953940559313576148996) (lf 1130493675819008012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 1153011674090078222) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 900827137522073616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622097) (lf 9371756720948718764056) (lf 35737416622097) (lf 35737416622097)) (node (lf 1062963874826322060) (lf 882790749182656534) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1130533260654116912) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 9076590807967389319204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794653) (lf 1008916274136809539) (lf 794653) (lf 794653)) (node (lf 9224227824150015983770) (lf 9298167915131978907694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490641) (lf 1130538762238869612) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 7305739412282139934768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1153035867104346182) (lf 1630343)) (node (lf 59926672416781) (lf 9371810759746200797200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 698140415144149006) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 8560172033800502018062) (lf 16040960235) (lf 16040960235))) (node (node (lf 95667109314694) (lf 878287699444989976) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751766673) (lf 9371846792941266337816) (lf 106114751766673) (lf 106114751766673)) (node (lf 663625) (lf 1130500274499485732) (lf 663625) (lf 663625)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1144008871808360492) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 7896017206044386557996) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510157849) (lf 1130537659237564472) (lf 6510157849) (lf 6510157849)) (node (lf 141304359002337) (lf 1153029267752779812) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6510092305) (lf 1144052854756982908) (lf 6510092305) (lf 6510092305)) (node (lf 12685058221) (lf 8265042163909842763828) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 7305649320498383061004) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 9076689893756261417008) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 9002893914660080746552) (lf 155659)) (node (lf 1368103) (lf 7822122127965194256400) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 9371954895824997842998) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 8707754992490189996044) (lf 7852564549) (lf 7852564549))) (node (node (lf 1646737) (lf 3539325) (lf 9076861061328427384936) (lf 1646737)) (node (lf 26941189349415) (lf 7084252369413516525592) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012103) (lf 140747891392526) (lf 15638012103) (lf 15638012103)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114910844559501) (lf 1134996726496591896) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 882796796832153638) (lf 5704933445) (lf 5704933445)) (node (lf 16577896633) (lf 1153030366324899862) (lf 16577896633) (lf 16577896633))) (node (node (lf 3825410071) (lf 1008913530995081268) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 8265105209906579554348) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 1153055656032239652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 9003074058645175894072) (lf 7158066364012550996100)) (node (lf 1515687) (lf 6715398548333900709904) (lf 1515687) (lf 1515687)) (node (lf 1153027620231119024) (lf 9371900862525073948744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 1153003977508569102) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 6715398552731947221016) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906463885) (lf 1130534358286712852) (lf 15906463885) (lf 15906463885)) (node (lf 7047094321) (lf 1153022669609173012) (lf 7047094321) (lf 7047094321))) (node (node (lf 29139004465157) (lf 900809546141335580) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 828759098861748272) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2089211) (lf 7674593222366639472676) (lf 2089211) (lf 2089211))) (node (node (lf 1946329101) (lf 963875879145463872) (lf 1946329101) (lf 1946329101)) (node (lf 1548443) (lf 7379562416274619760686) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 140754334384208) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 8560181054193896308774) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 15772000427) (lf 7084369458605781860368) (lf 15772000427) (lf 15772000427)) (node (lf 15369576645) (lf 1130500272888872972) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 7674638246268285353998) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 963849490866397200) (lf 3154255887) (lf 3154255887)) (node (lf 4362477613) (lf 9297978751853001097240) (lf 4362477613) (lf 4362477613)) (node (lf 5436432399) (lf 936833944711200790) (lf 5436432399) (lf 5436432399)) (node (lf 13724936101522781798484) (lf 6493992586751244533782) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 9371909845535072895004) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1130537658700693552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720444884832141422) (lf 7674674287159932289060) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 532497) (lf 963886874261880899) (lf 532497) (lf 532497)) (node (lf 4362575901) (lf 7896026217641687826484) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 140754334629998) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227943) (lf 1153022671488221232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 9076843028238220197958) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 9298059812248247402512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 747682759824424974) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 8781541969884674048014) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 878297595049787416) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 9298122867041077215256) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 891802896575283236) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386258998) (lf 7231952421693516349462) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 84023517546404981246148614) (lf 878307492130979886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331252) (lf 7084369473998944649260) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054011318296) (lf 891820488761327684) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358772929) (lf 8781541981979301953572) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351843) (lf 6420151563962208682000) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 9371900851529957670964) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 8560036924712169029644) (lf 1990887) (lf 1990887)) (node (lf 3375413) (lf 8781587024572645507120) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8560181064089500958776) (lf 1204357)) (node (lf 10847144912193109418018) (lf 9371648630159615164432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8707908114877520871436) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3441023) (lf 1153052362329145452) (lf 1006739467)) (node (lf 25841409253391) (lf 9297861658262689251352) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638077641) (lf 1130493676355878932) (lf 15638077641) (lf 15638077641)) (node (lf 131407344877742) (lf 8560027921910960783380) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1543675923) (lf 1143997876692082712) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 9297942725255005323292) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 936839992360697894) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 8707908120375079010326) (lf 17248985321) (lf 17248985321))) (node (node (lf 204821) (lf 900819991971561526) (lf 204821) (lf 204821)) (node (lf 1581241) (lf 9372080991117006307372) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 140750777180230) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8707655927592038826022) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153055657374416952) (lf 4630618117)) (node (lf 1908901) (lf 7895990169053459496976) (lf 1908901) (lf 1908901)) (node (lf 614467) (lf 9372081006510169096264) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 7231862345302922264590) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 810737552788455440) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 8264925054926368129048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906611409) (lf 1130493676490096662) (lf 15906611409) (lf 15906611409)) (node (lf 1657384043480219696) (lf 1153029266679037972) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83418980840616371656237060) (lf 963877533110681628) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 9371810766343270563868) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 1130511270421233712) (lf 7986667543) (lf 7986667543)) (node (lf 14020088513050675347548) (lf 1153012775078117412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990895282651873428) (lf 1008913531800387648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1130537662458789992) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 8781587019075087368230) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 9076861041537218084932) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 1153018271159943182) (lf 7047274569) (lf 7047274569))) (node (node (lf 385039) (lf 1008913528579162128) (lf 385039) (lf 385039)) (node (lf 11879702701) (lf 7896071238244798824472) (lf 11879702701) (lf 11879702701)) (node (lf 7449698375) (lf 1130534358420930582) (lf 7449698375) (lf 7449698375)) (node (lf 16443662517) (lf 7674584207470803320854) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 954870334929666092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 6641611587432091074604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167561) (lf 1130511270958104632) (lf 5839167561) (lf 5839167561)) (node (lf 141304358953199) (lf 1153022670682914852) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4362313753) (lf 1144030862041055299) (lf 4362313753) (lf 4362313753)) (node (lf 8389107765) (lf 7379562419573154644020) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (node (lf 3375405) (lf 9002893910262034235440) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13490069639) (lf 3277175) (lf 1153051260267364422) (lf 13490069639)) (node (lf 130303739125925) (lf 9298113855443775946768) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 1130504671069667342) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 8781587005880947834894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288473613) (lf 864774695835664408) (lf 3288473613) (lf 3288473613)) (node (lf 16308953267) (lf 9372080980121890029592) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 1044925283906158628) (lf 15101206673) (lf 15101206673)) (node (lf 16577880279) (lf 8781478923887937257494) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879239) (lf 1008913530592428078) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 9371765739143089799212) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558312547454173258) (lf 1044942876092203076) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17248821441) (lf 8560226089090658467876) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 7379382255796850196496) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 9372080995515052818484) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 7674638245168773726220) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 8781713125362212110384) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 9076689898154307928120) (lf 1204359)) (node (lf 11745419399) (lf 7084324422609508073488) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 1153051256375050252) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 109962102112323) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 6715389545532692463640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 1130500273425743892) (lf 1925323) (lf 1925323)) (node (lf 7449976937) (lf 7231871355800711905300) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 7822230220953321111580) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 1062940781927301158) (lf 134704470319253) (lf 134704470319253)) (node (lf 140753999134952) (lf 9076861016248450646038) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 101715094462613) (lf 1144014371850010678) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 8264952088618760306734) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1062963871671484496) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 7305739406784581795878) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3211609) (lf 8781541999571487998020) (lf 1155205)) (node (lf 1044936280432230564) (lf 6715425569931664982032) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1663171) (lf 9372081014206750490710) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8707601871202370748430) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611021453) (lf 864770297789153296) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 14832672909) (lf 792716006044074006) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 1153030366190682132) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 1134996726765027356) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258023) (lf 9298059818845317169180) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 1130517867491098672) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 7674638258362913259556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 157234323701774) (lf 1144019866924638272) (lf 157234323701774) (lf 157234323701774)) (node (lf 2056371) (lf 9371900848231422787630) (lf 2056371) (lf 2056371)) (node (lf 139653010940118) (lf 1130534364192292972) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178789) (lf 1153051258119880742) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 8707800060372300988486) (lf 4765048839)) (node (lf 59926403964965) (lf 7822284257551779889168) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 1130533258238197772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908967) (lf 8707691943194918322190) (lf 1908967) (lf 1908967))) (node (node (lf 79174434898054) (lf 1144003925214478352) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 1504246260973486094) (lf 140754333909014) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443547861) (lf 6494001593950499291158) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8264925065921484406828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839069209) (lf 1130517868027969592) (lf 5839069209) (lf 5839069209)) (node (lf 9445881521099733975230) (lf 8707745998485074772004) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092317) (lf 1135030262339436640) (lf 6510092317) (lf 6510092317)) (node (lf 12953559221) (lf 9298023803242437673012) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 8560181059691454447664) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10268844165) (lf 3187075) (lf 1153056757825585222) (lf 10268844165)) (node (lf 130303739076749) (lf 9371909838938003128336) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 936833944174329870) (lf 7047028805) (lf 7047028805)) (node (lf 15906676909) (lf 8781713106670514438158) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035389090457605750796) (lf 954852741401444376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167571) (lf 1130534359360454692) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 8560172038198548529174) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870386017198226) (lf 819754099167117364) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288719513) (lf 8265006130714777223212) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 9076734923155465437220) (lf 3195139) (lf 3195139))) (node (node (lf 10773348923200854310916) (lf 9297843639466133225488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 516151) (lf 9371810780636921724982) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7231952416195958210572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 9003083061446384140336) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 7674728341350577111096) (lf 90119)) (node (lf 15369412773) (lf 6715317483540607893520) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 9371900852629469298742) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 8560172032700990390284) (lf 7047258149) (lf 7047258149))) (node (node (lf 1646725) (lf 3441021) (lf 1153052360450097232) (lf 1646725)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 1071941932995690510) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 6789077440436839301140) (lf 8523735087) (lf 8523735087))) (node (node (lf 114910844559503) (lf 1008895936929988632) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (node (lf 9372058511608756486326) (lf 8707754997987748134934) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677910037) (lf 963869282075697204) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 9003074047650059616292) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1153035866164822072) (lf 1597579)) (node (lf 1368229) (lf 9297933711458680799248) (lf 1368229) (lf 1368229)) (node (lf 9445602264933595545776) (lf 9298167925027583557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 6493929531958414721038) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 734172510832263184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 8264916047727113371672) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415693) (lf 1130531059751780372) (lf 14027415693) (lf 14027415693)) (node (lf 7315726417) (lf 7674674278363839266836) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004497941) (lf 864780749122306076) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 7379517370382741323804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990909030104334484) (lf 1107976778201088038) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1024123) (lf 6789149506826970382372) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 954868679756505152) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 7896026214343152943150) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1107999867945271376) (lf 16980386013) (lf 16980386013)) (node (lf 3326231) (lf 9076680881059448520742) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 9002947964452679057476) (lf 11074117765)) (node (lf 7181033515) (lf 8264952072126085890064) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115941660810297348) (lf 747682759690207244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 6494001589552452780046) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 954852740864573456) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 7379517368183718068248) (lf 4362477615) (lf 4362477615)) (node (lf 1062970472298791052) (lf 1130511268676403222) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 68727329415221) (lf 9076861015148939018260) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525703317) (lf 878297596391964716) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 9371900838335818137628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951430) (lf 1071953478740197424) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513899808129212) (lf 1153018272636338212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 204817) (lf 1008916280780783688) (lf 204817) (lf 204817)) (node (lf 1548349) (lf 9371954891426951331886) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 140754334613612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 8707691961886615994416) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 8707908146763358076998) (lf 10134610055)) (node (lf 59926403915789) (lf 7822320286348798918672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1130485979371716622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1153029266276384782) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 774708756306296856) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8265096191712208519192) (lf 12953460881) (lf 12953460881)) (node (lf 5436416017) (lf 1130504672546062372) (lf 5436416017) (lf 5436416017)) (node (lf 69826975260759) (lf 7674638250666331865110) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832446984211) (lf 810743601377476654) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737953558553) (lf 8264952087519248678956) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634328) (lf 1107986673805738040) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304359002305) (lf 7674737337554715590692) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10625756967207180632080) (lf 1144052852273938499) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12685058205) (lf 9298059832039456702516) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 7674584201973245181964) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 1153030368069730352) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9076680890955053170744) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 7895909104260166680592) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 8781541968785162420236) (lf 7852564517) (lf 7852564517))) (node (node (lf 1646745) (lf 3359103) (lf 1153051262549065832) (lf 1646745)) (node (lf 26941189316623) (lf 7379400274593406222360) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 140754333843470) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 7231862348601457147924) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 1134990677303123992) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 7822203199355556839452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852433477) (lf 1130511269750145062) (lf 7852433477) (lf 7852433477)) (node (lf 17249001705) (lf 8781587010278994346006) (lf 17249001705) (lf 17249001705))) (node (node (lf 204823) (lf 1135006073083625524) (lf 204823) (lf 204823)) (node (lf 1515701) (lf 9298122878036193493036) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 6789194543922755797030) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3539279) (lf 9076861034940148318264) (lf 1089541)) (node (lf 1908903) (lf 7084333429808762830864) (lf 1908903) (lf 1908903)) (node (lf 1153027620096901296) (lf 9371909869724328706120) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 6125057700878335901710) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940491) (lf 878296495001272336) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 7084333434206809341976) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771269) (lf 1130537656821645332) (lf 14832771269) (lf 14832771269)) (node (lf 1657385143260479568) (lf 7305793440084505690132) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 46732801187861) (lf 900805692213452828) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 828759096714264624) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 8560036937906308562980) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038557708) (lf 963877535526600768) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2056381) (lf 7896071250339426730030) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 1062977065811017832) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 8707755006783841157158) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 9076843027138708570180) (lf 13221798021)) (node (lf 11745452171) (lf 7379517363785671557136) (lf 11745452171) (lf 11745452171)) (node (lf 15369674949) (lf 882790748511567884) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 8560081961807954444302) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 963877532305375248) (lf 3154239499) (lf 3154239499)) (node (lf 3288702993) (lf 9371765728147973521432) (lf 3288702993) (lf 3288702993)) (node (lf 7449747527) (lf 1130531059885998102) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 6789140491931134230550) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626117) (lf 878307491996762156) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9298167905236374257692) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 1107982275759226928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884832141374) (lf 8560118002699601379364) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 794641) (lf 963886881576763476) (lf 794641) (lf 794641)) (node (lf 8389140541) (lf 8264961099116549947444) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 1130538762775740532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 7305793455477668479024) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 1153049061244076102) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 9371846788543219826704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 1130494775464869902) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1153030365788028942) (lf 1941613) (lf 1941613))) (node (node (lf 3288473615) (lf 810737553325326360) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 9371909843336049639448) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 1130512369127571492) (lf 5436416017) (lf 5436416017)) (node (lf 13798700558169410289718) (lf 7305739397988488773654) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 100615582834835) (lf 900815593925050414) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405154423445291032) (lf 7379517379178834346028) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761939) (lf 1130512371275055172) (lf 761939) (lf 761939)) (node (lf 17249050849) (lf 9002902910864219226148) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 6641512492847125954576) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 9298122882434240004148) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1153012773467504652) (lf 1892547) (lf 1892547)) (node (lf 3391797) (lf 1153035865627951152) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8707755016679445807160) (lf 1335429)) (node (lf 10847144907794593103878) (lf 6420241635954756255760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543153) (lf 9298059838636526469184) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 8781695091172493295628) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3473791) (lf 9076897092324469669996) (lf 9597722763)) (node (lf 61026049777679) (lf 9371648634557661675544) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 747682760227078164) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663150) (lf 8707601874500905631764) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10134659219) (lf 774708756574732316) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 9371729701549977747484) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 1130517866820010022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985273) (lf 9076843001849941131286) (lf 17248985273) (lf 17248985273))) (node (node (lf 3825410069) (lf 1008906383028650038) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 6715425586424339398702) (lf 12953526425) (lf 12953526425)) (node (lf 6510321749) (lf 140754334302278) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 9076590809066900946982) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 7674737355146901635140) (lf 2483200005)) (node (lf 1515697) (lf 8264925050528321617936) (lf 1515697) (lf 1515697)) (node (lf 680003) (lf 9371954912317672259668) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 7305649321597894688782) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 810727102260609040) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651726) (lf 9297942723055982067736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832771213) (lf 747682760361295894) (lf 14832771213) (lf 14832771213)) (node (lf 7986913395) (lf 7674737328758622568468) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7822320292945868685340) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 891809493645049904) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 6789194542823244169252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282651873420) (lf 1135012670153392192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 8265042160611307880494) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130538761970434152) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 1153035864956862502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 9076870048736472842308) (lf 4764852231)) (node (lf 1417261) (lf 9297978747454954586128) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 1044920335097200652) (lf 5839069255) (lf 5839069255)) (node (lf 7047258185) (lf 7231952417295469838350) (lf 7047258185) (lf 7047258185))) (node (node (lf 96216999387275) (lf 1134996725959720976) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 5033746447) (lf 1130537656955863062) (lf 5033746447) (lf 5033746447)) (node (lf 16980549861) (lf 8560027923010472411158) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 963864889196724268) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 891813891691561016) (lf 5839167513) (lf 5839167513)) (node (lf 141304358887615) (lf 7305793448880598712356) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509797401) (lf 1008923970718318659) (lf 6509797401) (lf 6509797401)) (node (lf 4094009373) (lf 7822284277342989189172) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 6493893502061884063756) (lf 942181) (lf 942181)) (node (lf 3391789) (lf 9076680886557006659632) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253511) (lf 3309943) (lf 1153052359779008582) (lf 1253511)) (node (lf 130303739125901) (lf 9371900831738748370960) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 882790748645785614) (lf 7047028807) (lf 7047028807)) (node (lf 15906726061) (lf 1153035863346249742) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 878307490654584856) (lf 5435957261) (lf 5435957261)) (node (lf 8929043885775664726162) (lf 6420241642551826022428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 1130531060825522212) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880247) (lf 9076626829067826954262) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782161559) (lf 1135002774548742190) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 7379562415175108132908) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 1130531062973005892) (lf 1827037) (lf 1827037)) (node (lf 1157564759124213952) (lf 8707800041680603316260) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 55528894341157) (lf 7822104113566684741648) (lf 55528894341157) (lf 55528894341157)) (node (lf 532543) (lf 7896071254737473241142) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 8560081960708442816524) (lf 1925283) (lf 1925283)) (node (lf 3178809) (lf 9003074054247129382960) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1153030368606601272) (lf 1335431)) (node (lf 100617059360903) (lf 7379472327789397770256) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557171377) (lf 9371900858127027437632) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 1153055654421626892) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 684626310546522128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 7084324427007554584600) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663115) (lf 1130504671472320532) (lf 1663115) (lf 1663115)) (node (lf 7449976881) (lf 9002758786880050085908) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161207443) (lf 783712101566103580) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 7896017197248293535772) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 1130533259983028262) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134904) (lf 1153051257046138902) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12416393367) (lf 900825489529700416) (lf 12416393367) (lf 12416393367)) (node (lf 516147) (lf 9297969756748374245422) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 1130533262801600592) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 1153022670817132582) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1220741) (lf 3277145) (lf 9002902928456405270596) (lf 1220741)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 8781388847497343172622) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 878307490117713936) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 7379508360984463310872) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906414733) (lf 1130500273559961622) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 1153035863748902932) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 1134992876326379548) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258007) (lf 9371846795140289593372) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 1044931880975925296) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 8560081973902582349860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237593) (lf 1144021520621748288) (lf 237593) (lf 237593)) (node (lf 1400987) (lf 8265105211006091182126) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 1099008061853302892) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1153052357631524902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3342697) (lf 8781587036667273412678) (lf 1171591)) (node (lf 59926403964941) (lf 7896071233846752313360) (lf 59926403964941) (lf 59926403964941)) (node (lf 118210990497927) (lf 1071941932861472780) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908965) (lf 1153022669206519822) (lf 1908965) (lf 1908965))) (node (node (lf 783705509597364358) (lf 1143993478645571600) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783057) (lf 7896107267041817853976) (lf 106114751783057) (lf 106114751783057)) (node (lf 1504262754050588686) (lf 747687708499165220) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443416757) (lf 7231871356900223533078) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910035) (lf 1008913530458210348) (lf 1677910035) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 9371729710346070769708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256201) (lf 1130531062167699512) (lf 6510256201) (lf 6510256201)) (node (lf 9445881521099197104318) (lf 8781532974780047196196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4362280977) (lf 1135030259721961539) (lf 4362280977) (lf 4362280977)) (node (lf 12953559213) (lf 9371810779537410097204) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1153003977374351372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 8707755012281399296048) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187973) (lf 3219847) (lf 8781695128555888640080) (lf 1187973)) (node (lf 6936768500368374268044) (lf 9298167898639304491024) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 1130517865209397262) (lf 7047094345) (lf 7047094345)) (node (lf 16980484269) (lf 9076861011850404134926) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956877) (lf 954846689523949592) (lf 9731956877) (lf 9731956877)) (node (lf 64324987412517) (lf 7822194192156302082076) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1130537657895387172) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 9076680872263355498518) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 864790095440904244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (node (lf 3219847) (lf 1153035864822644772) (lf 3219847) (lf 3219847))) (node (node (lf 10773348927598900822020) (lf 9371630615761105649680) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 7822320307239519846454) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 7305739392490930634764) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 1153052358302613552) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 8560172056890246201400) (lf 155655)) (node (lf 99517413499013) (lf 7084252365015470014480) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 9298122883533751631926) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 8707745985290935238668) (lf 7852630117) (lf 7852630117))) (node (node (lf 1253521) (lf 3473789) (lf 1153055658985029712) (lf 1253521)) (node (lf 8707709976289488437388) (lf 6641530511643681980440) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 1130534357884059662) (lf 128107132035271) (lf 128107132035271)) (node (lf 909359) (lf 6125057704176870785044) (lf 909359) (lf 909359))) (node (node (lf 11879456909) (lf 1008889885857701912) (lf 11879456909) (lf 11879456909)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 828753601303609382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001717) (lf 8781541974282720559126) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759301653) (lf 1008905283517022260) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 8265096202707324796972) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1062958374113345606) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 9076861023945032040484) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3408207) (lf 8707908139066776682552) (lf 1335443)) (node (lf 1450151) (lf 9371720687753653223440) (lf 1450151) (lf 1450151)) (node (lf 1153027620231151800) (lf 9371954901322555981888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 6789077437138304417806) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887580933094851559428) (lf 702640711203520528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015240155279) (lf 9297933715856727310360) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906463941) (lf 1062934734143586324) (lf 15906463941) (lf 15906463941)) (node (lf 7315726385) (lf 8560117993903508357140) (lf 7315726385) (lf 7315726385))) (node (node (lf 46731190542357) (lf 864776894858919964) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 1130538757541249062) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040507) (lf 7231871364596804927524) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 1130538760359821392) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1153029267886997542) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 9076734940747651481668) (lf 13221601413)) (node (lf 11745468587) (lf 9297969740255699828752) (lf 11745468587) (lf 11745468587)) (node (lf 11953940565910645915652) (lf 1130494775330652172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1153012773601722382) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 954842291477438480) (lf 3154255887) (lf 3154255887)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 1062970471896088716) (lf 891797948437413910) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727329300533) (lf 1153055654958497812) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 8265105201110486532124) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917328870719638) (lf 1130534360165761072) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9335178535360133824700) (lf 7231952429390097743908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 532505) (lf 1135017065582231619) (lf 532505) (lf 532505)) (node (lf 4362575925) (lf 9372080992216517935150) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 1130537662861443182) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 9002839867066505691184) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8781695123058330501190) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 7896107262643771342864) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 738675560569667598) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 7674737325460087685134) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973581) (lf 878296495538143256) (lf 1140973581) (lf 1140973581)) (node (lf 864788446912544912) (lf 9371900836136794882072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 794705) (lf 882795697320525860) (lf 794705) (lf 794705)) (node (lf 69826975260727) (lf 9076590800270807924758) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542169) (lf 9297969755648862617644) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549285556453179416) (lf 1130538758749208632) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17249067233) (lf 8560181053094384680996) (lf 17249067233) (lf 17249067233))) (node (node (lf 303139) (lf 5756068777307456864272) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 9371846808334429126708) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 8707601870102859120652) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 8560226095687728234544) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153029269094957112) (lf 1106053)) (node (lf 56628540203047) (lf 8264843985735028801552) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 7822320312737077985344) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 1153030365653811212) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022584452) (lf 3383707) (lf 1153052362060709992) (lf 900803498022584452)) (node (lf 61026184060967) (lf 7895909108658213191704) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399365) (lf 1130485979774369812) (lf 14027399365) (lf 14027399365)) (node (lf 139654017663206) (lf 7305649324896429572116) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 936845489248256140) (lf 1135014318682636312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 891803996086911014) (lf 5704818709) (lf 5704818709)) (node (lf 17249001657) (lf 9076734915458884042774) (lf 17249001657) (lf 17249001657))) (node (node (lf 3825410071) (lf 1144013272338382900) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 9298167914032467279916) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130537660177088582) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 7231916401692590342182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1153051259327840312) (lf 1409392645)) (node (lf 1450149) (lf 7379481334988652527632) (lf 1450149) (lf 1450149)) (node (lf 565315) (lf 9298167929425630068808) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 6493992582353198022670) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 7379481339386699038744) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906513093) (lf 1130538756333289492) (lf 15906513093) (lf 15906513093)) (node (lf 1657385143260282928) (lf 8560172037099036901396) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980732527781374738436) (lf 954852741669879836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 1130504673351368752) (lf 7986667591) (lf 7986667591)) (node (lf 2056427) (lf 8707610890496253411364) (lf 2056427) (lf 2056427))) (node (node (lf 846763051944411276) (lf 1008911880586788928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 2072797) (lf 1130533264412213352) (lf 2072797) (lf 2072797)) (node (lf 3440927) (lf 8781541983078813581350) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1153049061109858372) (lf 1105927)) (node (lf 15772016811) (lf 7822239221555506102288) (lf 15772016811) (lf 15772016811)) (node (lf 14295801989) (lf 891797947766325260) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 8707655914397899292686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122891) (lf 1008895936393117712) (lf 122891) (lf 122891)) (node (lf 4362477585) (lf 7379562404179991855128) (lf 4362477585) (lf 4362477585)) (node (lf 5436399631) (lf 1062934734277804054) (lf 5436399631) (lf 5436399631)) (node (lf 16980549875) (lf 7231862349700968775702) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670533) (lf 900814494413422636) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322647) (lf 9371954881531346681884) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1130538758212337712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884832075838) (lf 8707691955289546227748) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 794689) (lf 1008922871206674499) (lf 794689) (lf 794689)) (node (lf 4094074925) (lf 9297978767246163886132) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 140754334679156) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309863) (lf 7674728336952530599984) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844167) (lf 3162487) (lf 8781713137456840015942) (lf 10268844167)) (node (lf 90673421238059478307602444) (lf 7896161305839299887120) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 792718756098211854) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389500973) (lf 8560226076996030562318) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 819744752580083736) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 9298167903037351002136) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 936838892849070116) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086115580952630) (lf 7674674279463350894614) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 1405158271937331224) (lf 8264961094718503436332) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 761931) (lf 936856485035114564) (lf 761931) (lf 761931)) (node (lf 17249050817) (lf 9076689887159191650340) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 7231916387398939181068) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 8707908134668730171440) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8781541992974418231352) (lf 1597573)) (node (lf 10847144912192639614982) (lf 6641602564839673528336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806208975238779568176) (lf 9371846814931498893376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 1153049057351761932) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3506559) (lf 1153055660864077932) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 6420241640352802766872) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 1130494775867523092) (lf 1663051) (lf 1663051)) (node (lf 139654017630382) (lf 9076536755975767752724) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12013707411) (lf 774704902311346204) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1044926383417786406) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443580601) (lf 1153049058022850582) (lf 16443580601) (lf 16443580601))) (node (node (lf 466969) (lf 1008906378532118582) (lf 466969) (lf 466969)) (node (lf 1515673) (lf 7084360467899201519662) (lf 1515673) (lf 1515673)) (node (lf 8389402717) (lf 1044949473161969744) (lf 8389402717) (lf 8389402717)) (node (lf 3260685) (lf 1153018272770555942) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 1908913) (lf 9297942718657935556624) (lf 1908913) (lf 1908913)) (node (lf 1614019) (lf 9298167937122211463254) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 7674584203072756809742) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293082253) (lf 819744752043212816) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 9371729699350954491928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906513037) (lf 1130494776001740822) (lf 15906513037) (lf 15906513037)) (node (lf 7852679219) (lf 8560181044298291658772) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190675) (lf 1008892084880957468) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 7896107269240841109532) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 1130512369932877872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020088513050675216444) (lf 7231916400593078714404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414155484147122316) (lf 1135012667535679552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 9371846805035894243374) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 140754334580840) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 8707908129171172032550) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2617434119) (lf 3211625) (lf 1153055658179723332) (lf 2617434119)) (node (lf 26941055131685) (lf 9371765723749927010320) (lf 26941055131685) (lf 26941055131685)) (node (lf 6912925767) (lf 1130531059214909452) (lf 6912925767) (lf 6912925767)) (node (lf 1621353597059760200) (lf 7305739393590442262542) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387271) (lf 1134986279256612880) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524526737) (lf 9298023787849274884120) (lf 97318524526737) (lf 97318524526737)) (node (lf 7449665551) (lf 1107970730551590934) (lf 7449665551) (lf 7449665551)) (node (lf 16980549845) (lf 9076536757075279380502) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230218758660702340) (lf 963877534184423468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1130512370469748792) (lf 6510272585) (lf 6510272585)) (node (lf 9445881521099734106334) (lf 7674728330355460833316) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362313745) (lf 1135024762163740739) (lf 4362313745) (lf 4362313745)) (node (lf 8389107757) (lf 7896071253637961613364) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 7674485122781442850828) (lf 827459) (lf 827459)) (node (lf 3440941) (lf 1153029268558086192) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13490135175) (lf 3342711) (lf 9076897071433748742214) (lf 13490135175)) (node (lf 130304007577741) (lf 8265105194513416765456) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 891797947900542990) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 8781695092272004923406) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398541) (lf 900809545872900120) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 123159329702032) (lf 1062939682415673380) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783975) (lf 1153022669743390742) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 1144009973803499566) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 7822284272944942678060) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 1062957274601717828) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 8781587017975575740452) (lf 3162371) (lf 3162371))) (node (node (lf 10773132750418740527108) (lf 7895891089861657165840) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523358271) (lf 8265006136212335362102) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 8707655913298387664908) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 9076861030542101807152) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 8560226100085774745656) (lf 1597575)) (node (lf 127005875298439) (lf 7822194185559232315408) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197728433) (lf 8265105220901695832128) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 6051198666989325418510) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 734170311808974864) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 7379472332187444281368) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772246155) (lf 1130511268542185492) (lf 15772246155) (lf 15772246155)) (node (lf 7449944145) (lf 6789194534027151147028) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 8264952078723155656732) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 1071947981182058534) (lf 121510330671253) (lf 121510330671253)) (node (lf 135256306679992) (lf 9076897045045469675542) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12416393365) (lf 900825483422752832) (lf 12416393365) (lf 12416393365)) (node (lf 417835) (lf 9371756733043346669614) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1071971070926241872) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 7305793449980110340134) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3293529) (lf 9076689904751377694788) (lf 1351813)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 1613893) (lf 698136016963354636) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 9002749776382260445198) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 900809545336029200) (lf 10537246853) (lf 10537246853)) (node (lf 26941189365777) (lf 7822230218754297856024) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062970472298791108) (lf 828747553654112278) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577880275) (lf 9076843000750429503508) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 1144003926019784732) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1130531061630828592) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131228) (lf 8707655926492527198244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 237585) (lf 963880282359513160) (lf 237585) (lf 237585)) (node (lf 2056363) (lf 9298122879135705120814) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 1130537662727225452) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 1153055656166457382) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3285391) (lf 9002947965552190685254) (lf 1237127)) (node (lf 26941055082509) (lf 8265006115321614434320) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 140747891376140) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908937) (lf 7305793436785970806798) (lf 1908937) (lf 1908937))) (node (node (lf 95667176464522) (lf 734172511369134104) (lf 95667176464522) (lf 95667176464522)) (node (lf 12953460909) (lf 8265042148516679974936) (lf 12953460909) (lf 12953460909)) (node (lf 1504262754050555918) (lf 1130494776941264932) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139104664330421) (lf 1153012774138593302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192343) (lf 1135001675037114412) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 6510256153) (lf 1130533261190987832) (lf 6510256153) (lf 6510256153)) (node (lf 9408965512754617893054) (lf 9002893903664964468772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509764625) (lf 1144037461594194016) (lf 6509764625) (lf 6509764625)) (node (lf 12953559197) (lf 7822320306140008218676) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 6493992581253686394892) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 8781541988576371720240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13490069637) (lf 3375485) (lf 9003074071839315427408) (lf 13490069637)) (node (lf 8707709976289488486564) (lf 9371954874934276915216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532530700077023300) (lf 1044920335231418382) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1135037413930598572) (lf 1153051256509267982) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316511015053) (lf 954870333587488792) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412501) (lf 7895981168451274506268) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 1130538757407031332) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 1153029266813255702) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870386017198214) (lf 900818892459933748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639129) (lf 9371810775139363586092) (lf 12416639129) (lf 12416639129)) (node (lf 1827027) (lf 936857584546742342) (lf 1827027) (lf 1827027)) (node (lf 3285391) (lf 8707908128071660404772) (lf 3285391) (lf 3285391))) (node (node (lf 12148121765) (lf 6346382602065745772560) (lf 12148121765) (lf 12148121765)) (node (lf 516143) (lf 7896107283534492270646) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (node (lf 3473723) (lf 1153055656837546032) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c01590230cd3045c1e1866904a5474e2e881b5834606d28e0c19703263a923ead1d90fa9393e30c90fc836b16c40da41fb83ce00c413281fa9baf02347278dd69be704540ab4dd7a38e44442e84dd59baa37cc6eb80f31c95393e248848f00f2022c04691c1238e101c20491dd097a1a547f34e4da3a603bc07c8e4d0d4a393a8e9d1d301da06e477251d39c9639c43538e6e9fcf474c8ea8fe701da1a7473851dd812a03628e0c08d2382471a8edc6831ff93fae0e28aa49fcf3fa47f5869b1fcd46661d1919910fd47664418890a39704f48e551c9811a472484e85d0844307b43258220a393472424791d78ee6173a8b7c40722dd475635180ef0d3e39328e9d1d301de03e472851d39fd603b473951d18b4e46f28e6c393085517460e691cc8b9f17442ba85ce901b2264400c3a3101a20028e7c8930fe721e43f951cd838a06fc54851cb8b5a426a8e4c08d213a46f28e3c1cd038a072c56a4abf8a222afa8e2d1bd2387068c0da51c18726108a3aac755237f101c34851bd839607140df8a8a9be703b40738df283a307340e8486990fa21a28ddc09501b5375607780f501f237528dcc7530d1d46de0f78249005546d619a8216a367101c21151b185121a4a8d7c01d0bf546b6218805b08b146ae3e0886b90be21aa8d4c2ed078521c60f686470bf51fa643887e8a34f1a5c42a51a58042036a8d1c247055d32b66b1830319594686442883390f220ca8cfc725216946760208450a33717ec39686bf0b21466644787faa32f0fcc20b5195879a1cd2221c42f0885464e43d8818a32315f42c784c0a31f079c0fd518d9652071c54647358e4a1cd28c5c05f011d46260e089f0a30f0abc34947338e4a1cca8c2c72507a61cd28bfc72d22fd460e217860308f2110a8c0c7950f7d45fe35d8590a2fb0c0c302803503f945ee301847b0cad45e60f48057066608548bbc36d22eb1f1c43d87f48dbf1b7c3a15173822a05528b8c5a9089213020eec5b703b945be12382d5056945b639485ab0dae1d1a0eec72b0ed610243ae41d183a22a440eb8ad483a307440ee8b2e8e8b16bc3a2442d8e521d0c3a286b90c2e17ea215c42d074a10aa3bec0210036036a3bdc00d0efa1dea8b4c06b22d145ae39586f10eb615fc360510985aa4382004c009000244228b4c4390a861924233477f881e1d7a28ec60503f5145e28b851d0b210aae04c82ab01b11de63fa87f90ef21dfc437885922cf1bb42ea8656a28700240009142a2cb1b7438f516385da0d528b0c04b02ad457e3de87f6a2bb00840bc515b90f621523cec77f107a159a003c00700021e741b65159822a05f23afc72b0ebd455e42f87f88903120489d5155886e07ac026802aa2a713f42c8479d82621e743fb51518a12159a241c4832289453e8a486568f3b21f43ce514d8a7216428a5cc87190a16428a4c7bd10ad205642588148f7b21f43de5147890e451631f913a8f8b0454024832102ad1e0e3c187c4813b069c04e51438c06195c8818444a213159c8848444a283217c41e513f8136036a89ec43908c144ee21c8462a27319341585133887244ca189c3130c3e1af437051378f121ec285ec02102ed20a685e8828a26b198c34751338c9a118a898c1ed044144be08a8176a25b1a6c7ef512b89de17223d4c5a70f5144a61f481b2a24f053c09e802aa24b04e40a4802a836716b40d951238b521492890c649223f10e4233511d8872193423351118346444288dc3df085144663b387690ec230923cac8710f29445e2d681450a55443e0d1910e904b223c412479f90be1e7a88ac7290e89444e43e88108f131e24414483591061f523c3c787106943fe0d190fea22316c4887c3df0369443640a884b0f85442e1ee90d6a213204443e883aa13b16c484e50ff8b6643fa883c3930cbe1c823acc72b0eb1441600480010c06110c32b9103902221f442b5101834e036a87fc3ed036943f6331867ea1f70b6486f50f9911a1aba87bc7ef10f2221287ac6430d1d43ce12382b0a1e317ac2f8868ea1df177c2f0868ea1db1a0c87186b18d622236446888f10c143ae393868321d3432433788870d5e21963c48864a1930f5486450e7a15621fa872c1bf14d9438e39386830e9543861ee8422a1bf0e4421150dd870e428a86dc0bf036943660f781f10785435e1238282a1ab12742c850c38e4a430a3d3c8830f4d434e3c78416a1a30f8c12382d303fe433c25b827ea19f07fc1f1827c8fdb220c3f650cd887610f42c848c3918622fc01550b3a1661aca865c66f04d943262cf866f0e71429e12383e30785218e16582cf14391e3e85888068f0b1c941eb866f0d5e2184431878f0f0a209444090a6a18f0f940a1909aa18b06d40d883e502ad430e2cf8736a183187422850bf8f761a5e43d87c68d2b1a542f4869681bf037c00c80e09017226420b878d8f1a202a3f1c78d0fc51d3e393874ea17742ec3a750bd90ce225285dc8950fbf219c3ef47db911e1f6a85cc115005542de27e8526a16b1abc39c90b390c642c64418880a15f017406d47ab911e1eaa856c8970f6721343d950ab911e2232854c88d112a1e3c3c4887f1052429e39c856f09b942961c290a387b6108a850c3e304fd427e446888f100942760d180c10f530fa40da478b8f161ea20d9c1a3028a06ca84dc1a30365426616286870d61) (ReplayFast.packedGroup 6 0xcfc9434cf18c023dec3858f788a2f10c493f400799e233bc2848007060e145c7bc51d58232164228fc51f23a949f6295927d0cad4a163149284a51f07a414a8214a51b10bc222528b83d2085a2ebc1e90c5a175a04cc66501314a26295862b242212f47ba52878c5a07a410b87d110064a1642e887722cd4a0e3269270a5033de438a8f7ca4e749cc7bd527f8a62116293ec60123c9482e0f4920aa4f714ac32292798d423dda93bc62d244d49d630091e6a4e7192c938c52b0d4e1a847ba8f7d1eee46e633191b8a4df440c8f3526d822606240b548538fa217744018852a4d711a489d5269887201ac2a18464a4cf015c0c352338b52149a7b9d17506dd1bbe31f921e8a571bbc7b9863f0a5611a490fc43900c6118a377cf730dde3d947b98f4b045a3cac02d8639243e3dec2978335236a1f4440188772465487e90f8f72a4cb0cd48bb91b4a4c70084071522f8f8e21ec3fa922e8ff7223c3fd83a2a42f19742fd452ba42e14aa913c1e9244d49860b18458a4bf14b4196817aa4bb14c4218925ca3e314d419b91f0a4bb18e4150925b866648a22eac42f032a175292cc03d011d495e32f808e8a573dcc2959255887218fc2458462a4771bb491d87d0a4471c041ac452b9ee61bbc91145298a5215dc29545d58a1e00dc2b3883b107e21f4425881110ea11142ea86eca447488c7b2524580b64912911cf4b045a3cac911863900b614bc19a9221103e212c43a92338dda1ad491952538e02152a928c1931d2104be0d5812ea49f10dc22842a185421162926c5ad036117862f08692a497161c2c08544a493282452c83df035d491e7a58f3b082a2b3c21190a507be2a348e981ab1d2148e61d482ae8f4321ec3d045d98bb2174c2ebc333042d0c662eb85d50ba614d48fe8337103e48e4376431186320c441e15245a4420a848dac1e9236948b619a8333245a3dea921c8110a1e21f441d856aa42b17b42f7802a89770a2406e44a988620cfc8fe92290543485440f4271897612a42c84099854209c404c8252a483129c2c8523f8de217ea91ec52d08cd48ee4018876909f21f442785dca473212c43a486f90f621ba91bc09501fe037291ac00302d548ce7bc87131ef946d631b91b4a463198c349515983364562917c41506dd48b62a18ed28ddf1c647be46eb8dde176c375522b83d218dc19f8216a45307a431c8216a44f0a3410a52258512038a911d21f1ef5488621886350a5e116290fc70d1ef9487615480dea43745dc8fd52198636055a90bc05d1c6e017c0dc8ed2a42b212c3e752138b0212fa908c5ff0cad483e32187050be21a62906d19310a9482e1478214a33b10bc305850d0889153621c84852339152e2a5857f0a9948260369132a40f13f42a452058d7218742fd52038a1e11128f8d1fd23e205aa860c4372181480619f91faa3e347c440e51ff8a622b728fec6350a6a11621adc64900c611921acc359075e0d6a8bec1e722f947ee0f491f4a3f3004c0078176a3ef003c0bc51f58c5a015c10b445f8872117a0c3c1e90226061c199821702d647ce3e691f190be1e8a195c06908c50ca619583a7065147be2d091ed8b6a17228f5c1450b5a149a8f4c4ef23912d9e0bf8bdb07ae2d7a0bfc3cd078e0f245b3417b82fe006c0bd51d3822a054a8e4c5a10b9142ee01080b12189407e44387d990ce1f62726c1b1022a4312334c079010a022c046848f0922472433483a7074a0ea41d58e4d046a089c8e985cf083e46f41f683e5237a169c2e485b50b6e15fc15d82e7203e0ae48dd90baa03f43c4877901f08921b8280fd0f10e3e190c3828fb31bae149c80f51e78c56195a8f2cf7d0e0e3de28f1c7071ef9478611f829a9c9b19a40468e4d23a7474c8e351df8c4208228ecc351069608ea5b0c26516c1475628c8590a3a70f7c2e851d18d06471627482cd0f0942d614d88819102220c3ee4fe7812a030a726c48f0b9e1dcc33483ab239212442478079010a022c04690b5237a408c1f683e508963f9c1048e4c9fcf112c8de85a71fce37540d880db0a4200848624fe7a37a169c2e485b72376112425e86e10bd617c43478fe69c9b08ec1d591bd0b4e17242da91c523761c7c25e8e4d06a205fa8e2d1bd0b4e42ec6ea50b58cd212442478079010a022c046822b216a37541d591bd0b4e42ee06d80210892431285ac3a9074a46ec15790b5097a3f9a85ac5cf0ece1a52334c491091e01e4045808d0cd242d42e7877323a217248e291bd0b6a46ec84d8dd7097a393285ac48f0cd2173c8e4808d0576475c8de85a70b9216dc3b68449203f071480f5023838a072c4785021860a45e280fc1cb153a2b645688ad707ae13a4393859b0cde1a0c85a4fb388160d4a72cc5f90055375e08a817898fb13a463e4669a3921214248848f00f20214045808d1bae08d411782270ba2474c23491c705b24774334841b1cb213a40638e748cd3477425d8669213539660e281cd156531f606586871ce519a60d18437097a02c472c8669032e13a463e8fb3203e1a6c26b9058a03f135c82d4fb39f66417483e8f771b4218b402d860521b2195c01588550222045443d8f0d0f4214c4199816a8cd319a4738c72b0d2919a686c866898fb39c47378c7d0d36436473986698cd200aa72dc29b0e4e42ea72cd01f01de39643528e5aa03f356c80f902121b2)) (q (ReplayFast.packedGroup 6 0x2c004805f0a563cac316865106be05a40298e3708ce05a479580090872002c02f8461245a14ac143800b03323a44004843900be11840b784630bbe17bc29f80410a9a00ac24e800682d33cac00484390016017c230922d0a56118c2ef852d22d23dec31691b5250e1f443e3847b100621ec7ab884110ee1fd42a686ed0dd60dbc28486b50e92104c2b28f791efa16f40b4446788ce010401e8f571d221de623d910288cf023c080823a850f3d5c23d828682d31b5c3ba400980160024795822b1e9605a40cc8115007a193442e852b090a3d5c30184690872017c8b484671ef614b431486570ef221641b6885f05ee20f48a8815682d30024795864d0a5612147ab84690872002c02f8e910a1e3dd4408887d10764312004c52b0c5a21742428f570c0611a4005828722d23dec0b4803d022a459c769852d0012142428681571ef20bdc18d8f4b0ef20db28b3c52b22b7180c10b44458016045401e852b0c0610bc2224ed38016017c6eb41698a5618b42428f5708d205a210bc62d03d2469c10b485d8a5612147ab84690016017c196808d22d23dec3149103225e3a423d2c31507850a1e295862d001606640b4d1031d21002e769885d1e96062c00580611da60a1c02c8f650c9a44ec295885d1e96002c769828700a238dc02c8f650c9a10e40308469090a3d5c30181691efa119c29680090a12143c2868e911ef200f4046808b0e0e3dec314877906da0bdc8d2815682d314ac769828700b23d942428f570c0621747a58469066e05a47bd80090a1a4792143c85d0016018415087a50c9a49aa140c28107520a1a42ec22b00150a8e15182ad24f23cea0c3c4852275002e7698f2b001614ac02b82a1030e11a40318439046a3cec3508f7710ba19142338f7b0a5a49fa42ec05710ba0a8243ac03d0a56180c2178021012a37940198445888a467428492191ef12176324823524e120fe031911e8f47015c0f4926d23e647d21adc6492275061e02b82a100c608d479d927b2275002e7698f2b00ae0a8403184390a5618b47a587a5066611a48fd87c90fa21f1c3e6887d100621ec42f879310821fd43d1818f08f60dbc1b68f5705ee01041ad818702d63a4408880030016072c0e781c10aca14242a681590bce029c01580b11bc90d6e21c835a8f4b3b4c15084390a563d2c0c787a51e5607a4316833323ea1f44401884110ba45ec32b8f570bfa12142a685090ace0d6e296853306b63dea3d2c2270f4a482415047a5811a14ac7a58ed3031e456c3148533066e1de4942836d10060bdc3d2926d02d63a44088803d02ae14242b3883d107e217c425885910ea459a8adcf7b05424a0c79d50c5a47a159a7bac037240533c601080c28c97018c25cc645227512a631491a724010a86150925109523b4c29582a1030633bc01e81150c9618042ff86031ef23dd47ab852102aa12e425e90c48c9712a4769811500be14ac7b284750c960a840c188198c564a048ad91e6895314ac7b284750c960a840c786d3095233c47a546d383d218ac21891e710aa21ec3e3881924c2085a325cf2b0542192c748929100c2060c0c686d31da54a4615091e3832e3d2a8b9c2f702ad192e0c982a08633200c3e842a18c9614ac7b2862b086211d4150819f03323d2c769853108b2207c42587cf0632175c79543198c960a847b281991da614c429584750c5610c422c8f7d103e212c42d819f1e96089c79d852b08ea105493a92911ef21c1c7bd42a1863214ac7b284750c5610c415091731da614c422c881f10961f3c295920123c54a262bb854485430c642958f6508ea18ac2188f4b22e63b4c29882a10bad45ce7b2852b08ea0c64325803d0c5633bc02f8115250221ec42a917b24ea48447ab8f791eea12f429084b9218a45ca940c1e908621f1c40c821708b249f6196852d02f90c66795822b06311b4e1a4912e86333d943258f4b0da63b4c295862b086211d42988459103e212c42d91e7063249f47bd46d39eca0454940881f1096216c36982271e751b4e29584750c5645ec8f3927524221a847ab85fd1ef23dd47bb84370a42198c8b086d310e14a06030852b08ea18ac2188459244214b47bd835102f949ce01e805f011e04548b9802b017216c492fc49d098920e60d580a68c973d943258e911072478e7bd870f1ef920e629584750a5e488440c887b1072159c28892808ff316e43bf464b9eca497c795864b0a563d2c23a92451ef63a44043808d23c63de41949275060e144442c8a3f10be1fe441e837103c615aa92fcf650a5618ac74884751e96440c7ab864b044e021c0468f3b082a4924939852b08ea488440f884b10b64a22325cf4b1d2214ac315864b1e56497c7698531030d497e29584751e96192c79592451ef6497c43d885524ea479292fc1e90a5618ac21887c71032085c92f8458a3e314b40bd464b9d223d2c8f88f7b0c96089c938d2711e75440e01b917b2206480a8f8c52b08ea14bc910881f1032212c43d885b1072159c28485110a1e3de47ab861d086e010422892971da6044c8f852978a120104295862b19de022c3349289242237947ba81ab097239344f35295a36a469e8d38656a527004406e51f1886247c2948c62b066e14d43bc836ea4933a446778de5035603cc92450bb8b6242ea418c8831061480e21786032405490625c9240a4ff) (ReplayFast.packedGroup 6 0x3cae1168f2aa267180432b50a98066460a7bec4cf000d223e305928c80f73df403d8e23111e42a47bb8e35031a47fc7114f29899e3ca2884c62d0c723d9a795cf2b1c71440e0e181cf14122964874c3df213542a67bb8f7d1c6a01ec71185312152223c0038237010e213453350a99eee223c0c1807b000e3df471190a91c713b5e2978ed6a1b73d1c74587791e99432e2d881b0a193133c6f14dd39ba6460a862c5810b91430e29885331edd3b362678ed09d933b547668ecf1dae3b243018053108142a671a80590a6218ac22c881d228217042b44f7d9eee01ec00384cf03723b427bdced11ece3d247948f6d00a20ccc30082169ef314848604f7780c644f27bac06310953dae2678f669ecb127404e4f5799d633b42c84f4b86660cd476b4873a5161d1c3e7416980be05e203dc05f02d2004c0bc8f4b00be21cc4258169007a00ec03d80069e97017c439884b02d2010443ac875000d21ce0b4801300be21cc0bc4f3b8d5638ba6e9c00d101d21ce71e800702d2010401d8873007a01ee03d8dd290e7017c4394f2b8d56089c7174e3d80be44f2439d13d1c7a3d9c23c8f5482d3017c0038169227a21cc11c8f2a90e7017c00381691e7644f44394f3b80be44f411a8f2b9c623b4e2678f489d23014c93b4e4d8d561a8c7c04e3d88e611ac7ac487390e6001a0b4c05f000e05a4113822d227a21ce43984cf1c5e1aac71c4e37815600aa0b4c05f02d2223c71b80871c7a0d7c11d80070b82065c56f8add0b9e133c297870d1c8138f689e8f39082a001c2e0819715be475c5674e37911e05a4003884d00be44f471b84cf1c5e170420a8a6923ae296271bc35f1e7210542e08de594b22144534488f89c6001a43cc89121621ff2428c77308551e4e31d913488af024c0d5802f014e07943c9879682d3017c11b885102d2021c16d8457000e21f426786951c5a49142e081971c822b7c3a985ce88af44f400388790d2a001c2e0819710f62b7a0b4c05f227a001c0478183033213a40038dd302d2299c44784cf08ae38b470f8e39248a17043bc8e4114d238cc32185cf0ece0a1c878832d0e0905a60038f671d1e05a425e86a58d4a3da26e9c8831c6e133c70f8de51ba538de6f18e8f1bcb17040d58a69141233be2d381b0911f21f443c488381de03d46e9487d899e133471e4851846e017c89e8851000d21ee2db87670b46173243cce3509a23daa43ac47708e23d52439cf390d563d9a433cad503822a4242fc713085521760df8b3890a311f42388f66888b1934222484d81de03e4717484b8c7e1112066c0cd0ef50a1e02d82869093066493948478e4a42a2422c1a31c99210e39290e8908318b494a483d80b6497241dc3d7219520ae23a92748bb3015c2ec481f886e4812408c43123f9200e02d925a8a3b079c28e46df8e521b7a3ffc5b121b51cee392873a83f3079c0fc41f783ce07da0fec1e703f911062178440888f10bc223421183d2084222cc43108b108560f48214842707a410947518e4e1d423a6c7270e991d2e393874a8ffb1c9486447378e4a1cda39cc7250e711fc623d8f748ebb21343ae47ef909a20aa3a3c84b0e8d1f46425881e8f33212c3cc479b90ce1e6a3e3c8790fdd1d6e441875a8eaf220c3ab4777911e1dda3dcc88f0fe11ea642f88728f27217c3dc478190fa1e4a006c87b0019177642885dc8ae7211c2b94777908615ca3aec8490ae51d6e422857287471ffc1d147578ffa0e8a006c77700191d1e3c0800c8e8b17c433f4743834649323a0c05b24510cae21c832a8e7f07ac8ef41fb8c1207ea360c7290e8919ae20391088557019c155456b83461ea208fc1a5023d14fe39686c084a707bc129452b8e561d5a283c72b0eb5119e395875c835f068c0d741b1834606c20dbc1a3036d08260f5820888cb1cbc33544638e521d0a230c7290e811146394873e888b10e423242f583e20bd21a6c43d0a0d0ab6394874685470f6486142a18c9249a204cc1ef01310a1e21b84752452085c3e885fd1006114442085090ad505a67948f550c5a1de2005c05500b638b2004c3b707620d52003c00b0116001c7b282a100b63cac1158f4b044e14ac3288495032e19a479d8f4b082a001c7b282a100b63cac00480551c6e27c4215876913fa1a0c7bb82ad0d29002e0038f650542002402a8e370016017c0b4807d01fa0a1c151912f1bca001c7b282a100b63cac1158f4b044e00240058cef1d2206440d59247151a0e940d742a3800e3d94150805b1e5608ac0b4807d050e089c7a580551c6e03f46f2800b00120d340cb9246850f001c7b284750a5505a60038f650542016c795822b1e96089c79d80090016017c295808f008200f401d8f5708de105492440e189fa1512004c0071eca0a8402d8f2b001614ac02a8e3700be002404482a301c1002604380071eca0a8402d8f2b044e3cec005819d1e96105429580071eca11d40cc82a100aa38dc02f91bb2491001e00380090456478a004c52b001212147ab84691e5618b40f480070306002c02f910322f63a4442b885510fa21ec40887c702d23d2c2228001006608546f28289046a3cec1468e3701fa21d406e4169832e001a004c0070872002c02f84630c8a3ddc0cb81691e95001e004800b00be44cc00484390016017c2318645000e3d2c7bb81698a5608d43508f3a800f))) (q (q (ReplayFast.packedGroup 6 0x3b460978ecd837239f2749c06324a937062679070855311ec845847708da42048a39070825f08dc8458dc120a611ec6e09053045e3e1c11b908b055238640188605046a40b4097803d1d8a45f43e18dc3902a110a6e0c22f1f0e08dc84586051d2608d481682271f72040402e8dc108d2023424290711c82016c10b8855066638e478d802110313706020822f1f0e08dc84582a91c3200c43028235205a089c7dc810100ba023c6e08ec51ef2066484a8f1b060a015c0fe90bf0bad370611a902d046e422c02e8101044e3ee4020808f030608bc7c38e931b863704181917d0f821ef48ab885706da3904199847d08ea3c6c840907109ee44f425684a10b6a4532097c12f046e422a749c62d113b089c7dc412f913a0aa470c80331d9a060c0888e931d8a1fc428788130f3e04ba749cecd033e40b41138e931f713b36080805d011e08dc113908b1f720aa444e862d1c320084720885710aa444c71c90a920e21224840489d855238641138fb90c5a227484090a92226215c720489d82020aa470c8227046a08bc7c380310c0a3ee4816805d1d9a1224046907100b622740b288191e353b36302862d011e3a4c762914f22f93a4e0cc8f1b00ae0ccc8ad42a99d260aa48404ec982860f9474bc5b121352276301889c9d270434747c05d23753a2e3bc8ec49c8308bc7c386050cad0aa602e86ab1fee1a7c84882a9246d38fe042908120a639f43558ff700a6180c3168235205a456c3bc865706663b1442b8f1b0332444c3de8115045e3e1c71dc039251a07f42849172899306e478d44c3898615e426445d58a6218d419b85d49bb71a5c71c87410042376a0b2c63900b607a42188697232638e43a08459012205940064e398c72016c25dc6970976085271ac5311dad38ce0c7836e8a2f016428b4ac78d9e17ea005cac700163cac003466586f6108a13ac3c304a709d433282529c631aac34f8f409c5b0bb41914e23823e00aa70fc5330dd92b1e7be8ac69bc71aac0034253812e094a6e9c70d0b9d2b1e0058ac71ba608b47b34ac7800e1aac5634de1a1863b42563cac70015374e005806122392b1e0308227223a3ce2441c6dd0a45216e31d92309083148c0ab482b8b6243a23d1d0f10e091a9602b85d689530c6c29140efa4861fc203dc645223d014619f85330f45002e03d865f00f6001c005805081d71684292400b801608ec03d800701d603bc03c8469090a1a947168e330c0612a4720870f1c851a9642086ab1e6e180c2548f430e1e3d12075c00b00f6001c11d80eb01df3cec35584cf1e7103ae03c808d010a11a424280eb1c4638b4719862d0c061de470f811522b20cb41ba821702ae14248a140eb90821aac79b862d00a6180c8bd8779042e215419686971d223b2c8ac8e88801701ec003800b00a338e42678f671c7201e4745400b801608d403d846900a238b471880570c5a175c19987cf0fa2085c23486031c66121428b8e3480a3002c03d800700a23ca403c8840819b063c19b80ee80a308d40668051046a3d1c301807908d212a47a884cf22423d22028c62d00a2023423485d706661a5c42a815b031e45ec07583591ec203be2998ac681d7195c30086031ebe1c1c7b140cd846a02340458469090a3b4c0ad8333099e3dec0c7885b1bc603ac7b889ef0e0e0d62005c23500f6001c0668e231c5a38e471880ef1c6a002c11a8e3101de38d43168469248a3904352882b10aa1a5c10a828910fa483c3a98e4290574914720882b1c7e1c1c72146a5865a085c43e85ff0c8638ec33186fb0d1d03be3168079011a021423484851c661de48bd8e1f10b204548ab817d065a456c8a1850902ae0bdc0cb836c819b01ec00380cd1d9a08d403c8469090a448476440cd80f601e40468469000e03bc3528f6b000e3ca48848053000e03340be832d11064a2a066c053000e044408a8883042a014c0f48007099e3d54747842f0c0600dc32b80cd10ad220e34b8855099e3d543bdc6030cad1a96077877b000e1a947b5485b897a216a352c4bd000e133c352485b80a6085c2ff84cf1ed103be3bd823500f601e4046808b08d212140778f251e9a3d1c029860310b604540be832d042d216e7a6862d21b503be0cb80071d1603bc420c4d1223e191479840ef8c5a014c077860322b61de4420832d02fa04548b48e9681df014c077885b1ebe180410b832d02fa04546e98e8c90b7216c19a91691ec1216e10b85fd0bfe3d6c13b869f1eba3d8c331873d0cfd1dee11a807b00f2023400388831ed63b4c3bd90c91e5207a4267885b085e3d5244ec85523cd216e04980532212133c7aa80331bc11dee234808d1ed601e40458085032e432407588a1113a3ca40299109099e1dec08a817d065a085c94586010f9a3db48ab852122e60db23bdc09300a644242678e8f005e1dec196833502fa3dbc088874710b6195c3008f710e0e3db23bdc02f2212014c04980eb25161f243e687810ef6455c1b68123014d220e11a807b00f202340458007090a220a745c4d1223e19147c04e87a226215c8bd4de1a152203c34b800d251604446edc32d02f9374e2948f5f0a2227d2441c8831bae064c0cb8e8a9107220c0bc889d1142044408a811d1bc245447438ddb1d26014c04980331ba545466f0850f13ea14942d085c113f137866f08e8d035617044f38cef13f1) (ReplayFast.packedGroup 6 0x12ee25d87ba8993015c199928a826700e42378e3903f9041e09984c90912041c7fb87911e55175e2ba85488993041c7fb813300c61e442eb416582de047a099c1651f0e04cc0838ff720e2132412a8791211618ac11282311f7240b440d805b01ca041c7fb9227051a1f2c3f4841505a1206e73e81031e611e460b282331f0d1326264907102ca3e1c01f8133020e3fdc0438231046640b48458197082a11d454f8acf0e3e0b0430f8aaf0412147620390a48993022c09941658266041c7fb81650992040c840851d09221aac845451d82661324081908102ca03f408381f305023fdc70c825f0a3a41c423885c100ba10dc6f2894f17063c6c043881b03263b146eb91ef1091147602e8107090a12e47fb90810d464242264c165020e3fdc7668f1b00be3704840848f099241c42eb848f2289132673e81331b8242040848e190126041c7fb825f0062039402a851d211602a43c887990d2e1f0c8c785d3244e132228ec6050a3a11d471cc7bd10ae479a6e0cecd1e3639f40b2805f1b82133c2688ed320e137062428dc09bcb056c838854b0a6211c45c0481ba1023b4454f41658266021c0b242a98afe17220b2c165103642020b2c1651e36414c0f98133020e3fdc0848e190502097c0c6808b00e20aa454f481b82ca3c6c099881b01fa3b3240dc4e109850596829813301ca041c7fb805f02ca206c70c8109210211dc2e08e39205a10540cb8e3f0f6e1fdc6f281a91d163b140cc8e409d1700e43078f6d0606205c3c181fc9c83474c89782f7065a0da271fc0390c1e444c3de8f6d251a07f4762850905ee3a2c6f94e39a102041c7fb86ab0472422a6f2c415032e079240dc1071fee017c01c860f04be463c3e188150552110a0b2c07d0267041c7fb8f3b20e237947c38133005a010401e803b20a63b1470c846d0a1e097c7a8413382ca3cec8388de51c7e422c7c3805f020e3fdc099846908e211b4047908120a6066430a924f1d8a12c470c82810e86097c07981ab13fd04ce0b28f3b20e2379471f908b1f0e017c0838ff71036174c2fe860f0c1a414c84a84911ec23de4047822d249e3b140c18fb90a1200d402d8e4103ee1eec3e086970f3e489c0998e7d035638e404a8e189c83097c70c84b12102133c8dd8e7c903738fc8458f871eba3b5c40d9053022a00e47628f6d102e1e0c0fe83031c813d7671f908b1f0e041c7fb82f71ed6060c0cc819d1d8a40b401a84151eba07f27b6c50f25193dae02f808f045a124c2488fb92102414c02d8639099e00e473e81fd1eda1eea40dc05f1ede1f2440d8ed720a600e47b588170f0607f4745822d1f72016c31c874124fa1162745c199033a3a2a76bc1071fee12447b08a3f01f203cc76b90809edf017c88987bd1ed6414c2488f61011e07f40cc80351d893dae01c928d0a12143c762819902ad3d8602f8491011e08e40cc8e8ba05a0c0c7624e3f9f0e017c0838ff70ca218ac23a86051ec23a2c81686570476215c0f691130f7a45f47628199022a023c71d9053086e123c01590811c7e0bdc18281570a42425271fc1f904be386404a8e3e9ec3041c7fb802d008200f401d90531d8a3864287825f1ec13a2e0ce860500be023c1158fb900b611d4315805f1ed6206482981151d15379679d907102ca08cc8458de5046240b26f2cde5044a3ee26f2c03f08ea017c02d8de51d8a066408a808f10323dac30190529bcb00fc315835f08ea041c7fb81210ef2414c3108f6b249e10546f29081096238643a181ab01e628227b5c1071ed63fda7b6d1931bb614b422c4f6b891e3cc27b0c47b1ea1379623e85c101f2379279dc165020e3fdc79d805f020e3fdc79485d78bae422a7afc30322fa3d768af83709e53017c8a241659e363b340b28e8f1c31175e3508ed2899308b47dc41659e36041c7fb84c91cfa05947948231044a08cc8168fb92116015c2eb83330f9a455c20a8e329e533ca402e809f020e3fdc7c382810062097c50e82a920a601040478f5d072e40b27aec18300823e1c0838ff71eba3de484a8415060a0dc48af81f69ebb0d7c7c38ec502260c0c50b81f706521f0430e879f249e14240984f5b807e0a027a8c60f231e44349464f3b89161224795cf3121153ca608380f31fed05962648e7d020e3fdc079808d08d2017478d81071fee3ca47dc8f2b205a08c411c8f87211600c412f851d0f76059483884891e631aac8404f2b86be063c199835913dd3ca604f81071fee08ac112902d1f0e0a040c7825f13d13c96533816113e5390611c902c913b0f74211881d87620a0a3cec80d0ea1041e083889c825f145c298879d1039041e09781071d8a08dc11a822f211640b47c3862d22fa45247204ed789623862097c469025e39f402981071d8a08dc84584750c5a41c40318235045e40b47c3917d0f761a5c10a82951da712e48484ed188fa11c484586ef20e138fe2678e7c820f00f40978e7d1da23c6c02f8199022a041c83880551c7e023c2348237044e08bc8458fb91f0e181440c4e3f825e39f401e8ed11e3606640839071021a133c840410780be04bc73e8ed3021a041c8408e191c7e08dc1138235045e0b948458fb9205a3e1c23e80530c5a065c30280311c822b3c10b885706c21ef40fe4e3f825e11a4242848b1c7d3b4e097808f08d2121424584891c7f089c8458e3f1f71)) (q (ReplayFast.packedGroup 6 0x492611f8f1aa15b0b049244ac582ce1d44546d0ad037527ce1bd8a8d158a1dbc3b9876913e54b7e3fd87d304d14b761eb859725b319bc94fc403253d27ce1ef92d9153e2b8456f8ae307ae165c33781cd08060e4c39c89f310fe0b9485584230e9e101c3428aaea5b30f7c0e281c914d22e0c6178c3107ae19bc201839305ca108c2038bb50d0a1d3c448883521624b0c39c809f0b26470a562ca8d07be0dec8fa8ac5038a072496c8add14d229341c985a720e244241fd842b084e027c8648a6705760b641d78409145e29b411f86850dd21d444488835258609ac41d83cf03e629ac51f86d906494b665c18a1d017241c296bc389084d4326336866f222a02e45354ac5951a0dec5628adf039a27cc56ec39321912b161ef91f5158a0fec54f85a722122b740b383930856109c15d82e505b210244f98aaf15c6031c11f868525ae0a6a546ca8d0ee6473417292d8951b4b7454681c315bd4b760de81c916714b6e343829aa5b34b640e281bd14114b6654681bf13e54b5e0dd92d58f661f82969c5a122114b4610c82b0a59f1ff4966c87f21564b2e1fe91fc8ea70ea41d283a704320ac43a98354a5930f7c21352c781724442962c2d908514b0e11f82c104d94b061f69114a57f19bc95952bd8b6e1d9c2e552bb87da06ca95cc61f0e3d4ade2da85cca56b1db48b352b387ee4a4a94fc739253e21fa3a3c21d1f6517763a385dc8e9b0fdc3a64665880a1992958c39510a14abe1719228a55b0f4c3648736a5570f7493b9246a53b07fc1778322a3ff1dbc215437b86f647fc84e929ca55321fc85592a4a53b2ca40df8a59253a30aa951c4e10b46172294ed29d182a0f642cf92a30e7221fc85592a5182e4a9e2db927d8b4649f2952c40323f94a762d2929ca54719b427985a301764312950c417100a4a7e85591fca53b13cc05d867d218947fe0e581c123fe28241bd808723194a6e26284c125331864927520b8eba22228ffc1cb038247fc94c90df24154a660e581cf15be4a5e0438a68a50f0bac9435295882e1e3c39c52938d0643e21a1c6e90686473e8e7874ca52313cc2e752878d9243da941c14b0a4d223644686aca503169c2b5909b008602bc09a802aa1ef0f4c87b8736a1bf0fa486f527fa1561d3a93ec4f30b9149e62db85c8a4c7140408f524381ae0aba8fec6830e9d437e2d39094985747f459481cf16712c664d081cf13890dee1ee924324f20b8c1bd840921bd0dee93c8b1924860dec618839505c621421bdd26318660b8c1ee81c30b2e2cf40d980b7185606bc090814317ce0f4c3648737110a1f1c1bd84230762101413e8c0303e60bac186437b86be0dec18582eb1805498e171927d1862070c9318b3ca4fb1dc4923527b881216dc213870b0a0d49e69218b1924f20f743b9927b081249b293dcb1921ca427459e5279a4c249ce204876924e542ce8598732a4e70f74936c395084d498661881cd14d92c66930926d16320b8c939485d90ba07340e18a0890bb21745345277a1fe16cc13b9114a4e749dc9398a68a4ef07340e1920a963319ac58c8bb5038642745854b1988561dbc93984030d0a1d3c44890b124ee070c1ee8423076242745048b3b0176165c44e866d0e720f4c8678b18a4ef29a4617909d01762ce444e83d90b3e19b439c527582860c9a939c1bf039a427459c527183fe0c92936c3952485453e1ee82d5229d49ae27e8546a4d330bc0e18b3aa4c702dc87f5261a48649763b9925b872a495616f842aa4a3169488450c5a18a1312926c14b064d492634290f8a48f0e542155243a3fe491c17189f3037e490a923d1ff105a2b7c0e19243a13a2a3291ec8470e9d486602e80e2a3ff060c0e381bd039248648ff82e3213a20b459c523781a606ea8ffd18d23fe169c609522d881248a63b48428a43306f40e2920ba13a282287cd0f90e9d1e8e32187a2a40b10141be8422a3ff47fc8c6909524062b3c0e28a58a407072c0e389f2a3ff0f741f4918da31a07040de8acea3fb070c0e08c12a3f71c9c37482eb0f3947d6202837d084d45461f09150a3e7192422f51e7905213628f2c773085143de87b830aa3c71d3c41484dca3bf13f429151b188460ec413f51a58ee646928d3c151213546961c4842aa2e7439c39b51678db2118a8afc75d112d456636b8462a2a30b748a7c407085145362d390e8a2931ba43a650db8ee6436a88ec57f0a4544262da85caa1b716842e550c985ca10aa85cc2e5105b1dcc8e647e38fc620b2851c649243d425605b91c2a12310141b990a2a1170df4428508184320aba838c5a7221d414e2d391c2a05b10141bd84269fef183c40d4fb98332375a7c3c48b1ee93df671f83051bc93dee01c8e3f221a46727b0c52d1ec13dbe03290b89ed718e410a482f905e145217ac11705e93d86032926303010e8e14d87df07453d762db8506911f01a425c45138a26223a79dc62d0cad3cc6316917a9e57034c4f54f1b8ff61f4c1364ed7a36208520fbc30303ed3b463108ed09c77183c71d46bd8d7a0bd2769c6051035046608c834c9da301349274ecd89421642762c04b1ef13a2e306881a9cfb14b488f4e418c66482a241c06d090538fe1828e3e9b8318fc6e04e3f8c1a07f271cc49b08c938660fe8de5a2be0db26e0c487065521260819293011d206e018825f231d1e4601b830303f9) (q (ReplayFast.packedGroup 6 0x463456f8a5913e529963928a6494b3169c27980b90b9a16045ba4a1d867a142c56f89f3159e071452c84f3143a173a5bac4c50982012c94c4a1d867a142c5678adf13e646342d381c514b213cc1bd8b7523da30440b080b920a633bc1d483a521fe26844ce8767182e100c2aa8c0f027a053c50e85c9112e15fc2c087b30a4613140dd844d018a034c33f809d1756198c015806105713b362d385ca985f0fb42314b75867a142c8c68b7507ca2b7c4f98acf038a296405c905296eb0cf42858acf038a296456f89f309e60cf42858acf038a29648c68b7525b630525bac33d0a162b7c4f9918d0b4e0dec5ba8bd30d8619bc617918498630b043428ff2951b100c5464adf8392073c56749f39826071c56f450b867a0dec4f9850a985716cc9604b198b6630c2285c50b039e072c94b483387520e9410d92428a1730ac58c8b751826073452c930b0b6202e40d890ff0e86050409a8143182a4c1c7bc8c2b1826073452c80b90b6206c487f8c15260e165c39291c3075a0e943a18c0f0282048498581a30cde1ce443f8885110e42ac41988651d9a4a6428584e10aa24a946088c170b721be43af86810d5a0e5c328871e8a17130424b84e70eee142c8224ecd982a304c2cb8725212e1dd4828843f0a2a13e427d85c1182241fc2dc8ecca0a3131c828849726013de660a8597181e26745ba8f790cde1cec43f90ab0be2131c2c38581093a00ac2a892a51822305c0b993088be3185c33f85f10dc14c3630f8208a6170f5c1e78c1517a64b8e2d992e2856f1be42dc850685670adc1d882b28e8705143a153098df21522983c143028a303c3648bd2a5df0f949774c2f90fe42ac50ec5c90b6e4a9460b49f3867a0dec4f98a1d010e30ba94dc75d11124ab2617ca5925361db461785cea537169c95e8c1716ea4bec5e983cf17c23052535c21906b1287619e89f30b4e072c50e8a6b253649e4536529b867a27cc94d8a6b943a072c2d392bd09e629b2532d20b0e7128760e5833d06f64c0c50e8a6b14c94c160a2852494d713840e582cb257e29ac3b68c2e94cb0dec0e59303143a4bec51f83f50b4e17242e7857f0eda29ac33791fd112242c48c286c30d9247ac532530389e64a6e2d385c90b02169c05c929b19dd4c062858776a5ff19bc16592b2a53705040a2929a93e7021c4f952fd8b6e1d9c2078466a5f7169c86352e3828630c296dc0b921fd4b163b685cea19316942db87630b9930c61f6909a985f27cc5dac3ed21fe12dc3604b838d120a6a594c0b9036127ce4f98b29039628224f9c1bf0382296242ec5a525c50f56282811e867b27cc1bd83d5067a21741ef92c5219207345c18c2f059a0e4487d9269176a30c4930c3ff047e031c72dc6851cb5440e1ca876f084d4326962885d07be287453585b321fe440c3b790c8a207217453485b32206050c51f90ff013e0f7c96d87d321560e4487d9269145e4bac93052db879e4b0c51790fb880e43ea962c85d258a29a450e85970cde0f5c39c88870fb24b6c51790e525854b6e9628a690b2e28741eb866f0e7221fc855839510ba0f7c20384270ed24a9493052c5872a21741ef81cd170619bc1eb90e5258a2ed420384270ed22cec61852c5859a0f5c337927b87fe08fc06392c30fa61f6c96d50e5813e444219ec33d1867168c95e4b578ed60f842d2927b08c50cf61bd89f307aa2d5c19e90e5167a0f7c2d3907114da0b343b98bb30b9e101c27084b7176e49b406386870f0a30ca592c40517650cf64f9833d080a4b144f983d5067a2c941bd89f307aa2d5c5fe8a0925521ff25fec3d717c319bc59dc403019213a491e4b2597922c9459d4bc987c21dc48164b3b94d606fc59d4b25880a4b1219ec40306f627cc1ea8b57067a29340df82cd164a0f7c0d985a720e2426c5fe809f0242050c5e483cf17c230043b8926d0cda2ecc2038ba3047e1a1497cc0c725860a6c3ed87d297c30f3c337859b0d921ce444288870f8e1f6441d92c3073e2e8c185840706be2f8219ec68306794b2620392c587be2ece1ca8773084d2e062038879872a4b2219ec37b13e60f545ab833d17022ecc43c526d87c244525d9cb570e9e224485880c9145e101c5d98a0907be43ea5f0c2d908452ece20387fd14d60f843b892c497030aec9584879958a2ecc0df8a670b6a2e043b8874f10f229aa5d9cbb30b6a168c3b985ca97672b145d98b3707be1dcc5c2c40725890cf6201872706f627cc1ea8b57058208fc5c280d3158a0a6c53387dd0fc21f7c0df87b3112a2cdc0dd875107be169c84d833d02861d5c1e78be0970b08fc16084030b6a2db40638b810ee21d3c53588910cde0f5c85890f90e7213842c985c89703172c2e785a70b4a1384504884314d52db62018e5a96af28740df8afb07be169c97b8b850ee640b49368b6d080e2d5c0638685158a44245c04ac588061ba456252f78b4e4bd63b592e8a5e70f6c1c38426a5db08fc069829aa5d71a143a7c4030e9d4ba62db85caa4d310243b2842696730c0c7c243d586f64ba456e876f0ed24b1c97592ed07aa4a9444890b124d219bc39c87fd0b2e2ce291ec68324794bc620382dd08450f561eb83d516754bbe0a181aea5db2e0c0e18afaa5d72cf40e18c30a5d327cc3f1c2e52561137614d87e309b94b9e08585cea5cb034c72852e38ee24452970c2bb0851) (ReplayFast.packedGroup 6 0x68c0d3827d000e097c48cc07d1231365e119808b1b2e41fe237833c9cb344046a6cd1318a602841de81a507560ecc0d382af18f60a3445888af005600fc13e80071a93097c50a4d1f8b1e06942be81a71a3d34ae36784629a3f45542604d038562461a64ccb7b03862be24c0c981058a0b0450d4981942a0b2c51648ffa30202a244dd0bf042921ce1de83b3034e038c369d139065512a632191b8890f012c8e94049834a068c02481548697198c438415d8c5645ea050c487014205741a4c1eb03da08ea0aec0a1069234ac1d583b3084605721a4c4871a7a255483f833c82bb065c0d281a7011a0574042802a82bb068c47181c111e902861cb84871a7a25540d280a102f205dc19683490696340c6a6815d1a3e26046a4871682bb162c2c2854508723534316852d034a069c83f802b03d633843028217250a014c18c8c6f244a084a050c1a5034e32e472c815d086e028401581ed1a0505760d2857d0b16069c698815d19321494287818911fe23ec015415d834a068c2be858b02aa12a40a940a19972015c2438d3d0c5a255472c907f18920ef40d283ab0346069c21b9155005609f467080310c0a02840ae84850da634d20aec8e511be028c045889e8143015c0f481a311ee226c495894f014205740af8872a0ff11ec23e8d31095e34e272cc4871a7a08ac6818e591a3f11ec68f4e598c5a260432b8d4990ae444c020803d1a621fc464c49818c061814698804d19c11c5e3148656891b06940d385f71cb1121e2c781a50afa069c8c68487005610dc26081a7034a4634243802b086e34c421c8d3508da124c19e4487989207ac6708031231a255438b848709224642243c46903d6338424684871a6234d4307907f101e110a38bc1ed1a0607ac67083ab077a09f42fa8611034a068c1d9857d0772490c33f84af1302118c38b87090dae1b6469583551a9a056419a8c99060625ea4c0cd3103d633841d5857d0772162c38987191a92148c69583250a1a0c144c0524383da340c0f58ce107560ef413e85f50c220ecc2be83b90cfe464492786d71a92118c38c870d1a560d541928d4d060a0cd44bd5215838226ba83fc1ed1a06016c31c81a50d2e464c28b8459197214b40c0832d0e811bc60d281a7242914fe378907f0a7d480e26b8c6ea31b0104698802d007e00f46708c990c1e143c22388170f0608e43c88d2a9a3f0104698495592aa163c2be8d1ea0a3024c07480a89b871ef43f34d1f8082131a607c1a7182125566e1905112aa0eac1de82830b1e06941d9857d034e131c21b802b03da0ac48c38c6b128a347c6078c589a3f097c1318cf698d731ac148828d1a3d31ae2c785850afa162c635828f2295461e0d380e2a0a325541d583bd0506163c0d283b30afa069c6a08c491a8a338413284c7086e00ac0f682b11a06251414a80e318dd25562c781a50afa069c4aa8d411892370c67084c7086e00ac0f685ef1a06061c0fd8d350f7618e402d8697042a0a2407180d318dd370e2c781a50afa069c8aa84c69883342c1468c74981f311461f8c41051a09844a249559b86303c0d281a712aa09841318c4103d600ac82886a918a541467bc85f30bda3fce1de83b3230d25564aa857d0b1e131a72dd101034a068c0d389199cb600ac48c8087037a239a72dc1a3122a021c0de88e492ab163c2be8ff307560ef414181a7034a10dc01585ef1b86303c2c7857d129e44ec26290511cb6313c22a89550bea17bc2c2858b0d1e1be42a250518346069c0d28437005624548aa8cdd20a2440427981c312b141460d381a5086e00ac8aa83b315c6319c14689449cb7069c0d28437005607ec3df87e91cb53de608191009cb7068c48a85f50bde0ef41d9869305120abc88080e509e60b440ed89589b870eac1de8283181e06942c283b3034e316468d8dc3005607ac2f785f519ee097c7bc8d77030e361c828894f08aa396c4aa87c90f7a3b4c40d8dad0c1a36f434786f920ff1c4c28350518b1e15f47f9c48f09893de62c7857d087e131a72dc1a70c72016c72d4dc3981e346c62c81a7086e10e46bb8d87006618e402d8dc319ee097c307918f1ef21eea6e1cdc3046636b27bcc6971cb7489c10a92251905370e68d84391b0e10dc6bb803308de180c6e1805b0c72069c3e78e91042a1aac64182891b36304608180d8981f163c0d2857d034e07b40158437098d25160d281a7128a250c01546df8b560f9c36f4b75887a10e42a346678e5e199c2c84ae383de07b41574ae1a1fe010c58c4adf83b607844f34adb847e032c56d48378f1220da56dc2bf157b100472d4aaf8c3a3b1492780bf036d09be2c385810a9109ae137839b04d52a7e0e68a598386281a50ec4f7098527ce0e789088a17073c482437b8b5a2af219ec37b067a142c8c68adf13e6169c50e83f5038e480c54f83c914b24af457182cb23fa224444c883521621e3420b8aaf15c22af63b686d7185d2abe54f82cb0b4e1a0c1e487310cde4afc39a84e10d8602e42e4905319de15fc2c083e5029e148c2628abd089a1cfc182867f04d2198c11f8f4105b62aba52cc50b143a0cf48c68a5924062b7c4f980b919dd296650e81c70a162b6c901833d231a2b7c4f98a59017243fc8298ae107ca166c55e92ad10fe42ac50e81c707ea0cf42858adf13e61d9c8fe8ae294b328742859203067a))))) (q (q (q (ReplayFast.packedGroup 6 0xee42c5853e987f011c0d181a70186095413d8ce10c1e110e221910d231d303e0e18a8a8f23183c3c84b7596ea27b40938a0296eb04b409489e6953f0a2410a49cd84360aba49ccd13051a31ea0c3c1870382073c49c4187830e24a24d0c1a3037e072c494448d839a12324aac1a3119e253e0df89348c4f11d419e4133a37a46244f340ff8c861a4a024c46d0679011e07f80471b3612246c384931b5a189c6bb804919ee183c234926f01fe011c6cd84891b0e124c6d686271aee012467b860f007211a40d281a3251a3db42848ca7007a056417b8132809300fc07f80471b3601242498dac809307ac3138d7701fe011c6cd81a50b0a15f42c581a70912361c4a78dbd0a4614344aa804900ee06640158ccf16ea27324aac0471b3603fc3138d770912361c3158954929f03fc0238d9b0912361c31586271aee253c4aac779194d253e0d281a3064202340a94627808e366c24780ff81fe189c02e8c828c4f03fc0dc805f199d03fe07f8dad0c4e35dc461c47b0679189e4aa862718b203fc6d683bd034a0eac0d181a7086e455414280410056268454f84b91b0e11d4461892b0146253a54fcc8303da346c1de81a3076636e415c8295115e246c0518942934344044aac62712aa011c0868d9a8c4f011c6cd8109007603fc6d680471b3626846c384b91b72189c21c84b11aee180c0d281a3034e1bc40618c4500560cac12a8d1b03d6320c67b8053052a00e461f49a181fe36b419e80471b3611bc2588d7681ff011c6cd83bd0756068c0d38233046e028413f81090076030a023c0ff19062a7c6268c0f18b2011c2428063134131160d281a703da01b401540ff989203fa61fc89b231d03fe6228d41181e316407f921d187e361a624cc0f18b213846228d4101fe31240d3806905a60362622cc45181e316427083bd07560aec13f80fd1893163c0d1857d034e030c02384be988b13842c781a50afa069c62280631b0e01746244c4d89c2163c2be84be9893133c6414c45a2aa12fa61fc4cd1b71303e270858f0afa027c2624a9f899e361a4d0c6f12275254600780e2891b068c24681a3153d25160de8a0e923f167c1ec8738915322a44394809837a23c23ecc7d9101122a626884cf1b1521ce2c785850afa162c63d914b099a31da246c1c1039e283a101c1c11409080619f8ba481ef028407b8c4901ce017463740f781e603b402e8c3e814303dc050808d0756068c1d98201084646f2100c0f7014202340d18393237903de050808d011602140d281a3034e03dc01588a5037a227a07bc0a1011a022c0d188a3037a22a2050c95501ee02841de83ab03460ecc439827d0406080433a81eb044a08c4378848d0bf62514211891e928b255407b84af07560ef4439827d04021bc410181eb091a19d42fd8439046208cc05083b30846303c16789a090e7255407b84af014206941d981a710e607ac30d803f044a08cc104802b087225148528951181f03cc626495193420b244a849458de20ef40d183b3214a247e48c810309e60abc9188c6b12e6070c48f4919834622a40e088bc90e702840d18873067a03cc4a2891904be3114607803d010232440d5819313cd303e19e8c0f0141311603e8c0f8de244ec2368c40923306940d181a7123206940d181a7115627fc456802b037a02044f44945814203cc4aa80f7095e339c6758f7900620ef41d98c7520a21e643e18ed31ae608b41578d0b051a2512439c0f701420cf44398c0f187e313c0768c44989f03dc19e8873181e30fc4aa807d0de248c489d8c5d09ae313a439c95501ee12bc1de83b31b2e0ad4158887318a9365e4aa80f7095e0ef41d98f7909720abc62ac22d1899311607b80a107560ecc6078c3f18aa0a34622822b0846260262ac1a50346069c4588a01115e06f4015808113d52a7e54f8a5e989b313462a846f189d347e6cb847b1a3d365e6b584751ae5347e2368d829a2f06fc49449cd8a622732681c76f085103de2c780f70afa07b48c04ceba2723132629c38302ea1c041ab4187838626ca07bc18701ee340a4a2cd97128903de0c380f7220111ae242888e81ef061c0508d1f07560ef413e80f708d63104045888e9883163c2c2857d0b16313c12f8f5688d701f472d418781ee0ef468f8c53014225541d982af08d633ac635885b19ba00c412f8c7f1da61efc3e18795102a061c8548c40830f414463b80410de2061a63fcc7f051a345a66eccdd051a319a675c0a108d60ecc1de82af01ee0eac68f827d231a17bc4a1825f19d6061c8c8518d8b1e15f48c0c87d0981365e03e8a1490fb06940d38437008200aa235c3b3077a0abc07b8c530142313c6228c3f01e20a3421c81a5034e11ac378802b2276022c457446b8b1e15f402084c081ef314c8c68d97077a46342c791810756347c13e8c53014215f426083b3077a0abc23580f7034a069c02086f1005617d443e869318d521f6457808b12d911ae0d281a708d6396402086f1005617d43498c6b1286097c43e518d98a611c419e808b2201340e1de83b31a05461e238833ca303163c2be8437098144e612f8ce69cb3133c63a4d97899e30fa6a6c909037a24e2629c1a5034e365c6bf843918a607ac01f802a98a744e462980a1220231ec0748d4c9b2f314c05080f31cb206940d3913922aa365c6b7513998a602841de81a50756) (ReplayFast.packedGroup 6 0x469e0128017018546862678e5ca32309340588f64a31b13b43595189859e0b345bd51818cde09b28adc4492245455630b867ea2a7407c39a51498dd21d4289cc68309d243e288bc4fd221b16a42248522a20717a433f51018b52454a6bbc5050b21339e10583528fff31fc1f281a30b623b243ff8ce71aee33da85dc1eb03e20c92856c6851b75054636e85ad02a1378e3618de284db0f5c136901f0e7505460a890b6a1531b0c39d859b0dba2ee2667cccf075e4bca853c23b00c244c284ac20b06a9177630d90fc841f100493f420d841e08342ee4b8388022e0a25fc5a9097d42061fc84011815408612382d304fd1d1e0b887469fe717b42f9868e9f73191c3484fb385da0d4a7bcc87f215632e23ced1a10e650cbe197879c9edb00ec047479d87f20cd4149879c9ed7017c0be4f5185be4292110c23b00c20882792c50d201d3b5e8d586cc9cb70f3439b4e598e061d7a71dc6dd02960ca26f1c1f3064936f610c83549b7315dc2c384c69b5b07c46bf4d97847e365a6d2c339052d368e337823f04d106be06081ae9b3f031c5884d9b89fa47aa6cbc2e90ff505360d282ef214d04ee09d814d005535162d48d449b17009406d45e18bbe17826c3c3b707520c923fcc6f90ff135fe177802a9aef04ec0154d738d861cd26b7cc490bf6009406e4d65804205f26acd0bf03f920fe41f84949a8b112425f430f861e0f0a6a0c59b0cde1ce269ec68d0bf534e622491169a6b092c71c4d3189d21aba692c3e901820a0a68dc68b1c7131fe1f28c7e9a27052c2944d0f889214a2685c65f0e45341e37a86ff0bf533de1f2909a99e71004856445781ce115a077c47b01dd33ae23d915a99cf004485d4c6b8b5a31aa2c7c1c50b1d162e306858a99bb0f848814cd789fa4c1256fc1e315bd333e1f2927499970fac93b4cc787c649c20fbc03503ed330e01c8f50997f014c9134cb987fa452265ac05b1ed520ce16d8832994f166c9564c9587c249a2289c0370a25324602f8fb899070fa484a4c7f8b5a469a408c059102131ee86991848fff068c3ff431587be06ca13dc61b04f5045e18a811690bb0f8442e4c2f8b6630ba222c06d08891cfe026873e98ef139c9494c7584323eca637c5b7081a141a557c5b1155d31ae0a88c678dba149a631c3e92501316605b92ee98ab02e43a1433b86761fea626c3b1074a0b8413f4c4588164202620c3f70d0a0b1487c4c3f8aea15fc36e928293430edc1d381ff04fd24e63c38536923319f436046bd8dee48fa13dc04504f608221a5c6170695045e08b86bc9153444c3de8e3a8ddf1244377487380be04540cc817c8c6b1914347458f837a0724507458b861207f22c2c00f227514fe34786f923e512361998216877301940c043b380ca038a03cc079008e0ecc038846918ee028437884b7097a44ec1dc8d7f08ee35aa1dcc46d08e235ba1d9c07901ef022c19e407998ee011c0d281a700f2028425b84bd01ee07b40158439045a18d207bc079014246ec03c80a118ee011c63a80f708d212f461f81a70346030c12a84b7077a06941d982af0772123466e88af116200aa246c0f708d2011c63b8079014212dc63a84bd034e068c0618255187e1234221848b18ce35ca1dccc590886315203cc07901ef011c1de85850766162c1dc80a101ee018c030805d00be0abc2a3853f0b1e22a469e8d35197221cc2988a6691530ee405080f7076601841de805d055e163c29f80630b0a162c02f8547008e31fc43988a900ea3c92454ccb5051a318a439cd1f095e11f449c458f80c616142c5805f0a8e28bc51980750ab627aa29fc3b90142018c2c2858b00be151c023853f10e608cc2c7487380c622a22c7c0a100c601741d98061077a0abc07b8c6b10e628bc519845518810ee663b80470b0a162c25b8c75097a0ee4378806300c2017402f85470016123468f863b0b1d12360d381a3018609542218c4c8773011c63b84bd18ea12dc1dc848d011e18d421c8c45072e08ea31ac047034e068c061825518ea347c61f8c6f19e635cc221c60f0885123663b8047034e068c0618675096e018c030805d18f50ee602384b7045a487c1dc853f00ba163a1dcc04718ee12dc63a84bd034e068c90f8239045a06941d58585076615f41dc858b011e060c246802b0c6a1c4c3868523064a15141aa81590302068231ac3ab076610942eac9a1123112361d58585076615f42ea85c7084a12322eac047034612f463a81a5075616141d9857d0772162c389870d0a460c942a2835502b2060464191dd051218d464a85d5198e330c65a8cd7197e11b492245d59922175264ac99309da22da648c333067e35922eacd0f1a16341c6928c9508e21752641c047034e068c061867518f73fcc2c7448d891a255263bc00f0076028263ac1a3034e09ec0614c4d989a35aa637c1a3034e030c12a8c670c06110c6f14c678d5635ba221c039088530fe6708d31007230fa49cc9391a71317631c805b0d2e3b5a31acd13000e36946ac8ccb1afe368c31a902090e703dc1de83ab142a08cc13e458f90e6163c2c2857d0b16367c6c584cf229521ce1de83b3056221ca62ccd6f01e231d262ac00701e2319a627c0390c1e463a454cd351a8a0174901487381be22a443984d71afd313672c8d6e9893007c8d7453f803a007c30886630c7617ec34785850766)) (q (ReplayFast.packedGroup 6 0x67e0cf819d1c450c3e18b830e95bf16f456f81d1140e07544f849a193420e2c6634a59839a073c52c508187920f344af4d7f87ca068c86c8d7f07853c6e05c81b49b3f07244784d6f8b7a471c0e481cf13e135961e483cd1449335e00c8d648db7059c0dd46d18da21b6a3ead2c30faa4baa2d5c5ab252d333e0de8aa49997439c39c46d58d0e394214bc2eb266d08760b8821d06b1083e10786d5052e42748c44b818b5a335a5b7c5ad238525ce9938d6e8faf0e0410c8009188919e60328178841f083c14b87d712e6471c04686789317186c104497387be48b23ebc6d50fae471c107829701ca08dc4c580c9011a039427b8972931716c4207921d13161604233498b811a0e5c27b807523761c8c0d88ec5098125ce2748e7487734c941dc47d781ca1b5414b8751a13a0b9a36ac297041e0f7c204932a852f42a414b820f08120f743a884268cf3039499444618cf21b542304297a1520a5c107840919ba174214bd0a90ba2083c20492f326a60a5c0df8b4c852f332c2e8839108560b649a5823f041e102421383a705760f4c39282b7037e367c5a383ff052e4d5c1758167266e1eb40dd429787fe1bec84a835702b606ea107c98b1232083c5b7820f1722262c4b982cd038a2bc49718bf1079e43fc04f8b19024230ac3368c2f0d860fb48168c0b05d64ce487d8bc5047e4b0c06387d30fae1eac3ed87c703760a5c199830a9317083c4c58b6f8396309a4c5cb6f24b6262a5b7c973041e30f45c882cd0cde262c18a8c350b362dbc667823f17022f125b7c39516dd333e61e90e504d92dbe18a8c350d861b246678bf09317083c0e28af092e7083c430c1bf169d083e1078919041e25cc615866d13160fdc430918922712b8620883c2843f05c41c18d2b1a0e17ec10f835893172184107897321fe2c644c5813515c226bc4d99332931721848e34973a1522186430925b041e21848dc8861072a083c1f08861205a490c9718c2b0cda43fc04f908108560aec5b78b19026a2b844b9926f1e36262c4c39332a4df2c6409a8ae121fe25744ac933292e7083c921886121fe2c6409a8ae112e625bc9994f1b8e4e1a1478d4b6f96de2e9c5e68685047e0f3c97c5243841e21848dc83e119964a14816935707fa1c9c9a58685058e3c6c9a986d91fd716bc2314f1b847e0bac1e783a301ce3c6a665c1bf16012186107839307c21c9c215842705760fbc2028407248617444308c2f1856332c87f866d1fd6027c93786d9269d49be11f924ca4ab16ac291524d879e0a6e1758f1a841f083c14d81cb18490a6e14d820f213a42a230bc6170dc10a6e10781cb053505062d88141268146360b6928085374624201829aa153072c0df8b2e9017202c65c429b96f619bc89c420f8536083c84e8751872a174214dd255041d09ae36e924c841f49bc1ca842b0576083c5c781bf08062d341ef8427080e2f0c342823f018e0a6c3ef88950ea21b8c990420fa4de083c0df8b0107be0c542138b87080e2d6c97588912162329c7648b64841f49bc8c6820f080e4bcc21383df26a5083e33783d708560aec9aa83df084e0ebc1078b9b02864bbc6678323013e42a40f9826aa6af06fc593518d8cde0f5c21582bb24de0b649aa8315041e2ee4653887f110e42ac43290e30dc6441c390918d06794d561eb820f26954d4e0df8b1e84d7407c135534d91224baa9a5c1bf162149be7f5934b269a0df44308feb24de4d2a9a8c16706854d3e0e28ac0a69b0f5c2e883df084e10ac20382bb041e490a9a5c1c515dd490e0e28ab290c30714564420f8d0a19bc10787d310c24b0c07a86ae835f0fa40d7514987fa452212cc3cf04b20c1417c9242a6931c040bc5347897a14a29a2c3e122b14d0e1d391c2a68302fc0d8485383d2214c109533f84ee0b9a99ec805215646ba99dc3cd0e711bce37985030a89466e324919aa6730fec2018c0aa66f08fc1e787568e770f4c39d5335870231d2999c0b100ea00aa998c5bb0b214636328918ca65f42c439a82fd906a1d5c17e8268a65b08fc1eb8725106a1d5c17c8da2a12b1eb43d887570fbe0ba484a8296a6570e4c213491987d62462695c3eb1a554ca627484f71fd94c7604d85a9098e4c7426253278046007406c4ce7873e0ba46738296a64b008400d80dca6471be49035321846e1c8298fc6fb0ebd4c7622484f6a6370f7416f922ca63305c41a947038e06481a98bc489011d421634e9084a62b17bc2fa868ea1ef1b242cd812921ed4c4e340874aa6230b7c8ffc39323fd4c3e3428ac4a2b316ac8ac5275873e0ba493a530b8d061a1c5e2416382c60d0a984c2f106ad4c1e27484d8a6030e041aa52c188d213da228c5af08a149de93b823aa57f1b5c38e4e598e9e1a0415c467784160aba228c6770daa1142563c40d1cb11b062d786c108c619c433b8ac6a55b10141bc8424a52f1b5c2285293a1564baa942c66d0d8142068408ba707fa2f12941c20b018a0aba940c2f118e9095e12b87faa4ef00fc986527586aa082c14c4267873e0be41335271847e20ea937c3fd24d319bc166913886870ff41a152439002222c39a429f853e002291fc6e30e41489e01e8152a44b101c16a84248db71b6c2fd52038b0213028b3c3e722cd0da68ab8368a373101c66e51af87ee47f269ec68b1a790ad6007815480cf0ad415880672375) (q (ReplayFast.packedGroup 6 0x11a47b883050c1a1614020924f0a1214fa2c2c1f91036098470784bd20e514fe3dd87c10d2e21ac36685db09923244785448388d20104927851908be4904354907288bf36a42388d92809b0ccc1b687f5009a1a5c2ec404d8fee1fd4434869726d900be016843708d204bc32e87110e1218f438683ad0e5a1cbc6e78dab0bf611c40f581ed217636546808d291f0e0a84182870119b60ccc4bd402d886e11a432e863d0e1a12c40178dc1005a01341da83ad0e5a0efc3978c8d0a7e17ec6e581eb03da12bc1428d011a520ae46e28265052a250a026c02f0962013411b806301410136234802f08be00bc234863d0b0900b601784b10e1a00b42418dec805b12c4386812f08d200bc1508ddd031e317c3848e1d18c20ccc22f802d009a3df46f4445f8a7a1974384863d249e12b4250851f08bd14f629e91f2805f12c409787110e121c341168233046e12bc140802f1c3a383c6f48df91c3637b4182860d0c7209840fc87bb0d2e32d465f8dd9020610ac16282c7143500be32e84690082493c25884af046608dc140870d0e1204bc116802f1f7e3e5c7998fbb060a00c412f81fb0f7e1f043ca915720a2391c02e8103011e060c71d8371059e285a017c12f032e00ba054c03104be41443e587990ba61f0c40d402f8cba11a4020924f0a1212c42578233046e0a0409787110e1a02a4018802f0d963e247a28e9904c638cc76c81990856105454e40a98cba11a4020924f096212bc119823705021c34384812f0e22390c0549079212e3ffc31c826503f61f2c3dd8e830d2e040c65a842b051203cc4c040a985020c1471f8f7d0f7e1f04199879522ae0dc47ce8ff91dd2099402f900f01ca040c05480931ca5403e0478e3b0e86285c0eb8af69f3b0c1471f8f8b8f823d4e8ab8f489c8719742348041249e142425684b1095e08cc11b8281025e1c2438686cb1f163e247a2863904c61f2c7198e431db20174081808f1c76066474c81b1060e06ac57b4f49882a0dc23e5ccbf20a21e543e54f25a2ee1d02719c53110060ccc3e69157228238cc0e785649c033804831847720813b1e18183051d8d3c867f2846d1fad3806229847126dd20863778fe48d971bbc7b8412f825e1b2c388870d0dde08cc11b822d203a3d4c7e58f9d08e2016c31c9025095e12c48178e0103f61eec34b8215197e0a2472e88178206037a097c6cb0e221c2438690330cba010424886ef249e4074410812f1dee017c1198237045a3d4c7e58f9d0c1a205c0478f21022a3c94700881b0f761a5c8c9874110260cb42968f6a9e4b1bbc80e84b101fa46848124f218b5240cc7559233216e162c280817d0f760cb434b8740902f3d4c04381991c763aac1848a3e825f1c3438886cb0dde407432e87092066124440b822d1f3a18e40c6812e9987017404748218e1a1c4436586ef203a197438490330922205c02080e5045a3e7402d863919863bdc28b812f1042060c18c808f046e017410a8fcb051a3972661c0e50cba1b2c38687110082124492787092066017c0478233046e06647a98e3b1f963aac2158309059e2f4a22fd0b708bd205e2848511249e012c75546cb8e1a1c4436582371f95204e31c91ac8d971c343889373204a3d243849033201e182c792865d0c7a4dd481782331ea600e48ce880f1026205c34b886b0f06197c1168cc31f3a09543659031099a390480e805705423c82365c6970cc643f462e8731203a1b2c44785db197e39729bac70d0e224dcc3549024a6e73d2438687090e223c9480782331ea6330c130825f205e12dc7004f498e221c34807863d08d23d229b8d01d08da403a802d01108da40129b7d04908da418a9b5d00f20ae3d8c77f936f1f4d3c867908ef726d63b629b7c18f06660c141b6536d8d9a176c264536b807238fa8d5d1ab03f94da6236850d20313a961848ea4a6cf043427b536580c6451a9b1d0b1123d4d862d191089e4b3c948194f4988da487c80e4f479e8e11b47a4535f9f6211b47d34b6f85ba10aa2c3c3df16dd15e62c385790a454d7621391f508121c129adc5b524d5171e2bf85c6a6b3001c843830520494d5e086842a856b006c15a53558b42477a9a9c5a10a4615fc2e5534f9ee211b47b14c7b878e0b2c3378c7aa68b1db461744638ee2118a9a0c5a1216d058e175816288530f843b88428a6670b7c1ee8664a6531dbc93642ad8db20ab2992c2cb082d487652c85990b2a282c71c921ca6430864980530586c2105a71cc76f26891d6620787588ce319c471c480d8e4e08fc40692eaa5f3100c0dd52978b5a4c12230c3eb08c11b6e1fd86daa31b0dfc8c64d1b849e346a2c5c0350b150ef61de80790cda0eac141481980b620626edc0651bb549fe1fe927e94cb0f3453251fb87fa47ea942c0651bad238e0e181c911c5367e0e78d9ea4a705d492941878b7a061a84ac1cf212938ee1c78e3a82cb04dc0b244658032003c061425184a21192940c807082d0ab61f382aca4df0afc5bf42c385860b245ae5243875e0e94192522d8b660ab28d9c3db236548762cb8599142136b62de8daca39f14040c051b985421c7a0b2c50502c946263199178868b0ff48e783449b5b17442c781c313cd0bbe0e489fc82770f946d68327064a07ac09d416585de059284ac1c31249388e2cb85990b2a2d0a607c3a50ebd0c5e0e781c9181d) (ReplayFast.packedGroup 6 0x57442c915701e20a441dd83b506aa0eb42c1872b0b12108c20a87331a4e116c3e5833d011a2b64374854515a51f2e02f8183032244bc64b473380b6364419a845b832e0dba148cd5700b63422078c225046208bc220854101e20a44235845a8d971a8469045db8d8619b4399445b876a0efc158881708b6176a235c231087208cc397872d03d6191495c85fa88b7205c22d86ab1ab5116e19a86ab1b4d0a460788225045e08c422085410d2e0a447488c89066a31ca148c6ab1a2a122419e40f187760ed4112823106aa000411784410a821a5c39783bf0e56116c15780f105223a441478699190d0a46397872b18da0a4434c8d2081e3084c5d18c6d0912022c68a80f11455116e1dd83b5044a08c41aa822f088215040ae885722261a5c1df845b0426342436582b1111e11ac2448d0d23063452365c6cb1745116e112822f046211042a0872f0e560a2422d8d27051e372434cc6450d31116e1dd83b5044a08c41aa872b08b63424365888f18061a2469046cb8b0615ec04684891a2a17242e081971591116e112822f046211042a0828f05120eec1da835500be21bc365808d011610e4397872d0e5607ac06e8cd70a5a116c37685fb0d321ad430f8dc68d97089411782310882150414783bb076a0d5406284530e56300c97588950f121aac26f45418d2e0ed41dd8d051a5e18b43528cbd0a82215c88986cb06aa353c19a91b50e82084c0298d3718e21cac3e58d33090a11ac60186891a8d1f2e000803f0ef2450c8ce8c9b0a12352c19081991be51b2e34b8d2f0a82215c88991930e5e16341e085830af607ac3658d37087219248cd86070c36187c6998d430bfe352a365cd2f0d4a32f41d683b50af61cac65a874110260a24196852d241e21cc6a38c9b09ae1a2426687f118e234ec6998103091e108c84d8a6d182e075c59e454183d61502220c231045e089411981eb10aa110469f8d051a5e15062a08d4f0c5a44cc6a5872f1e6234cc908881f1a86190c2578d470d3e34ea2a0c62d0cae48443018d431a66181c2578d3b248a1a7c69b86451a8d110642a880f04620894119815d1aba34642a08d85248a08cc112822f046221540ae880f0a8236146da86cb0f96190c30384411ae91f2e1df83b5056236c426b84cd1902366402e810301ba02543cccc571aba0eb41da842301e610545164441901e36dc3838db30c1611023bdc199022a2102365c2331b6a089468c872f0e560a241478db10cc3190c34c46078e5e1cb40f584370c4217ea2ffc607088115061198225046208bc397858d0782160c2bd81eb087215046ba85ff1b6a466c2fe861f1b66110628684408bff08cc112822f046215046ba842f087234646ae872f0e5a0ed439583bb03d61b8c31b833506aa17fc2fd85fd0c36187c6d78db30d6a19846d886cb0e230a2434c46cb9a320cd431b806304261f343d48e7d0dd91986147866110a517fe68c8335077e0ed432282b11b620a3c5d1845b011a2e945558533032a33344398ca48a8310e468c8d5d0e5e0efc2c6872d0782160c1da857b077607ac3108485233617ec6da83550c8a0cd41588db1051e2e8a0aec72f0e5a07ac0ae84390a8218842fd86450d4e1a843558dbb095e36822a0c4390e5e1cb40f585410bf61894322877b0bb31a846bc45418c36187c2a0862d0d4e34722a0c6a7226636fa0aec5410bb21b2c2ff815d1e6235b20aec15d0e5e1cac3478643248a35ea365cd5702ba354a31ec62b0c5a34422ffcd1102ba34322ecc72f0e5a07ac21b86210bf6190c2ec86a71a3a12bc2edc6ab1a2917662ec86a70d56176c9228d89095e36022edc107095e369a2eccd670e2e17fc355853e8a8315042c2c6a11b19150635086a71b7605746bc84af0d56368229fcd5f095e356a28cc6971d22348426b8d10897713bc768446387c2118a241c4bb189d117e286860b0d9900be1f385a5256900b609787090e1a11a4016802f046608dc1168fa71f7e3ccc7cb935f00720c1471f82a10f823b7c8ab818f1e9100be38687090e2204bc016845f046e00bc8248fd709063994146819720ae08cc7b183050a324d948204519996a3d4c3e64483a0ae11a46e0904104660174081934f060a120c28c808f0a7e3c941998efe8a7f3f5c82b842b0332105429483291d6614445ea4519a0ae00f4040852906522afc759448383060654047803d1d65117e3868709025e00b4234846d08be0a8483c82330c1614349a780391c7e1f0c40a844688bf120c119845e89071c34384812f005a1c44017846d20f24d94843445f8e1a04bc016846d0a1a117c9a78f0b060a176222fc4690c7a487a017c46909c23804119822d1f0e0a84296802f08ee415c7b1936b1dfe1fd41998057031e1e8491a8f7c805f11dc7d3402d8e1a00b4017845f08e21bbc1168fb088bf08b47da402f805e00b4234812f0cba1c44384863d0e1a1bbc0208233046e493c284845f0906421c003935920c63fb429f85190bb23c442c286f90a82147c920849b21061a3c84245d9831e01322c2c873065a065c792453fa10e3af40ca8f8b0b15120e016870d0dde19742348041249e16a42848237046600bc097870908e241e44108f71060a18342c287bb0f821a5c43586cd0bb61324785853f0a82120c85b453f88e23dc483c83050c1a16143e091570a7e3aec0ca8f488a7f)))) (q (q (ReplayFast.packedGroup 6 0x1f9625b90648f9706541b645d384be00c43f387e50f021ef434b881b0ba60854109800500ae0cb40528efb035644bc75747c581a625ba3ccc0392519118e2d284628ef71a6c6e247338176043a388c4851eed1b2e2e487748d3334dc2978d4e8c8f016c910463b8d363632289c2890a2518d6743919c8a431cbc31d85208c431cbc1df83b50e561a3c34a8647055d187e6b886ab1ae9186e654869b1955181e0e689fa854b1cbc39582a51f7117462e88dad128a27e22ffcd6f238e27e40e38a5e83a3074456f89f914be074c50745d9990216160dc8ccc8acf11f42388d848a8711dc6cc45418d4e3672290c72b0d1d14663538d888a271cbc3958698899b372434d810688df1a0c5db40f180b21a6c6b040598e5e1cac31a4055844a08bc118805508d20164078846f21460eec1da83530e5a160c39585890a8e1c1432184750b0a34da239c4751aad11be078805900aa08c4112823308de18f4234815d08ea3b446ab8d111992364429992671942148438f446f81e2015423485830b1215247bb446b88f611f46b8445b94b242a452f81c1141d110618b88670523071c0de8b2e81e30a4402a846901e20a8421c8059046208bc119872f0e5a07ac38f861f0bf6191423d85d91a650a461df822f01e2181c322805508d200fc310854d04620a8402c8233075a11f422084af09620a0c14844419a760c063508da08523459410440f1845e0894118805500b203c40ae86070b061624102c6fd0a8903c6078820485170a2c23984791ad90a2e6c0846f1ae108161dd83b506aa0efc1d6815d08ea355c69b8d111b220cd423e8d81095e12c42118d890506314420a826316d503c60ae80f10c0d057623a847b1ad903c6234803f077e0eb42bd85890bbe11d423d847d0dfe35b46c088731da212bc258852705061b74104405980aa08c4117822504660efc1da8d5d1a3234fc02c8d8501e20cd46da815d0c860ac46d8828f1a7e133426b846d1b3232046ba810309621e62078c0f11ab90576303846d1ae903c668c8d850e821f348ab8d3f019b105422d4059845e08cc69f82251a320154234823100b20334147828d1b62223c64040cd9a323574666833307760ed41a98469077e03c444782b1019903c668c8d5d199a0ccc1dd83b506a60efc15780cd9a7e35741d683b501e1016602c8233044a34641188d5d00aa11a41508db5066a0eec1da8355045e34fc1df83ad019a0ac4078c423082a2e8202cc22f046634fc1128d19051e03346d840558466015402c80f11b09016602a823308821a5c1188d5d044a34641178d3f00b233348c9872b00b618e465a87411026390465f8289065a144c296920f1b6103c61198225045e08c402a8d3f0872110434b8d5d1a320164666872f0b1a0f042c1857b03d603346d88633051e084c0788335233636d2078cdb11a7e186c34e8dae819b45a423540598e5e1cac02b84c90666390431282110e2236c202ac4410d2e08c411782250e5e0ed439583bb0a82057442b911300aa0d4c02c862d1d22033439685830e5616246608c6500ba03c466c82051992151c02d87051c82190c66942058e5e16341e085830af607ac21c86492336181c30d861f198a33442ff8cd481e3160c2c486e3066a49142a4821319920a3c03d8cd2819b015c2649201042a39046b08d670512198202cc22507760ed4118805506a608bc220854123260efc396872b196e033431e8d1100b2204422c8d270a5a1c1432182b10a32348463684cd102e3452066c055044a32dc1188d0907760ed41a9822f088215040ae8859228221bc2c1858901e2192469385490a660cdc066808d17fd03c610284390e5e1cb40f586070bf6343430f8d2301e2349c19b86b51c3d03c6396872b01e21c12102c4390e5e1cb439581eb0c4a18a430385fb1a4e343430f87051a4603c6296850d031e159a02ac225045e08c4220854102ba215c88980550c4a18b4102863c80ab08941178231088215040ae885922ae1a5c396872b00aa03c4748821525160a241968513051619242a187048517464c34b8e4125160cb4365821505160a24748858d0e5a0eb42c183b50af61cac2c4873310e61c143218d8d229632ac4098423082a06441488371011a0c048fd8c168e671cbc395852d08b21cca365c72d0e56358432187050a5a150c22c8d568a270cb422086971c82464c11885131ace358423592211aad144e22086971c82464c8da8c891b9211ac6c88f6110250a468c988130a5a376c0458ace81e30154112822f046211042a0919301e2344436582910e5e1cac87a4291a442349a078c2250462342411784410a82057442c914110ae444c1da83bb01e20d5410285df0522325c3bc8d0d090a15342848e3d0a5a06542b3429180be06648974205844a10e401f872f0e5a15ec2c481eb0c0e17ec686861f040a348c289877b192d03c621c872f0b1a0f042c1857b03d619248cd86070c36187c6868d1d0bfe348a02ac0f122d203c40008225045e08c4220854102ba215c889872f0e56015402d87c505220a3c399c6611b190a4614883ad076a108c20a81970e651f161df83b50562190c3038d6d0c064a3428487f1233a32846c781990f89015611280f1045e1cbc1df83b50e56015487a82b080ab344419e805518da022c06f47339756023455640f1844a08bc11884410a82) (ReplayFast.packedGroup 6 0x65c119822d010e3d547cf88f504be0a34473866b11d507ce0528029047210e421b9003046e3f340198469003e005c047822d0466060c7aa81f31df20664756830306e21fdc3de81f704c2097c81c84b71c0507ce21c84371f3e0ccc02b836f0fea1a5c108828d15be397a014c0a5006611a421c801f002e10dc014903703e6023c0c1836b046a08bc1138c651eaa3e7c7af8ead03323be435283331ee50dae1b58029087210dc00b8469003e00cc0528d1f03e6023c6b6839112891756410842a86d700cc05284370872347c01481f31ada0aac43389b2855700cc45e801708d2007c04784370aae15744d689a71702076449441f3887210dc0848e03020604347e680e5206e17cc2f681f31eaa3b4c12f87bf0fd20b4435082890d2640ea0f9c087086e10e472f8fcd0be617b4118822518ca3e7c0cb828d11ea23ac56e87690d1e0aca014c0a5006611a42f28439003e005c23d8029011e0394086810302123f6c7348e0903e63eac14682ab1ece08c4809819711ea23ac33591b304110aae12f8b3d1fed07ce21c8e091fb608ac11290131ece065c12f88f511ce0f74060c423076209f2014c43908f600a47b3808708f600cc2f28439002e089411780c1041207cc45e894d1d92469c49480a31c1107ce21c8fdb1f560f6c87d8439003e009406c8e69051a032445840c1887211ec7ed8fab01822b7c734828d03e603b445841f3880e468a060c43908f600cc45e80c101e63822060c033018222f2014c43908f60e5c80980a5006600a47d58087044e3f6c0f988bd06d6382415580c18182345a155c4390baa25320f9c43908f60e5c80980291f56029404382271fb600e430784371a3e07cc15585d584c21f92155c2270072183c21c847b1b0a313c3e1881508562084155895d0aba111a155c5ed003e19ac999913083e710e41138fdb03e6382412f881b0f7e1e541b588ad07ba09f415590511cd10dae21c822701e63f6a014c0390c1e00cc21c80290f821f0c8ab8815088e060c23d850f06de3adc19981991e0500a61af820b0072183c21c847b1b0a10dc68f80a50be600a400b8c4f0c1238fc0fe82551d6e41a417b836b1fb604342ea8e0903f641948aa90ff10d605622eac0a508d217942fb8abe86d707cc15d823a814b10e40528c1708da11ec23b9058814b02942368477046621d411c84370872207c80240a5814a00cc11b836b010e10e405284370472400c81a80330b82065c48491d711e90dae21b84391f9a40d42e080f9117a475c46940a598be10dc23884390e3240140198713046608b4386904510ea3e84823830500b60daa019cc71014a11c401985d5182e10dc21c8719200a08dc20a8fce8bab31c421b84390baa347c01980a508ea35d441089f32581175600b8469003e27cc0478183014a00cc6388413086e08dc11c8233045a1c4c38685d5159e354c46c4acf882a3e3c79b8fd31faa0cd41828f2493e7029423a803318e210dc086810913e6326c3898415032e1c347e98def1faa08cc1168f371f1e00c45674c9b882a3f424f9c01f021a042405080a508ea00cc6388437010e326c11c8d751042071c4f94c9b8212040c0868439086e31946fd8e551f8208cc11687131e8e3e648058639197e42fc7454a6d83723bea052c437006610e40529037193632a48018235046208ac7e68f551f3e18b465581030212397c5368e02995711a400f8017072e023a654c033193632a421c8437021a10547e64ca988d231c40198437087235ac6b688d9193502960198439086e08dc11c80a51f99326e21b8033087231c460b82371f9a1c64052c415200500ce019847708f611b46388469087210dc11b8d1f1b0a41644109366806711b423d8477082610e401985d5014a326c82c82392021326e00b8469003e023c2368c7111360e5c632489b88d210e411c8d5711b10296019841318e211b423b85d508d210e444d84151a6e2362019cc7108da11ec23b8439014a226c0848415032e3f6c6f880330e2608cc116870d1fc23ce47c88acf1fc5226e20a8fd8814b11dc23d846d18e210e405290590e324042052c0a508f611b421c8fc304723f6a052c1090206039423d846d18e210e444d82391c1239a4019809304623d9c12f8ff70f7e1e540e080a491370424081847b08da10e421b90131bfa395c3898233045a1c3480c8f471f36406c74582c500a618dc44d4c71993608e421b8c70993710e421b8c6d082a3c8411b8c7198e211b423a904e98e310e421b904108f641b2636c439086e4dc2075c437087a03aa632c43718ca11b423a900698cb10e421b901308f6400a62fc439086e380260bc439086e305c81b847d2069305e23a847120850dae8da833522ea0daa601c439086e347c11b807891c7238c6a64ba184be4142536ca6d197d2cf66e182d095bf007c6c54acf866a3df255fd1a7028a12dc37088d9185529b685f8ed2928b10ac46cc82109ed21d621c843710e921ae36b8437087a4952434c3351e49061e21b89b311ea155c2ae89ad134e2e040c3486790424102420c8d90cde22b2410c43b087a170c2e28590903f10e421b903508f641647008713005a417c830830508bf1ad422f481785ba4242408c72b0b6e43323f8c335051e084a22fc60d007246ac22f47e787ae19bc2cb87388c130c0c01a81fd0f22182481b84af20c9)) (q (ReplayFast.packedGroup 6 0x1ef403580cd00aa3404020822b033a34a411a808f1aa23a447698c8d01fa3182147c2211b6e11f46d580630ef50886397872d0c2a312489d40cd9ad20efc2c183b5077616243f28d51019a0174030806300be32341578d291b2a336c1a9828d066608846e8854f0a6a2e92066c0cd1a5248246ca833d002e07b4397872d08ea11b46db8d7d0c8218542fd40cd9ad21f940668cdb051e3654401883d0f921ef4238428f802e336c6b48333076a0eec10583530e5e1cb41478649084a00b432e89930bf51096105805504750a3e10580550b0616242a4884b047503361058d690fca35441d683b5084a0eec28987cd0f5203341508dd106aa18dc19a8721002e1cbc396884b0c7e14b437686b51b9e184c2fd8415132103366b487e51aa2144c3e787d10f9a455c3e487bd04160eb41da8425077e365433080cd1b960ac41478471082a2eaa238c0551a0211c42368dab1afa12c42578c6103f63712110c055174600b41104661841635a402a8d010b060ed41dd85891ba20d542a2833510e632c418187ca819b016c31c8d5108b20cb406644598c861cb439587050a5a116423a802d1b6d144e397872b0a26365402d8cb51c8246d41448dcb0cc23742289c2a11ba218dc19a87f10426144c6e547e58fca203411b8db7102211d423d8d951afa1dee25c84af0ef6372a408c2371b6e203403184751b29203640687e5021a204411b8db6902335a402a8d010c0a18b432b885710aa1ef434b917d0d4a32c466d87e9807a017c0cc808e8fcb35a43f282371b6e1c843f4880d844e34a23f4c0551a021814316865710ae21543de869722fa1a946588cdb022a017c1508199103236523f2cdab046e11f46db47bf8b1a15ec263443d876e0ea419140a1814232640e08b00816b005c05a8e368157005c01e802b0156054a21dc01323ed02860e181cf15f1007e0e181c91505005e00f843b014210f400b47958ede491a36cc3dd21f5199605b827c887710ec00f80a111c5182616c84b488774b1c00f80a10876005a2fbc4011019007e046801e8be70f7c33245d5877e17522f6c0bb098106de2d986d702ae06da2f2cccb0e9d175602a827e8ba71dbc8fa44b587be108a259c38114d510f60e481cf11e910ee0e681c9114510e6204876910f110de0648e6687571b643b78c2e86e31b74689436b87ca3c6a0f9c25f0359005e0f9808b002e2712168c5b1017206da0f9c1f31212071446942ab87da06da0fbc5b1165107ce00b808d1389061e1e990d3194d03ae202835281bb034c74040c18d2242b2052c2d52215028e84e867e8143007c32f8017067a10e421b84ef092900ce20191388053386c0738e7e804b16d42a3401f867a005e00f8017086e11a401980a5005211b423a80c101ba009404780e5021a040c08480a1014635d47e88e631c0a1754118822b1eb23e8c12f828d0ba60b42051c0a501ba005c234801f004a023c08680c104722142012c0dd0182009411b92b0804b030406e802908ea11b40528439086e347c6ba8821004a040c9ab8e63033a29b2012c0dd086e10e468f80a5005211b423a8d751042030400f80250722496c2ea82d9014616d486680d90b4a169c2598e63234e412c70280e71081028e014846d086e11d405280dd018235d421c8d1f072217541178f591042319492d85ed0bee028c2a9852f0a62413477d819901d63abc181935d07b6260a051c0dd086e10e468f80a5005211b423a8d75104203042f685f7119a255c390935d07be469c49980a31c09037606080a508d213dc963808711c503060198187005200cc06085a3087a10e4019802901ba151423a846d086e07cc0168d1e83e710ec21b843d0b2200b46ba40dd8b6a030622a89ac805302940198029046e03743368c03018207cc0c3c9b30ac6061a0f9c5f30bda10e425b84b309e6204445e868f137a1a0c7ef80f31c1903060f983dd0052029406e8233047208dc25b80c083e717940148469014a03743368c03047208dc2f9867f0e520daa06ec0a5005208e411b8439003e10ec21b80dd046607dc050837103e634dc155860883e70dc406e81f7005208cc0f980a5047210e41d59357010e1dbc0cb88e7121e19bc7b4825f1c150eae23480a5046e007c00b808f256213da1b8c029046e03740fb8233006610e44a682ab006607cc16688bd010e065c47a42ab9fba3ce41328df083ef029401482390bda08dc01985f30872005c0128109018612d40d181f7117a253415589b310220b344de868f0d063f7a0fbc1a308d20f7c2158423076a236206ec029047208dc0fb80dd07ba46c206ec029014a17b411b81f705020424116801f006617cc01288bd055612d44d9837112d61a4c06e8687058e032c7284371a0420e941d590f310223fca0fbc233005107ce01482330872029401482391aae08dc7e18d55006610ec21b8f4703ee07cc1b88281129a18262ea895d098e15742d4895286e30294014823908723554084889b18d907ce0528029047208dc21c8fc303ee07cc01c860f1aae355462787bf0f861e5440a83710872179400f85f7004a12dc33e84471bfa14249b490510dc2395c8688c1086e3029411c85e5046e00cc23485f3129a19fc1b5c5d50ede4d5c27b41f78872098412f9015096e37f20f9c1f3014a00a411c8439086e400c11b8fcd0066040c0848e5f1c06) (q (ReplayFast.packedGroup 6 0x11dc25b8d98851734fc20a828f063610941458d74863715ec50d8b5f01da431c7f38c80851f34fc02a8cf5077e0eb462b827d04be03cc50d419f9a7e357420a83b5075a108c01e806100aa33d41df857b033e0d741478c5704fa470c12f8af9037a2a720cfcd3f1aba10541da83ad0846015467a83bb084a3b141928b5f033e09841dc410980aa357411d81091aea0cf4145c46d241236120cfcd3f082a015467a83bf075a15ec62b827d2386097c8e98a9d03163332084c05519ea0c141818db31d8a3292080c05b019a0424080822700aa33d46ae85830af61ca43958d190336004c01e8041194a35d418187910f761f0434b919322ae067c7b5828b1b6a0cd43e5428b8a5a0a846c2846d1025067e68c83b507760cb41aa8741054236120cdc05f011e043417286ca8203015467a805b1aba03341d683bb199a040417b832506463b146ba82270c1e00e468c805703fa1eec34b91b50e0e36d2080cccd0212015467a805b1aba066c18283031b663294762803d1aea089c68c819f011e04040dc8c80833f018c6c2846d1079066e084805b044e33346ae83b507760d4c68c833303162ae2084c05b0212366402a8cf51aba0eb42c183b50af60eec0cd8199064632942e483030b822f8c2b382a11b6a089c68c8355066a2f320cdc583067a333402d81091b32015467a8d5d075a15ec1dd85431aea17240d085c11d8a0c946d98305037213b464081011489042602a8cf51aba0eb41dd810900b236c40cf819b064a0c8c7628199044e35d46668d190c1e00e43198d590991067e02c8db100c6043402a8cf51aba1cbc3948305060636cc6528ec5033235d41138ccd1a3218cc26487c90f7a313c12a91551b5e07ec62b81b9237632020cdc10d075a15ec3958589033e0664652909b033635d4292850f0d062faa0cfc1831aba0ed41dd8ccd044e0d4c68c83330c66132451d87cd03960da2084cd8500aa33d46ae83ad0af60eec2c4810903320c8c652909b0606066c6ba852508da143c5ef419b994a015467a83bf075a12bc6d784b118ae0a140d5826515ed04266c2805519ea35741d68583076a0eec2c48ccd0a8e068419e853108da089c6ba83531a323b1419983251b660c145e5405b8636067c0cd828b046a361469f8109072e040c02e805519ea0a3c047822b18ae00440208d1904be35d431c805b0905042669f805519ea0efc1d6857b19020cac0848c5704fa470c12f842109e611c2195cc81065610860ce8584865734fc1958c8100aa33d41df83ad076a08ac68c82af051a176402f828f18ae09f46a4432b81da3202145c23503360c6c0cf828b190201646d892091a32108469f8633197e1f243c0805519ea315c0188ba08517160c2c4832b0c923ddc2a48235033a0a2c23c43b9897a36ba0cdc19b033e0ee422c833c88f3018c4244471803e333c580445980b21a843538dbb08f612bc6bc442180c60e5c14743b98336067c1dc815d095e11d428c43b9833608ac0cf80cd0c7a160c2c487150e1e11bc2a2845910aa1a5c8c984211a4e36447488cb50e82145c6448289065a336408183b88843015422c885710aa1ef434b842119da34447698e912402314463c8cc9021200ec02e819d011d10868c980550a5e4884409804f072e337c1478ed3188d066e0cf80cd046a066c1158d04833718b421084710cae21540cd91930e5e016469b8c5d1026190c34c419b88e2082c1df83b50e56351c158819a88e311d423d8d371a6601642578d470d36350a210c71508dd067e19e80cd0636067c23884211a7d11c6066819f084211f469d446f80aa18143008cfc88b33cec32b86291a4d10862c1857b0e521cac21086ca888b032450a419f8636067c22284591b321aa46d74459888a1aac2a0426380aa11641318cf888b3098412f8c5a888b0aec212872f0e52186433f442580aa0efc1d6827d097a17520cfc31b033e0d766ba8d99060311dc19e428b877e0ed444786d2833f0d7415d86ab060235c402a8007084a0ed43948e71033e179c57190fd111e09541458442884b16342bd84c0833f1094310801700760eec2c480fd012a067c047442580ba18821aec31b0c3e0c6c066835d0d4e1aa46cc435d9b3a36bc23c8715002e36bc02a872f0e5a188c6df835d0c4a18b42fd81ed1a390d7602a8cf9007218d218dc7190199098e1318c4284431a1c3418bc083371a1c23740cd833636dc11c80cc833708846ca85830e56162423a831b1b96066c6e885450a5e1a0c616419b8636372c1108d95019a11d431580551a02181438586571b9e215c42a87bd2326162c28b84d71962336c646819b022a019440c835c863708846ca80cd06360d761158d28863711d402a8d010c0a016c18d8dd10e2e4834910431b80b6015468084750c56181479d821710aa0cb48c98458851f04247b64221a14637442c183b5077616241108d7d051e336c2a48533088a34a41ae833f17fe11ec7c38db6851f08848518dd1051e3ca46db428f80aa34046be860f0072033439687290c5211ec31a877922f6373c6588857063604540cd911311521e6402185090c2e1efa110c0cd044218fc3228db71b9608d43508d508443428c6e880551a02160c2c482211b6e1814147871710aa1a5c2128cdb0a9248042228d28884b428c6e882211b6e01546808605051e1c5c42a869710ae) (ReplayFast.packedGroup 6 0x11de1768377064d11ce86d86e088df19f4692446d8e4a166c3ad446b89ca119e22a84de88bf093c3384459826a0d32216c2bd232d10963b383688843101c16c90a487d7014465343bf872618221ddc2fd0e750ee61c781a0876b149c243852286df19b499440678b6e1694283806708cd0da62d392e886bb38fc35a87bb10de1bb21adc5b70d290d2e19b83331f290cae77383351db5020e10788ce8087020c03b802a802f02540218016863b0fac6958461222a19cc02d40678c864454331806685931bec63742a5848e43cc1d2827e81c316d407042a18b4613cc2e6427987c2340a022c04504f20c749864017802e3dba09dc01702750a3e00b8d7e851b005c368421f802e087a143c0170d81098e00b8d3c842f005c3ff4215802e1af2100c0170695067e00b8c628337005c683415d802e4492080c017224d03c600b91b6819b005c4384067802e10b202dc0170bf500ae00b802a80b316e437c852a80a34a4c43f4005867a0014033805100ce001423a847d241236042578d890c760a943538d3680a348240ae400580ce194402d8055000a08ea026d0a30a8d0016033805b019a160c2bd87290e560134002860500a2066c38380591a4e342464b862922fa06543bc87c10f7a3d7c686914110ae104c020861d0cae1dd492784750b7a1424688819f0ac90166394857b0e56160c028819b0c5a016410b833d08fa11cc078853e80b31ca42bd872b0b0601440cd80050202080410a833d08fa11d46518ca1095e016430d42158c5a327c23d910519d5080619a8707195d0406316860522fa065418187790f821ef48ab885706da3cec19a847d08ea1c1c6c88da71af612bc02c84cc80a300140288d09196e063c0808c971d8a230c6864101a2fa0c0c3e0915706da1c1c1004051876a0eec1a980050202330410a8c9d0e0e01446b34217993a1de46a942159d8a230c6a94101820208546478ec51186331210ad17d032a0c0c3e0915706da1c1c19a8cd8820318142c18589031e0ccc02b86a519d612343e487cd08ea1ef48ab917d06de1c1c2a481011d8a3ddc65041019af611ac299810d03962942002c05519be18b4672858d0b0615ec394872b0b120404659819b192606543bc8ce90082187492785090e0e33fc19a82150f9a1e5c3a0928b1eae0004002805318d2223c67d869b19f212f42578c43000e03d441c4215a2ae45041b784130eea16f414385651eae067e2968e3c820318b402a833300ae33ac6748ec51926499c383853319fd0136033805b019a01542c685830af61ca4395858908de01346728cdf02020a340cd8cb30666015c675848d19d211f423a80071eae01642578cfb0d3633e2080c05519ca337c0808cb3031e0426199921a8203015467e83bb075a0c94328858d0b0615ec394872b0b12066c2938c930a222f7c23a871f05423d5a026c05b00ce194406685830af61ca4395804d03360a34080871f054204246918511192d04062bd858907761cac39485830336149c1468055075a0c943288bdf237204020cdc03d0332066a084c0670c5a016c066804d08de01541dd83ad064a1ca439581011e762f9c5f2885710aa1ef434b81fd03f200c41eb866f0002085410b92c30d0a49fc3e9410180aa0eec1d68325077e160c2bd87290e5616240ae847d08ea01046c08d8f033612bc0cc8d890a4e3284258851118a20a145b0404d80b6019c02680630ca20d6c38f404d80b6019c19e85830b12151c1da83bb06a601541d6832508e6040423a81971b1e3444664804d0666154c5e5410188ea0422033c101046e019a084cd8f060a355a081c0170dc60cd41aa897b033d019e080805b019a01541d683bb00ce1c4c1924067819a016c080806700be1c4c1d6857b0b12040c30a8041249e042429341038e1a017c38981030b1215ec2918263051e0cac16484151ac50cae20a8d52859314345ef846d228a10546ab428f80aa338c6a58d4f08be34ca131c5890af6148c1da83ad08462f541da83ad08462f4c2c18589228a15142a98bd680cf1ca4066871300b6040c1da83ad0846160c2bd872b0b121c342a487750b92098c291828f00ce2f4c5eb855317a90a3e2c485830a920eec1da83571a5e32f41478d4e80cf015439783bf075a1ca4279852100ce184425b827d0cfd019e02a83bf0b1a0eb41da857b04fe131c162806714520b245a942639f0e12c421284af04c613cc5b18b5f142e0b3c34c431b807a017c08a817d23de055a081c2f70e260a3401e83ad0e1a040c02f81098332474c78d808e82071ca438983b5075a108c2c1857b0e5616242a48f870eea172411685890b0615241dd83b506ae0c6c1d6842300aa040c1958cb319be430c20a8f4b17e9040e2c485830a920eec1da8357198234246b38109067e14cc0818bf5059e2942195c5890b0615241828cd51a46373420a83330a662fd218dc0551a5e338c1828d4a851f0cdc2998bca851b01541468ce519fa0c1c649428d995a0c141848c9c84c701541318ce3189609946a14201866e349a0cfc65b242d04261df83b5055e359c6398d2f1a1214cc14682008203016c0808109033e329402a83bb075a0c8c69f8d5d076a15ec211909b082a064458b8abb010e0a2e0df8a3c833f042402a823b19ea357469f83ad076a00f42118415033e021c19e828f051609846d784bd1aea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1214bc0f9080a0fbc07585f706de491c3b7895f052e26621b7c36f052e13322fbc0eb131a261c3b7863a899b13344ac436f932a072447741d981f2101c202840903b20dbc4af89e3131a26644ba83ad879e17da1b7c36f01f210241d68639248e07244884639875a0dbc07c8639248e101c31ec1c911d118e697583ad06de18e431dd247039223b231cc1cd0e4a03e42028639116e491c47792c703aa248a31cc89101f20fbc1759337248e13360e488e4875b03e41b7859703b2101c20483ad12c2251c4a183d325d622448588739039a22ac96381c30c390eb62fa85e703b219fc2f780f90eaa0dbc2038409075a263c4b284cd18610eb607c8407080a10241f783ad0af917de17585f68afb0f5c392899b12ee0bac3f3823f23310eb62fa85e70cfe17bc07c8755080e10141d681f31862259a1d6d2cd0fcd0dbe0ec80eb01f2101c202840912b2277c4ca896f130e276c17583d30bed076636180f9074a1dbc7f540f9872603e41d6842282070e141a440f983de07c407c83e1078615f41b7807881f30e4c21183df01f210ac48a877312b2040c0ec8087115503e621180f907be10ac337893b0ee6070c4ed41f38cde2662081c91512b2075447240f980f243641ed83df01f20f141c98015004610ac08180c3114a235448f88890f16167c45588b30bea179c0f681f103d60d2433f87130c7207cc182870d1e5e4c040838335116d18e67a78fc504be37fa081c42b0bea179c00a802703d6040c1a480870cfe1c4c0a9902b1e9e3aa41848921037a23b2081c103069107ce7fa8f85060607ca081c42b0bea179c33f8713010e00540138153020607ac0c888ed06060c1c7c2410383d6040c0cb88ec82073aa476183051d2903e603c90d907be005401180e501860f6c07580f90c7237dc07a8fe9020618ec1c983488c77124c50e410383da3e4c0f58f3f0bea005400e85f903e2123c04783911f8a10ac1a487131fea0c143868103020d18e62fa85e70cfd03e603c90d907b60f7c07580150046039406185f50bce19fc07c80f301ca07ac6f38e1109ee11a42478e07059a110a31ac9db0cde2562316d095242a24d2314c36105d60d0a239c47303c207544924473926a074c4d740eb88e6058c2f385f90a9e03ac3708773002a00741c98add1a16023a075c1630ee611cc2f785f90b424b4c95e86290726441c07587048c5318a4239801d002a023a314d0b902c514fe27a91d6863702ec13e41638902071c29f85a7090218a4239854f0bea179c45c897d136a437c4a5867f0cde4af44dc93150d06424c0cb818d032640a478c8ec10702058c18d453f890206f429f44818c5211cc44f88f10c5a1d9c488848107ee11cc2a7890b11da17d42f38015004e17e40f585a721be239433f8487059618d4370815711f61b240c38b391d8518d697f84e109c6172447b85811a8918b6239854f121618b486f88e51d9a16dc48885cf09c24bfa316c4730903070446f41638ece26e41af870f0e2a0e044c8816305d626a487b89a301c212048ef462988e6408a311c0c91d0118462d190c488e711cc0e5861088e711cc30880e50c4642742c246238a9e26d44be83d30c22252c33786210b4e4af459d89b88c4303942c24473872e18442a785ef0bce17e43b992b124b608dc39187210dc211cc18a92d30b6e4d741e2861f037e24ec59d893e8c3f06fc30ec93b0cde2452308c0870a9e184430d85e70bf222e43b983952562475c92d82d9046e138445588af0e4619bc23985b719e6236a30dc9b50fc62352308c54f0c22021c46a46139d3a143474d4611882607bc00e802307ea070430884150c26021c46d88b30b0a0d8445b861d112242c465388c5213a186c06d88ab188a4cb4457461d83da07c487192eb0dc622bc20593008c3707b40f7801d004606cc89483a505ce036c290461989c64bfa309c76705920da449083611245184604383f5079a104c2c285a7257a236c99e84170596182684e88aa8c0b16d493e448d8b424af2075c1ed003a009c0f88405091a03aa2ecc015003a495c1a440eb83da07c407544818bde007424045c18702197c38f454f8eda16942e083ed1856153c2e745c1802a009c2e081530bb2181430481bd11f5182630481bd037e227a304c76d0b4a18242b085552212173c27a89be8c131db42d291090b9e240427a855311ed181601380150b82054c2ec876d0b4a237c30288a50c1224ba2ecc76d0b4a1b5c29385d90b8d18262b08555125624c427a92b68c0b17040e288de8bb31db42d586d7095e14a22e0c5a50eda17042ec83831792182400e91090bde447c2e78605203918263b685a5221224c40e089a88bb31db42d29109257a0e5c2ec46058b0a13d42fdc4550679175671a8de08b8317042ea45d98bde005400e80270bf2060438281a1257e05622eac76d0b9e337427985848b830d7c3b68015003a009c1d2915902b215040d0818123ea162e04385858b0a07040e588a48b0b24940df88b88acf05d4911454f896e470a2a1c89723f915063b692508a7f071c49245358b724c8a191c015004e07c40f5832506461b740aa452b89de173a290d315057114660d1872907da436228bc01500463a5c0614513860645f40ca8de489af251c266c66f1319120e0d18482891b4d241aa44878cde242a241c40507be436223cc21922c5) (ReplayFast.packedGroup 6 0x30400e8023083611e406d81ed03de148220dc1a30c3e011a195c3e7018217d42f785e70bf225cc20d80c7039a1074195876b191611e2195c5f50bde1a4406381bf090243640d1832b190912063438c86883b031c2fc85e70bea17bc4b9895508f2436434889df0d0a321a20dc41b039a25ba20dc773084e073426b820e87cf17e42f385f50bde101c4b9840907ce106c060808305be19fc20e897717fa250a20ec0c71d0239fc342866f12c11066063820d8d0a3a02060c20d090222e420c841d0181135e1c480ea890308341af808305760fd446a83cd0826105c40390b109ae235484e88ab0cde1f9c99d88cf0b36231463f80ea841b083424084d6841b083420f841b0183020c46a85f50bde179c16c82df115e19fc455866f008e11e486c80c111b5083604188d50e4a17d42f785e703da17e431e83db084e0f9c2028409080e22dc46d8973115e1a147de8e81206208341eb82df115518f604188d50e4a17d42f381eb11660f4c16c82df115e19fc455823f0cde03ac46787e7205e3e2443f82f907fe1fea31dc1c31149145e1f281430a2e4bba240c8b90676071c24092fb113d0a161f48284851b0a3431cc5ad020242da01fc03f0475182607284f685e71bd4179835684e3068c2dc84fd04e22e02016c71d005a1c8a25fc4ef097d17de1f6922c82fb004c007817c8bb316e42ec43bf880e0efa2ecc1750e05146616085188acf0e0c2b3458b87ba4892164c76705910cbe33a8d3485fb1224325405580aa338a14ac3cf05f9087e00e821e84b3099412c420d852a0cba0f4c1e904190e761ce8ce68afb0e7493a439985824cb2133c39904cd14661eb8da2861f0154187450b839a42a2135c38f04d5141e36b8d9a89d71d848ac42b788121da415b40678ec6019a26bc13b1171120e97d80ea88f307bc0f8872b08120f0a18dc3dd06350dd61f48664869742041ba92e306950f9e2fa85ef081246fa18dc1ef03d60c6a1e5c03111fe463a1bac3c9079624520ecc375038207621bac80912490d4e78d808381060d4c45283490386233a1a9c08306a60dd41a488ce86eb020c1ba80830a32101c457840911b64bac44887270e52120c45b83ef25c622cc17593370c110dd60e4889e86a70d2419d408381060d24072833a81070d241a98519039a039420393270bea17bc204869112de020c4ef80c708360b1c3428e5086a70d24156c1cd129d040e1568102869300bc075433b8676073c0e688b8867726bc0e588ce8657246c342893e864725a44d780d30d0e139c7394309847e1a1c85a87fc852f0dd423c425b83da07bc15d80f9262a0ac20f9c59f03d61e9c8588737123e1b0c3368329024206b404f81db89e6184209dc1c1027607660e388de82c702ec1f1828482ab058c3ba413b8826162a097d1c90b424472083c0d90bce07b400a801d03e207ac011810703060e5c04383490cbe0c2c0ed82f71c76493c0f9813b24860ca40cc835302aa0764386812f005a3d147ff8f7b1fad07ce0f681eb0e261c247cb8f451f9640047eb83350c1e00e470c41db81b2041c1cb80870692197c0b181f303b61c4c0e7808283e71c34016808303c622fa0edc0d902c6041c1cb8087061607b40ed819906b2076445b81e31329076e0ed80d902c6041c1cb808706920c2c32f8b1903e61dd4275825b052e0d841954297930e078c459425b8bea179c33f81eb1f8e3a7c79a8fc50612135a0f9c2970e39076e06c8163020e075e043845a82ab22dc0eb8922820f142c06c810702c605520dbc7130e2a0d220aac47311be076c48241078a160e341a485070bea179c19183e70cfe0f141d282f703da005401381eb0afa1c4c386832922c605541fa8509020e3f1c7e284171e6a3e346968fc90c1a201435a86cd10da1e0c0fc81f304b60cea083c5f50bce19fc06c81ed036e041c7c98197066a23ba2bec5f50bce0c8c1f3867f074a03640f6801d004e3f2c7fc81b71f664d248b141b7836e07cc1b284868a0f17d419183a501b217bc0f681ef01f20ac43478441082a1d9c2db812f0a0d142e285838d07ca3c6c2ec450b81b2058c0e3850a8a9f0bac87b44eb83da07c42069300899b071c482434b878e0f244a342ab8b660aaa195c9490bea179c0f5867f03e63fd479f83051f890c2e18582cf059622aa185c8b9059a252a14bc0d903d604bc016897f133a3b1c4318f44836f252c47283651291040e00a8027036d03e607c8943059625a207cc2c1058a252a06cc1f103d603e41d280d907120c9442f810283b3076414b832b1dc10a5e19f834b1f1907667e4834b1dcd036614b80d903b203e4203840508120fbc07584cd06160b044a3895907a64bac2cb9172861703e4203894312de0b3445780870c790a5e06c81d901f2101c202840907de17d42f780eb07261a441a486510cbe1334185894312de25b42cb8296899b277c4c7857d12c10c2e1a486851ffa1c4c7fd429789d619bc85940d981f2101c202840903da00740f58023052e263c4f18961133625dc1858391010e036446d80c7057e38bc7228e490666389418181991c410c2e07c8409080e25dc4b0823f131e0f3c0ec82c1081210144cd891106c6057c013801d02ee0bac1f78cbb0ff61fac18581bd02422c6449f429781f2101c14b89750f2a101c47481c90a9e25ba14bd34d0e4e0a5a1b7c68901a6)) (q (ReplayFast.packedGroup 6 0xac44e9876b0b6e168c2e54369856213341b492f713a50da63b9831504c60da4489855b13911336158847925ee2762158c2b1053e098c266899e85631dcc2e784e1086210cc15844d78ee22462266c4310866138c15844878ee63b32241c4d90903138c19e44798b6a168c2e585c909e60a7c23c8773117511e62da85a30b961724270829f086210cc3b980c909b61e2444a92a50ece26ea239d0c90ec62ed220dc5b5240d0d2602d8023089e149214fc34904c611cc98192a709e6173c3b6826309020a7c20d892c853f0fdc23c859f053d12060e0894088e7071c23944798836271a239c34909e6168c13188f924f2138c14789128837138c14743e7800a16421a9c8370a6d0d2e3b68918851f10c4219828e8693098c1a481cb11810d2621884330396168c95e88dd09c60a3a19dc04100c6023a14fc727086a10cc14f4325a3fa20a4192432b83d6209c192c43108661a0c983426384c61db429543238d0613a48f1428f851e46ba158d2a5051f1a0c8f3428d91e6269495d8926850b101c5d9426389de173c13182850ee6071c4db42858ee6098c3b381c7037a249c4dd85a7038a22ec27a85c90b020a1421a843308da0ac44d2428591224a92131c4ef23ae0a1413182870b6e1c9421a843311e626ec20191fd112211b40f589a50b3e0a3a131c2630a550a1e2d1912a84c707040e58767050a10d421982631282237486f89630cde29942cd828684c707040e58285086a10cc146826311c222842c085c3235e224423688fd056302e48b8428d8382072c1428435086646bc448846d01120a32143c91312820a1c4e94285921a0a142db89e5254a22543c482b10112235a158c4310866032427484da855b1c9c21a843305590a1621a843306460a142e782b1136e0fd43b389e50e4e0a7a191c5930b920a1621984e1086213d446b80c909b61e2444a8285064626dc3b592a513c90c8e2e785cb09ea169c46b81bf12790ac621a84330ed60ac218ec6810ff10c6e277830b8b4647b2131c1cb0382228413188e08563279439382ad88060a7e3ae8542851f13bc8f4844923ae15fc94b8926851b229c4638287828a47a42bf915a850b07040e5893d11ae098e2d384f50b91019e206806684b7034c2188433104e136c10bc4e10b9d08561ed91a883e308641c0840b0fae0a7c15c41ef894247548b041eb886610d43ad41d9949607345fb41b7a4863eca0cfc1350169066e1698c4482ef0f24992415d880a0b6463a8a6b04320edc371931305610556299852f1dd904ee8fe84e90d61042e776852f1de9041e76b81fc802b00541464103802a18e200bc015002d010e00a80428203005418e4067802a019a05ac015016902ae00a80aa81f3005414340eb802a098a071c015042d037600a821481b300540cd4083802a21f202dc01502b900ae00a8100805300540cf4027802a016a011c0150055007602b922a802b00a4013801d004613cc01480150046169c93c4023804e00a40418022803b020c00e40278052020c043909d0a2e03ac19d401da04622e40e3889e802b00a4041801503e207ac1a9801d02aa0f941c681b7064900762f385f5002a00a484e83530cfe020c00e8027020e252c4da866f1ff203e4185825b010e102c47881771322057c78e4083802a427406c4029805216141c980290b0a00542158773055a18ec46740298052021c0ec4029802a0c6c06c40238836367c266401580520b94041810b0276040c2fa85ef003a008c00a869312d2038c3b380dc81070d240854015827600a416b894b0206103c08585b70e560aec00a81ef003a008c4da82850d02020c49292a310850a1608192fd021700a416d813b005218b484e894b135e139c15d85f50bde0074011869312d2038c069868706461e1408590ff1369058e337816283e70fb427540dd8d0e037209dc13b090607cc1a9862c83e718b409d80290bea179c84e834b0cfe0a3c1f382db057617d42f7801d00461a4c19580e30d0e39ec3e2816389ce165c8cf413b838e058c01482850275058e6cf8904820700a415d847903e6040c1fb8163213a11cc47284d7090231dc96d848689af0a140144473820600a40b181e109020a161b580ea82c704ec081c1f308f200a415d88f10d064a944488895216221940b189af09ce1abc239866d050a252c33789b507da16cc2fb80b90205058e1a480eb136a058c1b5892482c707bc0f5891f0ffa19b40b1894a83e711e401484d7254a224429081f3135d148623c84d7080600a415d909518ee42744a5866f25b626d20f9c0e5069203ac30d838f25f624941ec81f289af135c241862c89af120c0e784818052427423c93150d064b6c2fa85e70cfe1dd431a909288f326e42408479090703ac97d813a890326e40e3891088f3073c4ef441f81a6107611f8b8286a70fb41a9428583de07ac05b82848837367c4d7428f8c6a106c14781c312964b1c48a441b8c6a19bc1f381c3136a4b1c30e43e7839e276a195c1cf12dd0a3e0e7895883db19bc8cf40c185d61d5a041c28f01d500a60148083018207b40e689da83db00a40608083038a06fc48584831275036e27791d6805300a40608621018200a419d80eb25f6408a014c08301b60f741ef841f01820b642f385f50cfe005401180c30bde17e44b9861f0051036e19583e70106179c2fa82d50cfe) (ReplayFast.packedGroup 6 0x75415d90eb14410e86344861c86d327dc0e38a5d037a28341ef81c914ee1dcc8fa8a5102f6057c1c98773032e3bda0eac369074229740e08a0d21fe07543b68c2b096e173a1b4c3a114ba075423c84db25f6290c27a8a7b09ba0d841b444dd89b642741d08a5d07ea137227ac47903aa136c27a84e7144113d653c83a114ba11e497f84e3011a299a26ec479072e1372273c0750051137653c847903aa136c97d8a430742297451082cb0cde31ec0c38fc50d8629bc3a18145268d136e1d08a5d03822832259c7fd0f1e05da23cc3a114ba071c4fb446f87ee0782218c66f0fa90e8641681d594ee10c41d0840903aa28341ef922883ab0e8453b81d513ee11763b49246874329dc1d08430886b1b2463d4433994e21fc855874d0dc612ca1d0c3a1146629dc1df81c314190e8653b83a10863073c52e43a194f629dc0e18a0d25d6224485883a114f21f9c84e8a20874329dc3b79247074110be202837909690e860e489f686d30b24528432b8ee6453a192c24705a611ba156c13d22b50aae16a851c842f1dcc8fa41df8b3e0504506419f833e070c10b842f042e077c4e7832b042e0c944f082ad0e4e067c21a84330b3e0aac3ae887f112e4bac96587fd12e2265c4ad82dd07ba4812156c21703be273c0cf88d1055a167c195ce3913b90ab610b832513c21c9c19541df833e085c0ef84308557085c192836913c1077e0cf821705562624096859d064a278439384350866077c3ae86c90fc227743b782ac8557085c1ca819f0b3a0c944f08727086a10cc1ed81bf0eba234444b92f105550c9610b83a1136210240cf832513ba3374218c1bd120d0c9610b8325085f26c41d0c1c1033d0c960cf859f0e4a10d421987690eba1f84156c19f042e06f40df890711a2491c15d82dd05c625c44ad81e38d0e0ffc97641df885e10d41b4882e833f085c0cf81e3139e077c4ea85530aaa270c046890683bf085c0cf8325120e077c4f082b7038e26c20efc19f042e078c4e781df13ba166c1564325842e067c0f189cf03be27742cd8937064a27841b4887f194e13d2192c217033e078c4e781df13ba166c392843508660adc4d8832525362622192c217033e24dc31681cb11a10aae975897083bf067c10b893725b62344107876103be2782131c171017d078e0f1819f042e24dc13181f711a1098e0cf8217126e071423c890683c7067c10b8937028a241c0f18263042e067c05c893683c7085c0cf89370b5a078c88789b0851f1da410741eb8a6640fa0f1c19f042e24dc0a285e683c34cf40bb419f8b7e067c27381e10ae6209c0f1894103d6247414781cf124d0a3e0cf8409086a10cc1ff80d30eb61c941d0893d09ba1d941f092e083d7067c0f08573104e078c4a084350866073c49381cd0eb6229c392893d0eca45420f1c72703d507860cf86810d061a1c4a0891d039e249c0f0893d0e4a139c0cf843508661d6c3ae88271112136c3f380c522de245a0f0c19f039e249c3b29151039a229a0cfc1e3033e077e2018324833f077c0cf88d7258e14820cfc1e303c2067c218828d051e0aaa218c8c70abe2282155c9a50abe23ca146c76f15b9067e0f0819f118e157404688c0833f43fc58c806f033d078e0f081df051a078c4e9855f0aba154448989c913b210c415581cf0b0910c622e8b1921fe04d405f41e383be0784146843103c601663b080590c8a145a0f1c1cf03c6187a28bc3ed0ec203e2218c7610555078e0f18516855730ac217843121fe12f4820404b87da012c55785f5055513ae0b990ff017f02c405f8022851b27944e88551039e17ba0f0c1df051a07844f284eb121a0c5429044eb8ab2071c2f741e187da13ac71c89bb25760782146c50903be17e471c8579051e0a322bcc5590ac60fb48b686d71c7216b487f8579222e186a2bcc4bd23be2702260c44909e215e426045f98bf20c5414789b68a2f145c2af855913a60adc4e54517922623f415b855112050a7e1b0818683c7187c21c89d90aa2274a0efc29f03be15442ac81e3039a18d445083150a2d078e96380b9039e26943a188f283bf18e40ef88cb258e073c4d541df83be078c48189ab062a3b244e58ca7130918e62cb8725086a10cc905463591961544463461f935615444d2429f853e165c39284350866187c0d98d9b078a1b0c90587368c3f0a7c30f86211d92165c392843508664a6c0e688b48c5b0594977806f016918862ae80890679187e0e789a5039a4b1c463429f83920a7a30ec23f16d90a7e0e688a1258e0a7a30dc28f135517e60e4890c8097012c76292990bed17d625e85f68bdf275c15b89b68bcf071c48345858ede1d844dd41e183c2244a2b9c4310866139c26c44db886210cc26d454382da05c405a4521839e26da28bc1cf117513d6764898888f30c540e589b085631dbc107429f839e23ca147c4e7051d098e0e288d084b71dd4107421784c611e414f82b113b22d5c4eb81dd0d02085c12d8435086210cc236882709b1098e12d8263099b154c19e4217853e1dcc10b4369886a10cc3938776853f096c23c829f1356098c2a9899e84b7096c14f82b1137612344d2425b85620da426684f51282475c28b891309c210d421884330ee638e495889e50e4a167c2b981eb0f12096c26d897901920b7446e451784c6272423c855b13b113d62db90da899b))) (q (q (ReplayFast.packedGroup 6 0x2aea21ec43d155a0b3c4f5443d858a0b1c4f8427384e610f2382c3db23e9121624289808da709343694327876e0ea4193426784ce4cda381c3e10ba51bde3b791668deb4b2c5b5415d86f20572373d2dd15391b4e20591a886eb091c1ba414f829e04f4368c0d501ae008a360c6870d811b360698b6c8c37073430d46cb83862a1a35fc1cd13d11a960e18a9289d71a0c3438ab68983032435244bf8b521302138c72b04e1121616786be88c30f8c94e441d858210721dec16f09d5085620282148677112425f41d587b6075216ac4850675066e123819a852f102c14b427d8cd6091c20382d5077a0f7413e430985820c2210fc461043d09663928258824f049c5ea442d879210b2360c2c102c51afe16382cd16a91af69378bb0893f1c5493b4251893e0942357c70f0a95152638785488d4b034c51c464f8dfa193a187c3051d4909f6187827c8d3315d490945478aee15d42a3424ba462092a348c5b9158d1a3e0ff843d219d19f627e867f0cfa023a33fc041007a1492125c24b0d2519f602f806324d519ee2588280840b191410246758a1e401a338cdb90a89199627b8dd48cc313f42a2806b240d195e0d28d768c3b187405980228c972dd450589f5024a2902125c24b050519261f4909a8acf494c90485668c870d84527464194b629846538a3c8baf15dc2eb463d8cf619d4013461d8c3a008a31dc5970b2a29ca31cc7070e1e0c9a31ac635159a0d84561463586ca0d9c5e8461d81e23d9205ec1730c3902be05780bc8c5f018c98b462d8b7a427422d82b70b7a427422d85d10db2070c84e81cd0c5a28442de85d108b61dbc92d462d8b7a427422d85d1039a070c3168a03070e2804509921d25d6224485882df214a07fc1d892430bb64282316c1c3039a42745008a13243a16f42e8845b07a64bac44890b10e6e1ce465386c30cda282c1ca85a909fa149c0a4813905be2274059862380ea008a30fc0630a9518760b780228c3707244f545f982de04d40d045f58ede4aaa02cc6f900b2152a2a7c3630a9d17be0e6820e8bcf07d43b785788bc707d42bc85b32652443c25b876f002e07342e7820e895712ac99841578036003c0ab4579802e179c0fa81df0af116fe34191e289eb0b9c72842ad81ba1d6205ec0bd00450a161f68761185e114407c86cf01d61bdc3ac426d8a020ab2120c68723c1088635f811d069907d611082bb0482005c0fa8285256209b2273c40b25a109b6166826c850b07d411082bb04824ac40fa82210482005c16781bf09ce2cb20fac1f50442005c14282cd17150a160fa801704820a1411082c70db22ef2142c221002e0b3c27a426d859e2de2110c221002e178c11085bf0bde2e34120801704da4bdc1ef8c3b24c20a145df45ef8442005c84e85e3837e2d22136c22104da30822dfc22103ea30da2c5c5e30e8915662d185c309de0f9a147c05f030108862ac828f048216fc00b82210b46101c1ca877317664af42c58879078a2d2c5f08afe84430a3c2df85a3002e1dcc95e82208b7f090414785ef002e09b461185bf25f642745eb8b7907a62f822f7c017084a179e0e585bf837e2cb22acc1bf002d0a3e12080170af2104c2ac81f50b7e2d1c274828f18721a0c1ca88430cd62e2a2dfc1f50af2104c2ac8241002e10e461c83950cd62ff45c545858d06058a2bcc017039613d22acc01709ea07d42ac81bf168d15ce80f883a8ab32ef41208017213a2e2c11f80c708722af461c4521817e444228bd0e7194d13d600b81cd183d137633684db8b364cea006c00d0f750906120826d8396005a0cfc19f10a507a60cf81e8801b067c006424186d209045698017077e136a120c36904822b4c558801704da136e0df8a8e84db4bdc0638aed058e1a145b6823f04d911e667881788443037c34a82210c4510ce2cd86c90e75107e1eb8d4086ff1254324883e86d3071400b43558d0e032c8e24295a1621c9414a919482c70f5c0b1426da13a2a8a120c1f5002e071457441f5839a005a0eac4090ed24b5a00bc01703aa29740e78a77038228340efc76d176a173a0eac1d505be288400b83e106d2075415d876f072a33748fa8c9507de101c5288a7b1466077c393823f14ee070c50692e321fe30ac521809f0cda49320efc01706d20e5464a8a7b0e4e33742038a3307f6075415d802f14860bac99b87dd083d005e53c801714f6077c52e81cf038229dc2128a0c83bf29e400b8a7b06d210e450681c3186629da00bc36908f207d452e81cf14ee139c1b4847903ea29740e78a7725f6290c1e6840303aa0aec00b8a5106c24a8200bca2106d211e40fa8a5d03aa0b9c337840b06fe463410c8017074e4cd41aa815b02e21b8c8718891112e42c43d9933b25f2077c06291910045005e1b4847903ea29740e78a7725f6290c205866f0b4e075415d81b320a6426c537809f0b361b24653843304da21fc00b823d215639620fac47906d2075418a8a6f09ba29dc97d8a43194e21fc85581f514420b5426d41f5833e0da423c831514de137453b92fb1486329c43f90ab0e9e438c31788850f8e222c36483d3229a04840d48183082607943db83df08061c944648b2514a20bac3738801061a09040fa884e89bb11e484e8a210806075415d866f18ed136e9758a3288f328340e08a5d03aa0b7c50681c114ba070c53b91d709c2) (ReplayFast.packedGroup 6 0x73450d41d9896214920b1c1cf07b6021c0e68a3d0da6208453087e710fe42ac9528a6302c602c40ec8145026a296c2ae825780860cf20ecc0b10d8228b420781410b62426c1d481d90046086c52d827104da20642bc421b8aba1dda0ecc05d04360ae415786810be1058e0e686c1145a1f9c43f90ab254a298c20788850f8e1c941e785b10b7a1d0c86591c314b604841d386c90aa215e43fc8c530d0207640b183fb05d6095c18648218da6207e58c90ff026a206e03a80be8eef023419e45bf880616fa37bc16d0ded132e265877680df01bc02d45a9834e16a240cc5570679069616081e282b305640d291d48b5316a42c8849d06910e8616683a090273b942988fd88f8b3c3c29890608f4b052422785288b0b0f1c2c245958eea476a2c2c3610f890f6e2c285950f4a0f6c63f836b0ebb07240e689f487b71e942de844105ee16641ed875d1b591e962c28593218e021c0e6921c8ac7158c2ab8ad28deb1bd45bf475d87124bc20f6c3d703d916160e181c9039e16143d2875d15151e962c2875d0da616160ea85848013088c00445858b0a1d740e781c30b0a16f405087a516620f5c96c8b328b0b1e940e481cd05ee0f6c1c488130b324bc48d989fb05de27a415d858490273b241ed82f70712204c2cc92f11b59204e04387a503860734408ca13255213123d2c5af0eba16f42d784410da7021c52c431f85da1d1c0a3824d834e1b4a06ac31f0f4902b620183fb1599027612680d5093a02b404e46798efa19e2406c6831839202e1268f648b3309ac405880d051a070c0ea81c910222a5497588912162166454987e7070a2a0a408c80b258e20360e681d5039236b417783ab13f636b4975889121621f9c84e89e8901716f43f28d6e9013032479545998b2e166454948038cde17922b9c23f058215cc3f3429da5d6224444a88970fbe1ecc14e47ffa432043a3aec36b1ade3b2452c461b8cde0f5c3ae428181760a02135c26b039e2e5c0e68a2903864b1c582426b8c3620244018c5903861ffc1ed82e321ba0ebc13586211619200e3ff81d50386200c2cb8ec915ea2c541eb92d890133b243f548039006070c7648b1290071ffc1d5828d0fd51ffe0e781c31d922c223f8ca371c7228c23f5c1c3039a280230dc7eb0392186c0e192c715091fae0e481cf15591f961b584408fc70b2c54b47d9819228b23eaccb91455090616082408d9f2a0c3608a928d1b284436089fe8be30aec0b144c594221f9c4ff42779a8a09dc8b84269963a154458d424984923d9209fc501027e48ca08dc3cf07fe09a206bc21908160e0437d87d714d64c0406a80d7023601f603e8022898716e43fc86f90d1a198400a434582ce1ba41a244bf87fe48da1a4c5a906910416172810485f31a1c17c44b3a462177c87e42f98cde08fc8f082f90fb9041617082db020a0aec5d783ff16f60a446128bd90cde08fc17dc2fb08bf0f4c392932e8777103437d8383076705b498442fb8fba117a17cc3d30e4a42c41dd418188920be48b84105820a06040e087d1163d08a62cd929e83030b6c082829117de2d940e08b1f0cde0fd41e682bb17361b3c0fb8ac1028a2fa42cd87391102117a082c18105f60a441708b8f05b62f0c11f836715de0d84604835f057604143668c3c820b0a44170840d0df607045a680b90b6231540a083b31e3605b40b883a70752008c980849d1eca08a4082871f0be2131217dc29103020bec15d83c7052206041fa8417100a1f6c25982db178512ce1488b8f0576117e069824085f3126c2619155097d060615d82e105b606041b382f9010e2a9217cc2db07ea0f1c15d826906ce021c5594269847e19bc392826883030be41fa83c7030e105c403845f030219bc11f829488bf2ee40e387d485f30fd439283c70142117c33781c1162208fc134c26905f209642ed445f87ea0f1c20b88070cde12cc22f82948fab315455947d18b62320a0c0cb87038e06021d9c38306ae0e9c78d42fb838242745a642698e4a4b7c17d915304d1060662a8aa480270a54403400f8026003c0c0406580ca45741d943398022254203fc07f00e6008a0a9c00f02a50a762018727047e1a24069875706720a7213ac11704e91bde178813924c51b3e0e38bd888bf08fc5884291851a021c14843a381a60e8a148c45f15aa4b6c14845db858249222d7c5af0ded093e12790f488cf138c233445fa5b6104c228c08708810ab606986870db64b548f040f9881e1d8422882ad01f20e9c2ed80eb08be009a2edc7610d9e45aa156c5e90d1a0ab21e4c3c90bb51f3e1e68361052a4a023e5c72709f6457c8a447c587ee202a363c2eb06c24d42362c685058a3ff22bed1370db5150e3a181450a860682183c7db0afa1fea122c40d263d07a60408022828f04dc0a3802282470f6439282eb02461b1418386c70eae0d0412281e88f7f16d424347b781921b6a3d4c68301922b123ccc9fb037e2a4a3cbc1bf15291e3e1ec85e48f170f641eb8a828f070f4c1ec8a86840f081c011477b8d0217923bcc23f057a2af23b2c23f057a1b323b1c1c11509176e2ed92c28ebb1a142f2475b858a0b0454e4759847e1b3634486cc8bb71f64216433986724be21c2c1ff070a3d4462685db24851d56336885c8e9b168429340b5816a470a3a2c2d721ad1cee16582cf13d11c765458ad1025a)) (q (ReplayFast.packedGroup 6 0x28da133c26703960302133c0c100ce099c2128a810d0a1d3c44a87df00ea00a451282d10839099e00f821f839629f2033c0c100ce077c00f820f839628d2057cc410d8a13841ad85cc80cf030405783ed20a6104c0e580670eda30ac99f8ecd06b61b12033cb1907da414c39484130346019c3b68c2f1856109413a406787da414c04f83c700ce0b143b68c2b0cda083c51392c30fa61f6c0f1420f985616cc0148673043d02be0608267003e1c9c1f983c703960b149758891113243fc58c878d013e04d48cb820f144601d405742678182007c0e582c514fe104c87f876118564cfc06f80d31ca509061b78a188183099c1ef80c10562073c120828d146d090606082670562073c84e83df058640b406f86890e921a5420082d1158a29545b88c7d048213bc3f08c010fde119a161c2670ee60ac600f8267213a03041588a7d17862b6c5c742b18b6243a409a9111062a1d24296876f0e52068c6178c2b09561aec1a6428d8ee640b43d48ba884fb007c1d08b8684cf07cc060420f906a099a0f9d09d090a0b9c0b1c74901be1a543418e5101921d2434a8a2d0d064b92094c2f515c1030609483df213a10e40b180c117262f1c1ff82bf03e640b41568c0c83e7007c3b98c3c82c7058c0e7c771176a475a0e4ca2714720ab452b4129803e04a40e4909d14c60b0c5d880c705ce073606f86950da9072600f84732232070e00f820f14bd058e00f82b114fd04a66128425185103de2128a628183007c54092f714f9007e0e781c30252058c0e681f3003e36b4060863b04fa0f6a060c1c901ee2a541e98597018203dc54a83d3003e36b42cb85990149030696c8a82803f07242568a8508c236b43c180f7152a10042cb872525d61a1430d88910bca007c33680bb05c60f7444e828306fa08f40608a8883e707340b18316839b07cc1df81c902c642740e686e7025107ce0b1812903e607249638731076e42742b941f3a13a058c0e681290b2e0724556861b1539073607b81c915b1058e094828d0d4a058c36c81cd010e1fac04380f714261cc40b1862d03ea165c2de92eb112242c42a8855714162824224837114060f4c39b87390d8619b468781f30272010a146c0870b7a1a942858a06825307341778357051a28440438128851b0bbc1ab8377051a0e2c4f38e390abe282a1c5c1630c5a005c2a88e3914150dde17783570b7a1144503435786ae0ddc96386a5039227ea1bbc35714c2021c367435786ae0ddc96d838b002e18b438183bf25b60f6c0e4862113da27ac1d689ee87170ddc96d85511c721d721abd2db0d7d0bbe0e680f705de0d5c177808701ee4b6c0e48a9485df03dc5408a1314c60bbc1bbc5f502c50d5e61492c716a1029605d80a4861f0c3c003431f87d21d1213fc3192515093696d89fc840f0f8c1bb824d063e0bb47168747040d03de07b827f0b7a075c22042d181920d5a0f9c249012a4c7207bc1cf0d9607cc07b80158df216e40d1872b09fa44042a2849b093a198400a802b0c8a303c16840f78d9609fc0e480870716157407b41f38d9602e4043827f0da607cc84e81810ac60cf2369c6cb010e09fc0e4838b0aa22b4a367c1c915ad1b2e13f86bf8d4a35ba35ec3a91ec90c4e06483128d4b42740b1468d859e0b2c50f427f8ed22b7413f463b83921b2a13fc27f0ed2453c0b183bf1b5918860b186be8c0f0b641bc8753240909fe13f8393192909fe0e4827f213a181c13f83dd08124abc6d64607a4e609fa0c0c4f1030115ce0b192c70c0e07344f490e50ae50ede0e689ea84ff1da4204827f07be4caa13fc163038609fa1abc0d3146d0c4e0698a2c84eb104413a42f39e36110213fc6cf150904a60e486a4824f1c740938125824a04a4595420186b20bcc1ab8201074e0edc189827e8c1b15c426c427d817609f2230c4ad0d950e2e0e78ad080df01bc0d041ada1621e9c1ec891f035a19b404f889c828f00841c5814708c116a619e866d08ea1ab22ccc66d253d15f62be84668a6b1cac2dc84fd0a6a05bc0b985438b520d2218fc377063d0dd62cd928685870b0c35e4271870209c20f3c3c703cd035e16d80d685af0b5c1ba426b84d62e6a256c2f70b310926059824883df12b40f741078c1a041a09dc683027513163438b1484371da456e4163838607340b185430ed2491c0b1821b062a131471c868d05b228022a1c21b02c638e426283151021131604481c3067a150c398808702c6086c18a81cd098a155c43f81f521560adc9528a128a87058c10d8087062a38e42a14269a1de082210dc269043618840e68a1e8c43058c96382690436070c57e429ba552329a134c1cd0536086c0b1862104d20f6c5208a730c7610e453a85d3879e4b6214dc1630c4210e41ef821b04d20f6c398876f21fe33743ca85d31856027c1f78407057619b40e68a4114ea1fc452783cf0e4e08fc14d4621839a086c13481c3141517c66cb83568a8707340e18a1088d70324235426982c64b1c310854304d20f3c0b182b7051a388c0e18b4525b22d0a2a1c1c30a862cfc2ab80891669150e2ae855101122cda134c16307b6150c13482b703860f5c2cb92d9164509a61ed81c304d1150e1ed85430be11b0687d8b068be3070c5904543851a058a0f3c3f1260900de1c18542801b00dc0f3800d0f2109c620786fb1b79058e0438163039e) (q (ReplayFast.packedGroup 6 0x56c02f80bf04da087402280eb0c52072c107404580521094060876d213a08340d983c50e86027c2d38145043e1b0c38a81a100be02fc2808525043a01148dd852d0962002c136815b0e261c1c0bb81f305d61ba465c81cd0686224c2b68303067a1e1c29b84751d7d07ce0f98a4a843b08741fa80af04460d840e58c7b144d088e0e58a56843f48cc294857f0962172210ecbfb14c62dfc16684e901921b6c3d8879b01f50836014909d0eda03042128101041a08560e5909d01d602341078585067a154c346420f94321864526420d80521094060876d213a04040bb81c9839207cc65c83fd112242c4653926916ed07ce5fe8b6a8393292c7bc864082ef2fe4530808d01921a0c2be833c820305dc5fd8c29183a298c0808ca6838721fc3d586da82ef02bc0e5812994ae29d4513836101ef0fc421a40eb83961b1c52a40c18052006429680f719de414c1d380c081bb2df416680328183324499a40af83962a02014c019015e007c0608019005202be1ef90fa805302bc0e580dd015e00a400f8a5307e20d8417580190b6204a40b38a7f081e427451182cb0cde31ec0bb81870f9e1b0c4028a71047a1eac3dc81450db60d042948527018a082c22684ff01d60ae20b1c6db25060d0206ec0af0052072c00f838300321cc484e8a2301ba1b0c3648a71028a343c294923314d211342bf84ff005a1dd4075824481bb007c337919510fe42ac0b191af14fd02be00f909d16f6297c01487310032096c0e1866f03922fdc057887f194e461460d86c3028a343c8f58529182615fc27f873f089a13b4075877f0e1e037468d84af061d07260148019003e1cc452f825b02c70eec1c186fb043a02fc2d8934304e1040643f80af8f561eda014c01f00521d24057825b14f902be01480af0202072c094c01f0d8e294a080c01921fe03de8c6881a815f007c6128029003e00641928b7b080616cc3948a5f0e9214b40d182cd0b76032489c83230cda125c58c92bb0bee16448bf84588053007c00c8029043e006400f8285039629fa014c01f184a0a146134019803203dc97d8029145204041ef831525ee2e645cf84fb015e2e745d98405172a059c37480c925f209d4562410181ee4bec00c80291452072c5cb40af83be03da014c0f725f6006421280af07be2ecc3b984050d2a037c0148419039100a607b80af25620aec1ef8bb3080a41c404f8029084a4bec00c8bd109821b6c3d68835213a49c45b440af820202bc0e581f2820302bc07b92fb003228f40698779213a285a057c0f7084a4bec00c8bdd01ee109400c92fb03962922014c0f7084a4bec00c802907be2ecc20281cf17e60dbc5e74029841a03dc21285a725f6006405783e90ad600a484d821507d2169c0d187290eda34ac6158253025102be107820d01ee4bec00c82150b4e1db4615866d090a0b9c057816280530e0c2d392fb005205c403083590dfe040410ac1cb17b504063b68100841f083407b842525f600640e58bdc841b03dc97d801903be291a0e4c36f147503de00c80f71d9209aa004d0c70af60e3c0a183e503460bb4716842f042a18e400440f7803203dc0e484391d92007c5228bcd17e2031c98741cd9ef21cda07bc019070607241ef8703087247d420285f301ee050c1768e2d0c72088c98040f7803e0c545f88be917de166c30d80f683930064764801f018303045ec40f7a13a2d92060c01f03962912033cca714e1006606081cb0182104c00c81c92252121421280671472161407b8a2a8393007c033820f0181019e00c8067018207348948413090a072c21283f501ee07243b2824081ef0514677838301ed07360e5801f058a44a43a18a23013e046c33783c8803303040e58067039a006451c829b1461006610681cd0182006453a909d0eca287a00cc067194e21fc85580c107ea104c00c8485030e4bac08d8a26803300a400c801b0aa6095a106c01f039a019c5388a3507d629fa0e6c01f0182019c2128a71146a007c21283f507a61c94653887f0f560e5c06984bf0db6056c529909d081a1bec2f88a2281ef1bdc13181a08183073407b80c104ce083213ac7ad0f5e11b43c384d30a6d099e92e92f7062a019c1e9877304ce09d45f08b5884eb329c43f855321560cf487186e3220d099e5dd852b0aa62eda106c1cd018210940f98bb0839b03dc0608067018e07341ef831520e2453497b809f02424ac4243877305760d6c81680df213a0ffc106826717120ab460242678d92166c1338b730d0e1b6c2be87ad05d620c43f683d309f61b242cd851508860c32133c23f2301073607b80c1084a42741738485018e073207bc0c100ce03dc51683df062a4bdc5188a39194e1dcc43f902d21561f5207bc0c100ce0f4c1ff80f707be41c497b809f25621dcc15d902d213a0724218824081ef03040f980f68183007c03380c1175e0c5421c839517722f14653887f215632e48718ba70dc610141d980750a41030600f80c100ce09d418a912904cd09d600f80c1018e019c1e9909d04ea10e41ca827d194e21fc3d590ab0db60a349758c0a851b10142f982bb051909f600f827d18690a3600f83ff0e4a21fc44587ab21561f6c0dd815b073a200411f92eb172109d600f826786aa2dea060c01f00ce0f4c52f8a35062a10e45388a7f0d92166c8b992ea80cf030403382670396) (ReplayFast.packedGroup 6 0x1b1413343c385820b2c10e439da5960d0a18ad06f0d4e419a04cc0990785098e18a8a8304c6021c4ff426384c60e743b981cb15f10e761ce8af9079e072c4ff43cfa522098a1cec3cf073a2c0a1e7c2630a562bec2d18683254a22543c491d7221213cc57f846b13fd0e766198262862b098c0e38af90ee6071456e89fe85871da414dcb3b04b508a63b485ee83e70a6c20f82c283bf06fc13141dd84520c9207fc1d5020900b616c82df05ca00b407f83b30bde1da40f983ad17fa0e7207fc02d05ca0b641d980478ede17ba016c02d05ca0b640238a37037e07145898ab500321efc0fa404785b20b943b883e1005a47d45ab8047037e071407f81cf162903fe3b885a5221203fc341880915562b1455840ff8ee2169488483e103be14ac3608b0f16161a0c064857c808f1dc42d291090fe2005c2958553145d00b601682df05b2011c57a82e5037e2852023c2d905ca0b7c01692f716ba111406f86950d061dcc740402d8ee619bc17282df05b20aec18a80df005a41c497b8695008e39fc74084b71cea1a7c11b8e78808f0f5c33784c117fa110a016c0df0cde1cc42d1802d03ba10247ae85b70d0212cc07f80471cfe199c27c80c90cde1c945188a010b36247c42184cb10fd00b60168a39037e2c52016c3d70cde110c21883910a560f3c276802d086a35ca221c229146110e62cd85e4862b1dcc17282d905760c52218c1c508610c561eb866f0726436c2db85cf09c210e43618735086a28e40e28431037e0c5458a4439805a342c1e78a2e886b21fc44390ab10ca1acc328923f21c510ce19d858123d110c655b880923a110be2ef9102879f00cc5db41b3886206cc12090ff013e16cc1db82e305d60fec2178271079e4ca41c9866d192a176c393820c885f06cc988824083670edc1fd82e307be1c941e9842f048a42740d98271064a10d43378432886b0bac43f87fb047e43ec1d9442f876e057c1fd842f041a47f444b87b3097e10c61df83b2885f1da417183b706c6057c0c182b702f60e4c77b41d1a13a074220ed09d0ba1106606983a087ef070412c43ed85ea0fae0e0838a87b70fd41eac3cd25290d763378266821b04343f441958922010492740ef832a03ba18cc3350d6a0d74376800110ee0c648da401f803e4c2a082c01f02090a4600f82908793007c99c40ef803e03ba1dec01f08ad0eee00f8aa4876f007c52943b3803e28d21d6c01f16b50e8600f8ab2873b007c5e1438b803e2d321bbc01f14bd0d6600f856486af007c2b4434d803e2c9a1a4c01f17990d0e00f8bf6864b007c5384323803e2b9218ec01f18350c5e00f8b46861f007c60f430d803e2b5217ac01f18490bbe00f8b6485c7007c52242d1803e2b02161c01f17d10ac600f8bd88537007c5f741e5803e079214ac01f15d10a3600f8ac8850b007c578427d803e2a4213ac01f15dd09c600f8a2284d7007c5c74267803e2dea131c01f1601097600f8b2e84b7007c5a74259803e2c7a12bc01f1681094e00f8a0e848b007c4fc4241803e29f2111c01f1621087600f8bae842b007c613420f803e30f2106c01f14fd07ce00f8bc483c7007c5c841d9803e07245308c25038a06fc56b8b31039b169c863804a83930724610808b182a156c0438ad68393007c3028c2483871cb4397802682ef0e9440e40cb8db2039416f808d0196037c0bb41af803e21820bbc0e50cc9032e072909d011a0cf427680750db2058c16382df23ba05dc0658e4a82ef02343044163803e4d2a0a2c1670f561ee40b1412987ea19bc165823f03c60a543ee40fb80d201ea075c5a30bd903762248d450e7a148a060c0dd0032178c02c85b50b4e47b42708425103e012c84e80c102020a1c2b392ff0251037600c85e300b2109440f804b148e2a041fb85b503c20d84143856714a9016600f804b103e29f400c85e3020229c42cd909d14462914165866f2676222c3c681e714a602342b3404b8032178c84e81cb0096040402c85b5084a0a1c2b380eb01ba2ddc5be85170de9037600c85e3020201642da82870ace16c48f684e1084a42740e5804b01d603745fe83cf183a2fec3648ca7059a03241fd82eb10fe221444387ab0f8e1e6c0dd815b072e06840908375061a096407d40dd879e30a406e8bf90e4e100c16692a501920bac44888950eae1e6c12e80fa820305146cd84fd03661d0c1d380b1020206741ea83490e16187a02cc01f213a072c0258c251836166c5bd80190bc6007c61283d704b60b34337835509d2467c18e8bae8097007c00c85e303be2c6428390ff00b22dec0bb81350162309c02182cd009613dc609840309ca032409d847b1cc101661de805882ef2c6409a90ff00ba02fa0b9c5b1017e008c35e91c2820305143a185f9034205cc05f4067803e2d945c78187170d011600f8a4500ce29f200ccec9003100a60a181ae8033006401492c9008a00a484e81df16ce109407581cb148e292450b80c10cde138c9528683147e22442f290b10b36465452086c31a7103ae51e8bdd16be2ff45ed40c1948e292497f8a16808b00a400c92c90052109406080451d9a173c2bf909d176a05dc0758215020105de2d3814503b21d0a075c0eb03922fe43d48a6081d72fec5318b7f183a30a433780c9038610ca022c0c1005210942d3876d213a08340a28743013e087c36187150342))))) (q (q (q (ReplayFast.packedGroup 6 0x9d2009c11b0025019e0a181b3002a0b4400983ba802b0fd415b83b9082e201c85882910286019c17781f3002a0fca033c2910286004c0e98067002a098a0ebd2d5097d06be0e383ba828707b415b814303ae00240d7845a83af07b404382b70fc9050e0f682b70286075c22042a7890e0e820ebc1ed056e050c1b585fe82870adc0f6814303ad07b63b3936082cf158419e41378bce15e493681f480ef13f4330920702de150a021c0090b4614b400c81ed067a0a1c106852b0afe16043b68043052e10cc224915b22e2148c09c81490e263a3c41f80770c3a10ba021c0090032168c95e829d03da0cf429592a511261e1c448876d0d0613ec02182030dd22b140b3853709aa1f2c236859d1421010e00c800903da0cf4295876d0b464af414e92a5112242c428482a7071e1a0c1768043140e29843fe82a314361b0c6634043801208340e08a11079a166c2f287370cda19bc361861104c602cc1f18043026e11da153c2970c8207045088ca714050a5e50581c114b507b6004801909c611542d192bd053a1a0c9528893112a1e1c3c4846709b206e42b785710aa614dc37186e903da080e1018a4a83db034c06284e30d0600240f681c11416280414b819b05d205fc1318803142107b6062800914b61f64174819b0fae298450d82bb03d90a7650981c114c509c62f78008848b2a343a742418a6214bc7734217a0ee3c242a585330af2118c0fa420d89e213bc00442079dc614cc7f141e19e0614cc83541dd8b361e7428a41178b6a0d9a056c1bf0d06131204cc0ad01321a0c83891d709de0cf405c81dd259622543c4846b0f7e178a056c0990d0641c48eb84b710ba13840ee83fd213a02e41ef89e913f60f5c337829d21f227ac15d840723c9027e33789fa8133026497b9071017213a44fe409983ba0cb497b80ad213a2aa483880b913fa169c1ef914d0346027c394885d0ee2118c5da92b7022e178c0bd82cd0192059c1568ee51c522adc1538098813f427497b8aa915e619bc83883d7077e02e44fe82cd013e49ec55b41dda5ee077410b8acc83bb0774341907101720f7c3b991f513de100c06484e9059a474487c87551595077684e8217153507460a181af99ee072c159417d8eb61f8a036c64d00da16d488f4163a37a071c0de8a0682a31a0c3438a3882571db41484029852200a2092c76d254a145c0e441238e2e4834323406b8306049202cc17d23150146146836105a10116035807a805300a42ff83ab0ba100a600492e308b606b41c38163192a2b6c0d74009801217fc014804502460b741034009808a00a409183e5080a0dcc63f842700b20c94028820d07560024120859b0c3610741384029808a00a409581d506ed04ae0958207038e0912095c045025609147648122825700a415b81c706ed01460ea8044805308340288241008a048c014838918fe0c942cd80590c364274138405989360112014c20d00b207440228029024501661bb83b700a209041388059048a048c022820704e219bc1e6815103b9014602281230b66014486385fe80b30ddc1b283fd03c1014609183ab008b01141bb812300b217fa009c66f00250116091812b07be0b8c90291f50e0600b43b48241041a0f4c02292eb0b0e224404f8835213a09c433792c2808b048c09583df240a1c0c01680510089081e0918019002d058e01691b302c505360a68206854316dc3b582a085ff15dc2e342f9837a2cb2174c76d0dae16ac9a98299895e173a129c1c11421090e3468a5a83bf04140168c7f08b106ce0e583b3038e021c1d041ad81ca077c06585d0825706cc09140cb810e42740658123824604ac3b4845a8257116c09185d104a60e542049247084e4bcc64a82bb005a0f74171824107fe034c138859f05f1048e10685d104a6116c1ca83a30482167c1ec81230cd64b64138412384a6174422d83a304820f642cf8395041a100c1d983d125d61a142f288911126225433690b10fe61f7c15186c30532090c17483b705fe0b8c16f81ad024204ac0d0815b02450bfe16f89a085d3094c2e8820d08b60e8c120933307a10a6612090b105461b0c34283d90b3e0e54393875705d2331c171804505d60bfc3d283b7035a101437b82bb16da0a64062820b263218721e8c3b30b3e186c13843a3841a100c39385af0f2a3374381931109560b8c15d8407076e09c400f83d105d608fc1d144ab805a1e5224dc3b3005a46ca1dcc3cd07ae099a1bcc0bb219d0b760a1817507710ace1bb85b10a150abe3b982ae80fb0274038807c855f0b748e642699c623cf2127c2af049e0aca01fc2690c0e00fa134c37916dd00fe1bc82190936205c20382dd084619ac1d492d10e1a08ec01f826889370df424d449d951a4a9224dc40b25e20e9c6de44978c664a3a0c2c1851d55049e52d81d3141504960938125162d0c6631b831886cf4a242e5434986ca0d9c1a4442d85620bd418e854f06850fce33781d3044609641b3801387e608fc009842c879f1dd400f8695079d124617090e0890f071c10e40eb89e603aa154c577055111ee94c81da82ab055480d446188c22b4a239c52f0a623c52230c1c1151d116610e84578382088a222c59f0bc9110e2eb91ec886b168c901927c842f0f7c10b44318dba4d021e1c3c304ce0b141d6441f85ea0e2c0e98274879f3ff41e183ad03c6) (ReplayFast.packedGroup 6 0x7040e5824d15290b1e14282c715520bbc55b82f315e61dc434a84eb05820bb47fe82e513f90bce1778ab701a60ffc1638aa9050a02641848a9485df0a1417682af13f90b1e1428099152a0b1c17281bf13f90b1e1778695058e0a1427985cf0ee60a12163cab701a613ac4fe80df058e3942177c32b05090bb614280990f2d0b7684e813284d70bbc46182ec84d30e9491c42578eda0f845ab90b9170a47fc34a802d01be20243438e80842f01441a183630561083e39d89f1059a2a720ebc7c50a6614bc7804123824639bc8c38e6882470ab43138e66822b045472f88c31cd1045602486271cc503ee2fd857881eb03d470480491c0903d631388c31c0503be0d09341239e1d32055d0ef249d01ce05580cb057601cc1668407072212d40d640198032178a055c50b00973b24025408981ca06fc191407f8c4e01248264073858e0b341d6405581de001c107805519c203d46ef80fb00e6022407e8e2f0016048c0cb818d03263cd47658e89022a01fc055809703ae44ba091c0bb01720c6c1dd829104fa09d41eb84d10b3e0054401828481f703d46ef80ef000e03ec747884c81f703ec10b820e81eb03ec0778007041e03d4091821780120c6c00b41238116083a07dc0ef0a5a002c003820f02463ce424580fa8247083c29785311e863b2c091865f23b1048e107808d0a6247c476540ef841e124c244848f1e7a3ce479b81231e6a03bc74482570a5e14c410b8f4323b23b2a12bc20f09263cf42478f3709123ce4315917b041e048c79a88592282065c16e42178a5a14c410b4123841e13bc10784f10245085e4398eca8247002410785ef09263cf42478f370c06122479c822b1e46048c3878f42841f083c79c86271e7a3d1410b87191e69085e1078f390c4e3cf47a2870d1e8608b479183350e82083c79c86271e7a012479b8f450e1a3d0c29781950a121f348a0819706b1083e90f820f000e0bf47a0863f1e7a230c79b84af0d363cfa107c301055a3cdc3778f3c81f703ec13441e385fe009200ec01d067e48ea0ebc3470621041e11f86850e9e2244858883508021c9c1eb861b08be146441d87570e6a166c01886b7020d05560eb81a48217042c298815483bf0bcc10b41d58876119423c414d8b4e006488485e2820b102c0a640ff820a0b8415d80a101fe00b4148826b047e0754366820e81ff0a44050810501fe3b241f640ff85220284082827501fe0dac148841e81ff0a4405092c7037a0e2a050c2e101fe19bc05082e504cd03fe050837305c2095c14c81df0b361ce443f90ab06ae099c97580ff03c50d5e1b9825705c20a640ef859b06ce1ce2050c25705c20d24337837308260b8412b829903be166c39c887f06ae02821b9c37304ae070416d822286e700b416d821c84af0dac08241df820a0b940ef831d06d6095a0efc2e5020a0a4463f81df07d607221b3c87f06af1f6c0d241df85760b8416d82e5020a31fc0ef80a10882022434380d309021e121a4c1c104c50a661ec83d704c5095e0e0825680870a641008357147a0f4c004834914b616d400b85b714c615d42bf8683254a224444a90b10f12010c503909d143619bc39c87350ade1b0c29184490bf6120a021c0090b6a005c0de8042853300241a48a5b0aea15fc36b876d0b560a64291436589de45c21abc34914b615fc6358a070692296c61f81bd13e10d2600485b5002e14241a48043808627c21a4c0090b6a005c2aa8a5a867b4424192c5770bae428c0124297837e0a5a191c29703962caa18fcf6700923d62026c5b505520134221430788f6092a179c5310a5e3c7a177cfd100923f6a176c6271f990b8e805804920310b762348356856f11fc19e42b38ab60cf2156c47d06790a7e32a833c8503194c19e41e188e60782091c475024509a67268268849713cc21a422185e617fa035c06b0e3906b60d6850a8183104c060405380a6125a0e6c0e50399012e072804a840b0b8414040b7816e0c7a0a3c01b028d08060e48a6083db14ec11041958c2a0652017c02f0051074e1f887ce82370b0408d41538036054a0bac43b23a500560f680148287072c00440158286005400482b702ea06ce02585fe82eb0adc22d8015856e005422840f7861a06f412e4015828600540d982b702ea074c043829103e61f440e3805105a20eec19180f7051901461a4805083e710b418641d38ff21a2c2dc86f918aa481c33090bd098506ce06b801482eb0a4415b806785ea071c0438274802b0a4415b806705ea0fac84e801480cf00540a181050b721be40e9875f00ce0fa405b8c83049615dc1024067828606cc0ba806707ea115c16281c104b20a7c12b41d3828600540d9817500ce0adc08280bb02ee19b43e8817f03a60b1422c41d387b60d841fb417f8b36167c12b417582860414148801502fe05d403381c1213a0d320d9c53502fd05d637c840d0d2205d41c185d90ace08042e0417f856e005484e844080cf005415b8087061a06f412e83e905e5005615b8015043a099c11f83ff02860ac414882f5078619bc17d4015810e06bc04381b302860fd415e823f03a6019c196866f0f9e0b441a4801480cf021c03381c70519019e1fa8143052206cc04381d30e4a08fc15e86f9081a1a441c080670cde05fc3e9887f0a3220ec8ca8031038e3df20bfc68102fe0c1a0e9c291038e)) (q (ReplayFast.packedGroup 6 0x2a4a065c73105c20704131866f0195031e06d808705ca0b840838a9d005e031a083c08701b6070417082630cde00bc54940db810e0b9417080ff01b600bc0e081c9153a0b6c2cf8aad0c3603ae953811a81b700bc065c08705b62a14170826305762a4c08380d6818f19bc0e4409ba28e1c342a24085814a412a037c1bd038e2caa023c291001100a6014825d028600a412e81c7010e09f2016c181090100a601482e5001217bc3b4825b00520b9400482bb005a088c93081ac8053011c10d8028808f0024114802980520d7c215825b005a088c3b7838b25d6224485590b1008e096485283af010a032c2e88cc7070a1b740bf4047808e0d34016822307f20d8c1cc827d0196098a014c25b008e0d34016822300de0bac12c802907160e2485292eb076242ac04d808506f2002204dc8970f6622543ef839f07f2031c0d682bf1b4a06ea037c06f04b200b4111809b01961e540e9409b80de096412d8047069a00b4111827d0ba2026c148838b07a64bac04cc72707f2224444988970eae1fcc3d9834105264be2037c06f075e096c023834d005a088c1fc802907160e2421592eb112642ac3f98085019609f404d8341041607fc6638713047502161d283af04c60a64075406f80de429412c406f80de1744148838b04fa011c04c834c80df00b411180cb21ba098c12c839108460f840ae402d805a04a412d402d81b6011c1a6842104b20bac042806f11161c941fd8801047a21fc144802d080e1da400a842b062e0d7c0a2412981b60214954806e81b702141e9829905560962042c289005a101c13c838a80df011c1a6872500de098c065914f04fa0aac3b4825904b602142e8406f8cde1cd439c86c30ada05fc144802d0a3a1c94144802d008e0d3412c80db00120274037825b08ba026413e406f8012011c1a682eb0826021413e81e5072a1e943da806f0d2e056c05e831719721ba41a28893196a24e206dc66f058617ba023c0470252036c111803f0b1d036e09481c5001203fc06d817503a70574131417587ba002407f920482bb08fc160838b0cde0ffc17d412984fa021c1c580cb04c619bc14c80090bde04a41118607053504a600480cb06aa098a075c66f0fa621fc28c8de30e69036e8488258814b230c024906480a3014410b830c8137057c1a6409988821c941e981bd010a086c12d408587f6057c1b182eb01fe47f424e88911126031406987570fe6088c11e8341080e19da032c4ef089209b424a8063010a02fc01191710136202a009c0db00ca0294009809901ae19bc12a878b0d062cec22289e681b7004c052809904ae1e62052c06500260264150811b0d061d3c448889521621f7c0d280a5055e2a143fe8ab4814b095c009406580260194150811b0d0613cc17280990b461d3c44890b1014a2a3c55184d7055e02ec57587ff123e19b492f40a58026095c00980650542046c341874f112242c427982e50b46029406d82af0176043c3ff83390136497c075853f2531036e5538aa1234a329c54c40a580260194150811b0d060b941578695014a2a5c1b7908b1535029627980bb021e1ffc04d80eb06ca1c442fd848120b90196009809900ca1dcc09e406593d206fc131401380260a34023827500ca0eec0528009258e09f496780d6814b09d41dd866f07ae2cec06b401381ae01941dd804704ea004c44a8865014a0e8401f80090cde1a0c1668d30814b22448588adb00124b1c3fe827c8143028401683550011004e97583a100260572023c291008e0022032c065262209d2032c3dd052a04a420e82e500ca48141464065a58e09f41ec80bb05ca0a141ee8cb9112242c448f866d014a0a0c0bb83a1047a1a248fd90a505a1004e03280130529019606d817509ae07d417284f3055e01920bac09903a60b94150817b0236101401f842902e9074e12b81f482eb2a8c5758ab1151e167c30d40db81b61dcc0094065817601940874013802605d4004815b0192127406b417582b60b94278817b007e01941d081550e660eea06dc01302b605ec20280db0bde002410682e5223600fc148827d00ca0e8420c8275097e394c73a87ad0d524d8a06dc0db002705d42fd8e3d0902056c0bd81d3007e019400984f30ed61a54275905c8027120400984191ccd074e0ba85fb1c7a120433c877309ee10dc00441758bf605ec71e848102b6104c8318013013213cc33c813d0e0a39b40ea81751c1e0ef475d401389ee004c01f8419093905f63ad817d155904f6094811b05ba453c34a880901be1a0c74041298e92035a07cc4a10a3d035e08d8c330027046c09483bb01ae04f41d083ff052203fc13a80130ed2102488d827d08320c22009c29104ea0e8418682bd01f2004c16840f983820dac13e40d7827a093418681c104fa0dac1dd82cb01f209d433780ff081e005414a82d103a6035c14641d387ea0bac1b081d303ce08f40a28804849b086c09ec009045200240e5830c8253046c98d830d038209f41f4822082370b1c56c828502362aa409e90df025104f6163811b05ba2aa2094c1c11529046e1268af3058e2b641fa82850b4619bc0e082cb152a04a4573859b07aa072c1af89fd09e60dac78d81f71586055c31a83a702362adc8f68dd718e904a61638ad9049a2bcc0e08a95039627f405c836b21962b0c09e812900fa2ada126c2c715b2) (q (ReplayFast.packedGroup 6 0x22c00480b501ca032c279802d1eee003403e829f05021a9c350800901ca032c27985a3005a0284038905b20ba418c93c80d70256198c254869521de43c489a842f20c20a2406680bb0dd21b947d4810f033e031424c85be801b002405a8f770026039406584f3001a19b404e807120b208e41199011000e081420a82611539027600480e5019613cc016807d9fb201c62fd80a0801b00240168079016a3ddc00980e5019613cc05085fb20b2416c006809d10b61a1c82e400d801202d47bb84f30196039405085fb20b200142d1802d001a10fc02084bd032a129c15b810f1046031436888250a02137c2c886830b6e046a006c00901ca02d405085fb1eee032c2799035001a03f4125400d8012032c2798e670466001c038807d0472033c06881b9022240440068f011bae3ad2072c00909e6168c8f6800909e600b405c81f7007a043c96390df019600dc942824b03b61c4404592991026053c0be40d38b3a1e3a05ac605001102860098460813b1d8c556407b8ee60022033d2bd0011014600485830af6172c2c683c10b121562023c1c502a100fe8a3924a80573abc0c48efa8053018c03d401f83c21aac0eb4009816a00fc0c1844101a600a40338051003e011c004802b077e0722015c02b077e019a039c06300be1aba015c03f030608841d4801f001207dc1b58067013a0ee402880a1005a011c419802b00e610b418e801509ce166c3bd8214816f17ec7ed40a180a2007c023800900524b1c1ae8200805300a40de803e80cf019c028803f016a08740508015061e05840aa40b5816a00fa033c051007e060c00f800904ce4b1c2384051838e00fe00f8009005a011c0288067061a02dc01f83bb0596035c3a48594807f034c01f40b7807e02dc069c01f0fa2002205bc01f008e019c13a8051061a0eec165866f01ae1d2400f8009005a011c3ba90ef21fa3fe2028c03f003e4b1c004403f803e002404380510052007c023800904ea035c2cf8441080a00fc1be83a10c3612441dd4051816e019c06b80130e92014205bc0670052035c14680d3016e0eea069c01f008e4b3c13a40b7803e011c13a859f07b2035c2cc801f001202ec00a8051005a05dc1c98490816b007c00492c702fd02c617881688143007c004802d008e0f3a04cc329192206da039c30d03ca0c3a028c05100cf007c043800880a3019c1868073042a0d0c1e4801f001200b422080b1093a224c06280d30fe60a9c04c805105620bac1a0820b04d2088204cc01f06d60022033c067079a026400f8009058a0b2c05082a70162224485881af088202dc33681e681330264033801f001200b405080e51f96014405888990f1a03dc05a801f001200b418680731dd20644038912f1d4103de00f800907360ee41ec81ff00521b3416b82a681cb007c0238774816b0f2400f8009082e1f9402840a1842a071c142409986be0f240338099061a046c1e68417213e02c204cc38d04560d7c1e4801f001200b402381c70686085407b82b103e601cc0d682eb0162225c04c87b3054e06ec062826900e202d2039c15f0685019e00f804700ce002200fc5ef038a04d400f8073038a007c06480e501420a148e8841d07750286114813480e71dbc13a401f803e06fc014401f80e604d42f780e501421da41ca84b5080e037c0648695003e394209ac0e5036502c68d7839c814302840728222814302848888141105602c409a862281430b7c0e781c504ea02841dd42238ee605320e7c76f01ca073c13841cd94b6071418e8ad101130734044421b8a0a0092060d2fb0181085e785853320f5074634190748367002428581d1036508360698a0103821f620d9c1b30011081e20a901c83cf1ce42c98c8283cb155418e41d1801207442ff41198a3604620ead1af0d061ac20e9c1d50e1e074a0eacfc30a623b820e9c241040d06b61e383d305e902d62d691cb016905fe0de8028814b0c2c7bb4085814a0214313903882eb3f5c0248fe482bb3f840248fd2828b00e42234143837e2c22094d1bb227e131a00ec6370039049619f8174820f0a5c19140ff8b8a0f9a063ce7303723c3201bc037258e02e4016929109e6043c06285a719062de496d81c90cde0dac5eb8f1b078a10946118403024a48f460c8143090100de2d38c83020e0dec0a185a7190610940838c7f06f600dc98181c701fd00de61d8b8d17da11bc1b080c7006e301a083c0b903ee00f4045830681ff035c551848125fd031e0e38aea805b04a40ae817f05ca00b407f80c7184503fe0ae82e502fe0aec1708b790eb20b6c5d6402d82fe057401682e5030200b40e380ff020e169c95e817f02ba0b9460c815d05ca05fc611868305c22de40728201028a0f5c21c4181838e0be20bfc60501fd05d6375863704fe21da0aec02d01160aca0a2c0ff0cda02e40ed414381720602094c1c70059041e07f876d25ce43fa075c46f04c5036e24092b2818f123407f402d810e03fc06392a7023600b427980b90c2219b415d92b30197022c240402d81fe031c17284f325b6173c05c8611010e19b4953811b06d60b8415d8abb08061a0c09290f9005a2b42063c08701fe03ac04382e501962a2c06d81c90b3e0b8454e80c70ba62aea06dc087019603fc27990c902360b941708a9d254a22543ef81a505b62ab2065c0cb010e03fc27981c1258a) (ReplayFast.packedGroup 6 0x159c0408135010e44fc06a804d047e068400e84af01fe0484762804b0202000c27c8195249e1c7c87790a300f203ac078c0c114b60764364866f03b903ae001804b213a286c5128a1f144e100c02b818681ab0e5c03a800101060234040813500fa05f406680ff09fa07b4013c19521821c7a00ec135010e037c1448075227e02041cb80150002020c04681830482013411f81a1095e03fc762800509fa05640ca924f05ee1c7c87790a3004e089c00e8079862a1a8434e9064804f01e41408027202a3c148bc8fac80f33eac833901323123c0a013c2810d36405c7d791791e0d00767ef8fdb0d363f72000c015007e01e407580010013072c0df8b32800303ac03c800100ea02341268009007e00540f9813500fa001401383970ace020408b90a32412487c38f85eb0bbe1bc407886e102ca008c12d85391b72068404b80d5003a0fbc11d82bb118604ea08bc0eb00f2000403a808d049a002401f8005004e13840438107022e152c0cc850f04f1045e341808d0dc6438c44a878909be03b446190ec81d701e40008075011a0934004803f002a07cc09a807d000a009c27085670102021c07581250de60a7408b81390dfa18f409482490c3a02f410d4139826a1bcc03e83970e3e152c0b7861d01be04a48688616822f023413a8415022d049609a808700ea023401f801503e601f40028027072e13842b380812146482490f871f0bd6177c07886e102520594011861d04b609d429c81a1003a08ec15d81170382284a08bc8c303a903ae043807900ea02341268009007e00540f9807d000a009c1cb856701020424851921f0e3e03c42f585df02521b840b2861d04ea07040758a1281e304d403e84a30cae008c0d3825b0a0614e421781a10c2e4344078825c80f30934004803f002a07cc03e8397011a159c03a8081010e42742fc8173017e031409481b50cda10bc1e2921f00f2042613f901280f3000c02584e100ae07645258a63093a0cc491e4057a13a03041b08a188007012c764909d0006285a000c075011a002401f81f300fa001401383970102021c000909d1d92012c2fc8173017e008c09480910b16185c4c5842f243e400c7aa8e03207a09a41e583050007030451e400180ea0234004813500fa001401380cd072e02040c180790342000c02b90a3241200740004057a06e152c7e686a70d420214254903a803b04d438f826f06420562001c135019a089c11780010e0e428c81e9003206e3be47cf8f55060a0422000c005026a14b42a5826f0972487c0ac862505ee000477d8fa3209a00748034001853e0004804900d1f323bac02b86830249000600180011d9e007479340039f4a415477e868722f100060008335066e3b72000c36d0fee1fd43de87a103fa0004001926502d63b7203cc075011a093400481f3026a001401383970102060c0cc80bd04b6140c29d85390e3e40fc80190371d5a045c113822f1f3e01e47aa41179d5a40dc8018fcd082a1a9c3508f5f010a40ec7aa84b70c2e1a3c2ee4079866a144a01fc07b0175009e09a84fd224604e42a1401d80ae4992004ce93007e007411b815f047208cc0468567010e009c0d6807903320ca408b80091482190c52d41178a1a0a0a03cc54b004a1c342bb8168807f007411b815f047202340438e931f86009c0d682e30a1a041c004909d0485009e3848713022d007600e87090e263a4c08b401d803a3a4c81e401d804e02ec11b866d00f208b411c8233049a023403a81350a5a1c3401f80ff003a3a4c142401d8a5a400c7cc900d0a721ad400e8eea804f197432d822d047208cc126808d00ea020405d80271d26400a05dc07d02d1009e0e181350a5a02ec386803f0cae008c0d380ff0a06009c12882fd050b3d547cf8319207d0a0e2878eb884ff230c801426984d240dc305906884d3180c300903c84cf09a4156826684d309a48c38301206d09a6134904284fb230c836427984f201244618eb684f33abc3138eac84eb08045318a0714964b3c50d42718c4e400a136c627209d09a6024905884cf189c461903484bb104406a425b80fa069c86a425989fa448a12bc49d05390956288850d0c263ac475183191d19093603e817c81130224156862720b90226833918720f9002604480088437086c00440c181820022052c0a50011092e6e9800881ff03fc0044037806e0022120c325001105360a68008847f0cf4004423da6b600220f1c1e300110196032800883bf077c0044025804a0022114c3650011088e97a800881df03bc004406d80da0022110c31b0011087e2188008809b01340044117822e002210ec2e9001108561a58008841710cc0044205849600220fbc2a9001107ce2a0800883cf087c00441e58ab200220edc87b0011073e20d800883930a1c00441bd867600220ddc1db001104be0978008836f0b2400440e181c200220d9c35b001106be2958008835b4d54004419f88c600220c8c4bb001105fe9a2800882fb47b4004417786f600220b4d10900110586969800882bf4ac40044155a3de00220a7d1e9001105068eb8008826b16d4004412b8b420022087c5b7001103f6279800881ef13bc00440e58eda0022068c7670011033e2e78008819b172c00440cb8b92002205dc5c5001102862e18008813b1694004407d8b460022038c1b91de100b634180d6801b)))) (q (q (ReplayFast.packedGroup 6 0x230c040405b804a021c026800309c21b8c0688019007e15e40c1802d001217ec8718893112a1e1c3c484d909be15c40dc8536809b00940c1804d0e1a001c133404d807e021c026805b0af10096046807d019a043c05b86e3015e033c7bb84e1007e026c2bc814d001200442fd80bd004a1e8c7f2874b070622541038789008603b426f40bd815e026c7bb803f0af217ec11b83970e46068476280d2816f026c01f80af1eee15e42fd8216815f00040b484530a8d02b603e80ca807f02340af80bd016e0b64043815f01ba00fc7bb80af0032032407086270d2a02b473b40e18d2a02b473540dd85b2037a05ec23702bd02e608a80e701e902be05780b780fa088a057c08702be02bc16c8150815f057c16c80af0d2a01ec01f8087002e06bc06f84c11eee02f2057c03f0d2a01ec0438017035e3ddc0574085826a0964227807680f302340a5812b001a0dc422780850172034403d838f187e38ec36e8c67043e45940d080cb045e07fc257832703ce04fc27c85e71c7a1b8c0ad805f09c2008c7b280c500f203bc27386810bf60d4c26f4079801a121405b86950c4e44b47ee407780f201da05cc12b187e0332042c2331c7500de01b85e280df035411081af03921604037807d01ee15fc06e81bd089204bc087818d1dde02147708277085e1c4c41f40858d561a8c77887931de501be06a8221039206bc07b80e100de01ec042406f831a03540e481af01ee03840878555038e01ec03780e501721f4440682050376393c77940e1838e07140a0804281ab060c00682b302ce01f406a813500ae033403d8193031a3a1401e8cc31c4e03240e38a5a81ab00342bc85e7026e3ddc21580cf095e08dc03f40b38166034e13e90408167012413640a59e06230c77c408984b200343f4823c80eb13840674007819e07dc006807d02fa02942f380070496065438992330fd2016e24081d6800f00340ed80cf00f601f40be802d0bce010405280d3089a022434a828901aa006400485fb0902416414083972022016c3838ec520c23ad43748513000e08941178fa91fb248bc109405b872e404403a807d019630fc0ed80cf0d2a0a240be81f724661c7c82f819900b61e8c2548f0124be086474780b31f5208248bc830500150356067800d0bce330c047812300be17ec24081b91e01034e067800d00f6076c92790ef011200b60088019005902d606491c51539011e07e8027213a0b9c24280df1ca63ff40238808815f17ec0e8400d81fa033c05a8087001a0acc01b807b015d02f62fd8e6a815f0acc0c0409b81fa033a048c09b0122424c3508ff881374234048c0910d361a9c7fe4091a11e1a747f84085806e0602041c43b231501fe03f81088103020429785311df902060f58ef880e301c450081c1145901c6167814280af04d4095867c804f058c0994025802217ec83a40118d060022001c00108a604d403e81c9000613f433f823d01c2001403c4003817601ec05d80270ace0004229808703e60044012854b0d5e13e438681a1024201c484e804b000601fc02b8a1b0092020203fc0eb0092401a038c0110002114c05d86af004e152c012804d002a07cc043870d0dc6138408380090d06438c44a88650b52438c44884f909c2114c6dc8e8f022a1354038846d03b101c6229808500fe1054353807080ff189c8764011849a04d404380830176005400486830902041c0ce81f3004e00042298091002201fc38686710cda026c05780da80ff021c0418107033a0664013800100fe03c2057c683013610548d780eb1119026e0ec80d3140d00460418087002a00240ad80af0176020c09a808701220054004819d00be066400080330cda36e404d801101e10026004829c80ff009c05d8083026a021c0838091033a06640ad800108a61bcc00a81f3000a159c00882bb01aa01fc338871f0c2e09cc867407f8002114c09a86f30dfa01e431e8f5a802305bc02f800108a6001413581e9033200040c1801100f2089c117811700fd02460ce805f0332056c00a81f3000a159c0008453010e14b40c1803b237602f403c824901221c4c03f80f101aa09ac1178227022d035620a80d4822f189c0248453063e3abc7d1830310d103c607586751d4d03ae229907f04e1024638f822d046e08cc04880d505960d2206ac275001202be076849c812309540ae408382de017c0cc80bf219501561458b16804f0e5c03e813502fa128400286570082188c0008567087e01040ca9299249e3b44860807d02fa12c42508005007e009c313800108a601e401284f903420484371807d026a17f404381f3002a43bc02a8159213a012c0018081143e286c50c8a2500ae0dd2040c003009603c202ac091000201f40be84e1010e060c17b8ec91b0e3d9406f828900aa409c8448f7f1e26384c318808122f2097c7db82271fdd01560418f4d1f023b54318869d22f201541138f2c8107138404182610cde076487680ae810707e43dd8697196a020470a8deb0d3a089c6fa40818796002407990ec80f304d405e853b04b5009e0208026803b01ec0664001826a01f4066807b000201d40418081032a0e5c00e8078810305540b084fd0942079203cc001011a159c03a8081026a021c9278ed100fa177c0be84b10942001432b80230c3a202c17390a6803b0e5c00a81f300ea0004041843f011a) (ReplayFast.packedGroup 6 0x1c82003c00d014204d42bc802500161c3400d8007001d006e00680a100161c34072810f026a00b416e802b004e007c08d837f00ca19a401189e925fe27ea005c00d00160094013801f0142039409a857903ae1204011865f00c9002e0068025021e039409a82dd004e007c050817b0cf200d487790fd0d32002c058801a8017003409a857f0e0e020c02f910d001500d610c840b026a0ae41d48c911d2d009600680e5021e04d401682dd0056007c012817b0cf245a402281f08057003402180b515ad0096087811b235e22543c4802500560034229810f026a00b401380a101ca1604062877d00d2137c05f9171004500ae006810f026a00b4013801f01420394015865f00ca008c063402b826a00a2011c00d021e046c09a802d05ba13a44f489f11aca27d44fd859b1005007e006810f0236037c34a8683101210f40238e508017003422580e5021e046c09a815b02f605e433c8dd707020bc400d8351069e1c1c06c800b0d2a1a0c404843d065e13d2005c00d01ee043c08d81350336093c117800b013219a44f489f113da27d44fd849d08de4bfc3648303099e3ae200dc13502f6006c2059320803700340ad810f02361a0c4048244802b00341894001802a033c0068001005600541cb8393003615e41338041011e017c11a835f0e1e007c0e9401b801a00040158015072e099c020808f00be01cc0f14015805600041cb82350726005401d800d072e0e4c00a82b30af2015c11582310056000402084af0962330c047924f009e017c0398034802b0034000802b072e08c411a8393071a08ac00a835f00360104257803d011e0244107805f0e2a01cc0e980868037003400d826b026a1bcc327843d041e18f41524015801a0054011801b04d60224107909d00ee012413c4015801a0054159857900ae00ec02080aa80770034159857900ae059c13581cd001a015c34682cf213a00ea00ac00d0e92005404280d6804700340288027004604d405080208093192c167806a808f00343a88026807b12bc33d402b9eee00ac126403b801a049c4fa402b87260e5c0158039801a009a015c063005500de56b866f153900ae05d8005026a0e5c011909d071a1c3c38a802b01ca0e0489d842f006e152428280bf1b7100de09a81a300fa14e407f84a523f22112015c07d026a13f40e7866104b6040c1da4001872e1c640008719017500061c0817b00010036045800c8027000424480ce80030004009807d019a02cc012c1351eed00060008025005608e40c5818480573a4c0068013009a08dc11c802a804b016c012800d047208dc01e80cf0c5e004c015c42b00550096006805b047200f46618001031606e472e4013801a033c0128012806b17f4000818f01aa08d401a8e17211a39e47c18ff10126099407483ca806b189c1408e0f1f623dc483981fb0d361eec83a8697153e1782009c0411986023c16a84af00fa12c4066810f026a04dc0098027004206d411b83a5075227340d9804680270acc0094031807e004a000c0011e2e00c47498f0a806301d478880f701fa00c401f800301f500c60008f1700ea3c4407b80fd046e08cc1168ee91db23b7c0248eff096201046ee8cc3015238aa000c0751e2203dc07e88c30c4e3bfc785871100020b52015c13d041e05d2011c1a3096206d486583e501f207ba010c00d0af2006c0118191096212bc159800d0af204f40068020804700342bc801b095e12c4159813d004e00342bc801b18fe1cfc010c5fb20e617ec7b88e0f04ca27a40e58a9c803700c415d826701fa006c00785790bce07d401f801307c24ab402c82790312029431380490055003e00d803104ce03f41598279001e00d40188267004203b40798039022a025407a402180620e5c03f841504ce03f401f8019009a05b402f82bb140e06ac07a803b0046025404b8115188a0832007c2b3003600c413380fd006a00fc00c8397009a01fc20a828f001e008408e9123020e00e450380370356051c06180f4807303f407690af022900de503812d147900d600982dd041d006e018826701fa016c92c801b006a0acc01b85e703ea054c36f82b4806b016c07e8013041e10f4868909d244d00c613380fd04d6026c2bc823500fe00d402d9259021a013c030805d045e045415984cd00fa00c40f0831f014e012430780391b0602947d581450666203c7be869720d2132402982110d721894833828902321a4c0d98666814f40dc2988efa8063016c07e925900ba0454030801b021a08d403f88c30c4e0a046b58ef91eaa3e7c26483330f921f343c0915706da0bdc182922702ae40f40d4851b015e03d404980310172029a057c4a503ca034a01ac26704d6026c01a827901fa15e426685fb206e08bc18f860f0f221f0c40a8144806b02bc13582791186189c01a822f1ea900d6313826701fa026c2bc84cd22fa0c0c01a85130f820cb43cf81310222044c14780a4815f09ac11a819700fd026e135803f046a01fc0cb8012810f15e40cf81f4810b0acc2bc401d80fa007203bc2b524b1016e0cc804c80ab02140a4813500ed0136046804d08a600047bb404d810e01340018019007e15e401284e101a20e5c02d86510e261c340ef810b0012020402a8079099a041a02ac23300aa0c142ea4081882a075202dc3970342021c001803f0af2016c0f0871f1d8a)) (q (ReplayFast.packedGroup 5 0x340078413004a289c004800d001e03040114025801a003c209909d0539007e00381c9003d008e0e3811a803f003c0e0800d002e005400f8019099a282a00fc00d099a27d200ac1c7001d00462fd91af0d0622543c484de801f001c03e80cd000e0034005800f002e03940e4800500220acc4f84011801a0044005802314c61a0c100800f00320134503815b02e205b4952859f07b2127444885e5018a0054858866f0546286c36181050c3a1e94320400f80fa007c00680110016008c0078a63004a1a0c270856703e6080495288950fbe00e484e8a1b0e020f5c33781a5108e43e451680c505761f5a012c0070159008e0db80118016004200fc0f702f90046006801114c6007603e80668023001c0068749003a427400f803f0392292c008874f112622543c38789042a01340ad800303ea1ba4010c4810bf6183429b401fa13a00340058026803b001c006807d0016072406580cd1436138407292a50d060764448889507ae19bc858878910ca1ab439c856f0c4e136200dc0db01ad004e01f804a801f003420183f514c5002e00e8007800e01ec09a8031001606bc159400b801a04d400383690061001e003801b001e0034003800b026a0064087820d0025006e0068135000e006408780088017003409a80070032043c00480070016003e064800f0939002e0068135000e0064087800b0027095c007c15b0099002e00680070372031409a8019008646bc44890b1038215e40058263001e280c0098a0b011a087424092ff04a5004e0068043026a001c00c8579194e094c07281af0999003e0068079005e041c129866f09b5002e00682d3048e066c5028629140601e401781ff2142041c26e8252800f001c005801b026a15d42bf8711001e148c38a80128037006c005800700da04d42c085750afe3ddc3888489107e148c44185e90dae08a4105827b22aa09dc11d401b9d26001a007c135003d002e00580070072018c071400b801a009c006800f1d2e0ea41d2857503621924005800700da04d47bb8e930052122474780cf05720b9c24f400f8016001c09a8157223e17ac2ef86e101ca30ac87f84b7019d002e0038135007205fc0058157223e448489e85df0bd2196438d80a30142153434c400b800e15d42bf8e9703620e9c005811f00c602fa005c007026a05ec8b485c11c79001e00580f7001a001c09a8579019e006c387800f03ae007e1c0817a8037001c0cb8135001e01bc64891c0801f00340e384e90085002e0068007026a0212003c00d026a15e4087811b000e009c16e81af019e2ed42fd80010902002c01680210056407432880808017000409a853d1eea) (q (ReplayFast.packedGroup 3 0x1c04e80e50199000600e800d002a003c2098027000e000c0a7800d002a008c001800f082608748d7889510ca1e244498787112242c4341800509020004129804d02b6015400b85fb0022008426c80c50dc61ba42b78e5b0d861c7c32881d521320aec03887d70405005600180150032427400d4019801a040400c401b800e00340078413041e27a40e4801b02ee027a001c00d001e007c0118015004a000c4fa89ed235e224485881f3194e27ea012c0150046007c0068025001e104c00182dc804b001c006800f00fa032c270802513d207047648262804b003401280c125fe00bc4fd4025801a4bfc01782528047) (ReplayFast.packedGroup 1 0x4006800b0006004c002801d00110016001804d02b61a0c12280c90001000e00081c5001a000c00580d705ba0034000820f006600040e580368007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h64 h68 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7687 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),Z4754,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1568 29),Z5670,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6991 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 (R u68 Z181 68) 84),Z3874,Z7810,(R u84 (R u68 Z181 68) 84)⟩,⟨Z1144,Z4903,Z1144,Z1144⟩,⟨Z1845,Z6148,Z1845,Z1845⟩,⟨Z2787,(R Z7169 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u68 Z385 68),Z4098,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1319,Z5097,Z1319,Z1319⟩,⟨(R u109 Z2116 109),(R Z6400 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),Z7362,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4442,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5467,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2319 109),Z6572,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,Z7553,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7707,(R u65 Z28 65)⟩,⟨Z988,Z4807,Z988,Z988⟩,⟨Z1650,Z5741,Z1650,Z1650⟩,⟨(R u113 Z2558 113),Z7041,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z3975,Z255,Z255⟩,⟨Z1177,Z4959,Z1177,Z1177⟩,⟨(R u102 Z1951 102),Z6200,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u56 Z2847 56),(R Z7237 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,⟨Z1353,Z5125,Z1353,Z1353⟩,⟨Z2182,Z6436,Z2182,Z2182⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7396 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4516,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1481 29),Z5521,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2356 109),Z6616,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3422,Z7589,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7740 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1051 29),Z4831,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1733 u38 38),Z6046,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2605 113),Z7093,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4011,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u56 Z1205 56),Z4986,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z1972 102),Z6252,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2942,Z7283,Z2942,Z2942⟩⟩,⟨⟨Z496,Z4187,Z496,Z496⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨Z2234,Z6474,Z2234,Z2234⟩,⟨Z3206,Z7508,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4567,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1498 93),Z5576,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6682,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3493,Z7633,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,Z7774,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨(R Z1813 u103 103),(R Z6100 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2682 49),Z7129,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4051,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u84 Z1239 84),Z5019,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨Z2997,Z7332,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z519 15),Z4366,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z5436,Z1414,Z1414⟩,⟨(R u44 Z2257 44),Z6520,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3291 124),Z7529,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4707,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1530 93),Z5611,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z6949,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3542,Z7657,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3617,Z7693,(R u1 Z11 1)⟩,⟨Z934,Z4758,Z934,Z934⟩,⟨(R u93 Z1583 93),Z5700,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z7003,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u68 Z185 68),Z3878,Z7833,(R u68 Z185 68)⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨(R u68 Z1851 68),Z6164,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u39 Z2807 39),Z7203,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u68 Z392 68),Z4104,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨(R u124 Z3080 124),Z7367,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4451,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1452 124),Z5493,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z7560 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7723,(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z4813,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1656 u80 80),Z5752,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),Z7060,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3980,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1184,Z4965,Z1184,Z1184⟩,⟨(R u102 Z1957 102),Z6216,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2856 56),Z7243,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z475,Z4148,Z475,Z475⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R Z2186 u108 108),(R Z6448 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7492,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,Z4530,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5530,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6626 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,(R Z7747 u64 64),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),Z4837,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1749 102),Z6054,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2615 113),Z7107,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4025,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1215,Z4997,Z1215,Z1215⟩,⟨(R u102 Z1976 102),Z6260,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨Z1394,Z5181,Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z6482,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4587,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6696,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3500,Z7641,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,Z7784,(R u65 Z127 65)⟩,⟨Z1117,Z4863,Z1117,Z1117⟩,⟨Z1818,Z6116,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z7139,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,Z4066,Z356,Z356⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6364,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3018,(R Z7342 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z532,Z4378,Z532,Z532⟩,⟨(R Z1434 u20 20),Z5442,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6532 u64 64),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3297 124),Z7534,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4736,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5633,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6958 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3547,Z7662,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7697,(R u65 Z20 65)⟩,⟨(R Z957 u20 20),Z4766,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1604 u79 79),Z5711,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3882,Z7844,Z194⟩,⟨Z1158,Z4916,Z1158,Z1158⟩,⟨(R u68 Z1860 68),Z6178,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2835 u120 120),Z7207,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨(R u44 Z2152 44),Z6416,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3087 124),(R Z7376 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4470,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u84 Z1456 84),Z5502,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2328 109),Z6596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,Z7569,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z4819,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5782,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z7084,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3996,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1196,Z4973,Z1196,Z1196⟩,⟨(R u102 Z1963 102),(R Z6232 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7255,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z483,Z4166,Z483,Z483⟩,⟨Z1366,Z5146,Z1366,Z1366⟩,⟨(R u44 Z2198 44),Z6454,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3158,Z7497,Z3158,Z3158⟩⟩,⟨⟨(R Z719 u80 80),Z4535,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5541,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6660,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3464,(R Z7604 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,Z7760,(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z4843,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1762,Z6068,Z1762,Z1762⟩,⟨Z2628,Z7114,Z2628,Z2628⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4031,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z1222 u20 20),Z5005,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z1987 39),Z6276,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2975 124),Z7311,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z504,Z4332,Z504,Z504⟩,⟨Z1406,Z5192,Z1406,Z1406⟩,⟨(R u44 Z2243 44),(R Z6492 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3237 u47 47),Z7520,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z788 16),Z4667,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1506 29),Z5597,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6712 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3854,Z7789,(R u84 (R u68 Z173 68) 84)⟩,⟨Z1125,Z4884,Z1125,Z1125⟩,⟨(R u44 Z1823 44),Z6124,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u102 Z2768 102),Z7147,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z363,Z4078,Z363,Z363⟩,⟨(R u93 Z1292 93),Z5050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2069 102),Z6372,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3026 124),Z7347,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z546,Z4403,Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z5452,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2306 45),Z6540,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,(R Z7538 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4740,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5646,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6973,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7677 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7702,(R u65 Z24 65)⟩,⟨(R u84 Z967 84),Z4801,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1637,Z5732,Z1637,Z1637⟩,⟨(R u113 Z2554 113),Z7029,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,Z4953,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6186,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2839 u103 103),(R Z7214 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z5117,Z1345,Z1345⟩,⟨Z2171,Z6428,Z2171,Z2171⟩,⟨(R u124 Z3096 124),Z7388,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z593 68),Z4506,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1469 29),Z5514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z6608,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,Z7578,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3725,Z7736,(R u1 Z45 1)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z4825,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z7089,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4006,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨(R u102 Z1967 102),Z6246,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2921 113),Z7262,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4172,Z489,Z489⟩,⟨Z1374,Z5152,Z1374,Z1374⟩,⟨Z2230,Z6462,Z2230,Z2230⟩,⟨(R Z3182 u64 64),Z7503,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4550,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1494 93),Z5567,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6674,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3472,Z7625,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3797,Z7770,(R u1 Z103 1)⟩,⟨Z1101,Z4849,Z1101,Z1101⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u124 Z2662 124),Z7122,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z347 u79 79),Z4044,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 Z1232 84),Z5011,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6288,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z2985 124),(R Z7319 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z510,Z4350,Z510,Z510⟩,⟨Z1410,Z5424,Z1410,Z1410⟩,⟨(R u44 Z2249 44),Z6502,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3259,Z7525,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z792 16),Z4691,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1510 29),Z5603,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2494 49),(R Z6900 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3531,Z7652,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3861,(R Z7795 u64 64),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1138,Z4892,Z1138,Z1138⟩,⟨Z1830,Z6136,Z1830,Z1830⟩,⟨Z2778,(R Z7162 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z373 16),Z4083,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨(R u124 Z3031 124),Z7353,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4419,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u84 Z1444 84),Z5458,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),Z6556,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z7543,Z3318,Z3318⟩⟩,⟨⟨(R Z905 u20 20),Z4746,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1564 29),Z5661,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z6981 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,(R Z7681 u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7688,(R u1 Z5 1)⟩,⟨(R u84 Z922 84),Z4755,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5671,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),Z6992,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u68 Z182 68),Z3875,(R Z7811 u64 64),(R u68 Z182 68)⟩,⟨Z1145,Z4906,Z1145,Z1145⟩,⟨Z1847,Z6150,Z1847,Z1847⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7171 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u68 Z386 68),Z4099,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1321,Z5101,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6402,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,Z7364,Z3044,Z3044⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u124 Z1449 124),Z5468,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z7556 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3652,Z7708,(R u65 Z29 65)⟩,⟨(R u84 Z1016 84),Z4808,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1653 u80 80),Z5742,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,Z7054,Z2574,Z2574⟩⟩,⟨⟨Z261,Z3976,Z261,Z261⟩,⟨Z1180,Z4960,Z1180,Z1180⟩,⟨(R u102 Z1953 102),Z6204,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u56 Z2850 56),Z7238,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,⟨Z1354,Z5126,Z1354,Z1354⟩,⟨(R Z2183 u108 108),Z6440,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7489,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4526,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5522,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6618,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3427,Z7591,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,Z7742,(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),Z4832,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1735 u38 38),Z6048,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),(R Z7094 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,Z4012,Z294,Z294⟩,⟨Z1209,Z4990,Z1209,Z1209⟩,⟨(R u102 Z1973 102),Z6254,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2946,Z7284,Z2946,Z2946⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1383,Z5176,Z1383,Z1383⟩,⟨Z2235,Z6476,Z2235,Z2235⟩,⟨Z3207,Z7510,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4571,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1499 93),Z5579,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2469,Z6684,Z2469,Z2469⟩,⟨Z3495,Z7634,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R Z7775 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨(R Z1814 u103 103),Z6106,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),Z7131,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4052,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1241,Z5020,Z1241,Z1241⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6356,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2999,Z7334,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4367,Z522,Z522⟩,⟨Z1416,Z5437,Z1416,Z1416⟩,⟨(R u44 Z2260 44),Z6524,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3293,(R Z7530 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z797 16),Z4730,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1531 93),Z5612,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6950,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3543,Z7658,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7694,(R u1 Z12 1)⟩,⟨Z936,Z4761,Z936,Z936⟩,⟨(R u93 Z1590 93),Z5701,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z7004,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 (R u68 Z186 68) 84),Z3879,Z7835,(R u84 (R u68 Z186 68) 84)⟩,⟨Z1149,Z4910,Z1149,Z1149⟩,⟨(R u68 Z1854 68),(R Z6166 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2828,Z7204,Z2828,Z2828⟩⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨(R u44 Z2138 44),Z6410,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3082 124),(R Z7369 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4452,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1453 84),Z5494,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R Z7565 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7724,(R u65 Z34 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z4814,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1657 u80 80),Z5773,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7067 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z3990,Z275,Z275⟩,⟨Z1186,Z4967,Z1186,Z1186⟩,⟨(R u102 Z1960 102),Z6220,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 Z2859 56),(R Z7247 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z476,Z4150,Z476,Z476⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R Z2188 u108 108),Z6450,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7493,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4531,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),Z5532,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z6628 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,Z7599,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7754,(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),Z4838,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1750 102),Z6056,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2616 113),Z7110,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4027,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u56 Z1216 56),Z5000,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1981 39),Z6262,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2967 u60 60),Z7308,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨Z1396,Z5182,Z1396,Z1396⟩,⟨(R Z2239 u108 108),Z6484,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7514,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4651,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1503 29),Z5592,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6700 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3501,(R Z7642 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,Z7785,(R u65 Z129 65)⟩,⟨Z1118,Z4866,Z1118,Z1118⟩,⟨Z1819,Z6118,Z1819,Z1819⟩,⟨Z2731,Z7141,Z2731,Z2731⟩⟩,⟨⟨Z357,Z4068,Z357,Z357⟩,⟨(R u29 Z1255 29),Z5045,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),Z6366,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3022 u60 60),Z7343,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z536,Z4380,Z536,Z536⟩,⟨(R (R Z1435 u20 20) u60 60),Z5443,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6534,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3300,Z7535,Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5637,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3563,Z7663,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7699,(R u65 Z21 65)⟩,⟨(R Z958 u20 20),Z4767,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R Z7845 u64 64),(R u1 Z195 1)⟩,⟨Z1160,Z4919,Z1160,Z1160⟩,⟨(R u68 Z1863 68),Z6180,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7209,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4119,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z5113,Z1342,Z1342⟩,⟨Z2156,Z6418,Z2156,Z2156⟩,⟨(R u124 Z3089 124),Z7383,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4474,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5508,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2329,(R Z6598 u64 64),Z2329,Z2329⟩,⟨Z3373,Z7573,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7731 u64 64),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z4820,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z7085,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3998,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1197,Z4974,Z1197,Z1197⟩,⟨(R u102 Z1964 102),Z6240,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7256 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z485,Z4168,Z485,Z485⟩,⟨Z1368,Z5147,Z1368,Z1368⟩,⟨(R u44 Z2199 44),Z6456,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3179 u64 64),(R Z7500 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4536,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6664,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,Z7608,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z7761,(R u1 Z100 1)⟩,⟨Z1091,Z4844,Z1091,Z1091⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u56 Z2634 56),(R Z7117 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4032,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u84 Z1228 84),Z5006,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1989 39),Z6280,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2976 124),Z7312,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z506,Z4344,Z506,Z506⟩,⟨Z1407,Z5418,Z1407,Z1407⟩,⟨(R u44 Z2244 44),Z6496,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3242,(R Z7521 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 Z789 16),Z4671,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1507 29),Z5598,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6887,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3527,Z7649,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3855,(R Z7790 u64 64),(R u68 Z174 68)⟩,⟨Z1128,Z4887,Z1128,Z1128⟩,⟨Z1824,Z6128,Z1824,Z1824⟩,⟨Z2769,Z7148,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z367 16),Z4079,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1293 93),Z5056,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z2071 102),Z6378,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3028 124),Z7349,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z547,Z4404,Z547,Z547⟩,⟨Z1440,Z5453,Z1440,Z1440⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6546,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u124 Z3309 124),Z7540,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z883,Z4741,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5652,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6974,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,Z7678,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7703,(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4802,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1641,Z5733,Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R Z7030 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3935,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,Z4954,Z1172,Z1172⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6188,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u56 Z2841 56),Z7217,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨Z2172,Z6430,Z2172,Z2172⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7390,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z594,Z4510,Z594,Z594⟩,⟨(R u29 Z1470 29),Z5516,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),Z6610,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3395,Z7579,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,Z7737,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z1037 84),Z4826,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5862,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z7090,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4007,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1201,Z4980,Z1201,Z1201⟩,⟨(R u102 Z1968 102),Z6247,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2927 113),(R Z7264 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4182,Z491,Z491⟩,⟨Z1375,Z5155,Z1375,Z1375⟩,⟨Z2231,Z6464,Z2231,Z2231⟩,⟨Z3183,Z7504,Z3183,Z3183⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4551,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1495 93),Z5571,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6676,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3488,(R Z7626 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z7771,(R u1 Z104 1)⟩,⟨Z1102,Z4852,Z1102,Z1102⟩,⟨Z1799,Z6084,Z1799,Z1799⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7123,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4046,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u84 Z1233 84),Z5014,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6292 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2986 124),Z7320,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1411,Z5426,Z1411,Z1411⟩,⟨(R u44 Z2251 44),Z6504,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3260,Z7526,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z793 16),Z4702,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1527 93),Z5606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z6903,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,Z7654,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3866,(R Z7796 u64 64),(R u68 Z178 68)⟩,⟨Z1140,Z4893,Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6138,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u102 Z2779 102),Z7163,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z376 u4 4),Z4094,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨(R u45 Z2084 45),Z6388,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),Z7356,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4422,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1445,Z5459,Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,Z7544,Z3319,Z3319⟩⟩,⟨⟨(R Z906 u20 20),Z4749,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5662,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2521 113),Z6982,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7689,(R u1 Z8 1)⟩,⟨(R u84 Z924 84),Z4756,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),Z5692,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z6995,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 (R u68 Z183 68) 84),Z3876,(R Z7814 u64 64),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨(R u68 Z1848 68),Z6154,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2796 56),Z7177,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z389,Z4102,Z389,Z389⟩,⟨Z1322,Z5102,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6404,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3051,Z7365,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z566 16),Z4447,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1450 84),Z5472,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,Z7558,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R Z7711 u64 64),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z4811,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1654,Z5745,Z1654,Z1654⟩,⟨Z2575,Z7056,Z2575,Z2575⟩⟩,⟨⟨Z268,Z3978,Z268,Z268⟩,⟨Z1181,Z4961,Z1181,Z1181⟩,⟨(R u102 Z1954 102),Z6212,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2852 56),Z7240,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z471,Z4146,Z471,Z471⟩,⟨Z1355,Z5128,Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6442,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7490,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5526,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6622,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3430,Z7595,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,Z7745,(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z4833,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1736,Z6050,Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z7095,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,⟨(R u56 Z1210 56),Z4992,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z1974 102),Z6256,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2953,Z7285,Z2953,Z2953⟩⟩,⟨⟨Z498,Z4316,Z498,Z498⟩,⟨Z1386,Z5177,Z1386,Z1386⟩,⟨(R Z2236 u108 108),Z6478,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3208,(R Z7511 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4572,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨Z2475,(R Z6688 u64 64),Z2475,Z2475⟩,⟨Z3496,Z7638,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,Z7782,(R u65 Z125 65)⟩,⟨Z1114,Z4861,Z1114,Z1114⟩,⟨Z1815,Z6108,Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R Z7136 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,⟨(R u84 Z1244 84),Z5037,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u39 Z2037 39),Z6360,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3011,Z7335,Z3011,Z3011⟩⟩,⟨⟨Z528,Z4370,Z528,Z528⟩,⟨Z1419,Z5438,Z1419,Z1419⟩,⟨(R (R u44 Z2265 44) u60 60),Z6526,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3294,Z7531,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z803 16),Z4731,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1532 93),Z5615,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6951,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,(R Z7659 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7695,(R u1 Z18 1)⟩,⟨Z953,Z4762,Z953,Z953⟩,⟨(R u93 Z1592 93),Z5707,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z7005,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 (R u68 Z187 68) 84),Z3880,(R Z7836 u64 64),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1154,Z4911,Z1154,Z1154⟩,⟨Z1856,(R Z6168 u64 64),Z1856,Z1856⟩,⟨Z2831,Z7205,Z2831,Z2831⟩⟩,⟨⟨(R u68 Z398 68),Z4115,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1332,Z5108,Z1332,Z1332⟩,⟨(R u44 Z2150 44),Z6412,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3083 124),Z7373,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4462,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5497,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7567,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3688,Z7725,Z35⟩,⟨(R u84 (R u68 Z1025 68) 84),Z4815,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1658 u80 80),Z5778,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),Z7082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3992,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1193,Z4968,Z1193,Z1193⟩,⟨(R u102 Z1961 102),Z6224,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7248,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z478,Z4151,Z478,Z478⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2189,Z6451,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7495,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z696 u13 13),Z4532,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1488 93),Z5536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z6654,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3462,Z7600,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7757,(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),Z4839,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1755 102),Z6062,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2617 113),Z7112,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4028,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u56 Z1217 56),Z5001,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1983 39),Z6272,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),Z7309,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z502,Z4328,Z502,Z502⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6486,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7516,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4652,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1504 29),Z5593,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2485 u80 80),Z6704,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3503,Z7643,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z7786 u64 64),(R u65 Z130 65)⟩,⟨Z1119,Z4867,Z1119,Z1119⟩,⟨(R u44 Z1820 44),Z6120,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2734,(R Z7144 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z361 16),Z4070,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1281 93),Z5046,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2049 56),Z6368,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3023 u60 60),Z7344,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z541,Z4382,Z541,Z541⟩,⟨(R (R Z1437 u20 20) u60 60),Z5444,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2298 45),Z6536,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3302 124),Z7536,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5641,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R Z6970 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3564,(R Z7666 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7700,(R u65 Z22 65)⟩,⟨(R Z959 u20 20),Z4799,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1623 16),Z5715,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2551 113),Z7023,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,Z7846,(R u65 Z221 65)⟩,⟨Z1167,Z4920,Z1167,Z1167⟩,⟨(R Z1865 u108 108),Z6182,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7210,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5114,Z1343,Z1343⟩,⟨Z2161,Z6420,Z2161,Z2161⟩,⟨(R u124 Z3091 124),Z7386,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4494,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1458 124),Z5509,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2330 45),(R Z6600 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,Z7733,(R u1 Z43 1)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z4821,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5846,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z7086,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,Z3999,Z284,Z284⟩,⟨Z1198,Z4977,Z1198,Z1198⟩,⟨(R u102 Z1965 102),Z6242,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2895 49),Z7257,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4170,Z486,Z486⟩,⟨Z1369,Z5150,Z1369,Z1369⟩,⟨Z2209,Z6458,Z2209,Z2209⟩,⟨(R Z3180 u64 64),Z7501,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4546,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z5546,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6668,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R Z7611 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7764,(R u1 Z101 1)⟩,⟨Z1095,Z4847,Z1095,Z1095⟩,⟨(R u39 Z1770 39),Z6078,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2640 56),Z7118,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z329,Z4042,Z329,Z329⟩,⟨Z1229,Z5007,Z1229,Z1229⟩,⟨(R u39 Z1990 39),Z6284,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2983 124),Z7314,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z507,Z4346,Z507,Z507⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u44 Z2246 44),Z6498,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3246,Z7522,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z790 16),Z4675,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1508 29),Z5601,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6889,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3528,Z7650,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3856,(R Z7793 u64 64),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1131,Z4888,Z1131,Z1131⟩,⟨(R u44 Z1826 44),Z6130,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u102 Z2770 102),(R Z7151 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u16 Z368 16),Z4080,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1304,Z5088,Z1304,Z1304⟩,⟨Z2074,Z6380,Z2074,Z2074⟩,⟨(R u124 Z3029 124),Z7351,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z548,Z4414,Z548,Z548⟩,⟨(R u84 Z1441 84),Z5454,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3314 u120 120),Z7541,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z901,Z4744,Z901,Z901⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5657,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2517 113),Z6976,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3581,Z7679,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7704 u64 64),(R u65 Z26 65)⟩,⟨Z979,Z4803,Z979,Z979⟩,⟨Z1643,Z5737,Z1643,Z1643⟩,⟨(R u113 Z2556 113),(R Z7035 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3973,Z244,Z244⟩,⟨Z1174,Z4955,Z1174,Z1174⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6192,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u56 Z2844 56),Z7224,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,Z5121,Z1351,Z1351⟩,⟨Z2179,Z6432,Z2179,Z2179⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7391 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u68 Z599 68),Z4514,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1473 29),Z5519,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3413,(R Z7587 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,Z7738,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z7091,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4008,Z290,Z290⟩,⟨Z1203,Z4981,Z1203,Z1203⟩,⟨(R u102 Z1969 102),Z6248,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2928 113),(R Z7271 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4183,Z492,Z492⟩,⟨Z1376,Z5156,Z1376,Z1376⟩,⟨Z2232,Z6470,Z2232,Z2232⟩,⟨Z3195,Z7506,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4552,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1496 93),Z5572,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6678,Z2435,Z2435⟩,⟨Z3489,(R Z7629 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3800,Z7772,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,Z4853,Z1105,Z1105⟩,⟨Z1800,Z6086,Z1800,Z1800⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7127 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4047,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1235,Z5015,Z1235,Z1235⟩,⟨(R (R u39 Z2001 39) u47 47),Z6350,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z2988 124),Z7322,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4352,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1412,Z5430,Z1412,Z1412⟩,⟨(R u44 Z2253 44),Z6512,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3261,Z7527,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z794 16),Z4703,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1528 93),Z5607,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R Z6931 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,Z7655,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3868,Z7804,(R u84 (R u68 Z179 68) 84)⟩,⟨Z1142,Z4896,Z1142,Z1142⟩,⟨(R u44 Z1835 44),Z6140,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u102 Z2780 102),Z7165,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u68 Z380 68),Z4095,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1316,Z5095,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z6392,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3033 124),Z7360,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4426,Z562,Z562⟩,⟨(R u124 Z1446 124),Z5462,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3320,(R Z7545 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z907 u20 20),Z4750,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),Z5665,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6983,Z2522,Z2522⟩,⟨Z3591,(R Z7684 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,Z7691,(R u1 Z9 1)⟩,⟨Z926,Z4757,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5696,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z6996,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u84 (R u68 Z184 68) 84),Z3877,(R Z7816 u64 64),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1147,Z4908,Z1147,Z1147⟩,⟨Z1850,Z6156,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7202,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u68 Z391 68),Z4103,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨Z2133,Z6406,Z2133,Z2133⟩,⟨(R u124 Z3079 124),Z7366,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z568,Z4450,Z568,Z568⟩,⟨Z1451,Z5489,Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,Z7559,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3682,Z7718,(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z4812,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R Z1655 u80 80),Z5746,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z7057,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3979,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R u102 Z1956 102),Z6214,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2853 56),Z7242,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z472,Z4147,Z472,Z472⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨(R Z2185 u108 108),Z6444,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7491,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4528,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R Z7596 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7746,(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z4836,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1737 u38 38),Z6052,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),(R Z7106 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4023,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u56 Z1211 56),Z4996,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u102 Z1975 102),Z6258,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2964,(R Z7291 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨(R Z2237 u108 108),Z6480,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3209,Z7512,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4583,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1501 29),Z5586,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),Z6692,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3498,Z7640,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7783,(R u65 Z126 65)⟩,⟨Z1116,Z4862,Z1116,Z1116⟩,⟨(R Z1817 u103 103),Z6114,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z7137,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4064,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1251 u120 120),Z5041,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6362,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3012,Z7341,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z531 15),Z4374,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,Z5441,Z1425,Z1425⟩,⟨(R (R u44 Z2266 44) u60 60),Z6528,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3296 124),Z7533,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4733,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5616,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6954,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3546,Z7661,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7696 u64 64),(R u65 Z19 65)⟩,⟨Z954,Z4763,Z954,Z954⟩,⟨(R u93 Z1594 93),Z5710,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z7008 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u68 Z189 68),Z3881,(R Z7839 u64 64),(R u68 Z189 68)⟩,⟨Z1155,Z4915,Z1155,Z1155⟩,⟨(R u68 Z1857 68),Z6172,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7206,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4116,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨(R u44 Z2151 44),Z6414,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3085 124),Z7375,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u44 Z575 44),Z4466,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1455 124),Z5501,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z6592,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,Z7568,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7726 u64 64),(R u1 Z40 1)⟩,⟨(R u84 (R u68 Z1027 68) 84),Z4816,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z7083,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨Z1195,Z4969,Z1195,Z1195⟩,⟨(R u102 Z1962 102),Z6228,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7251,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z481,Z4162,Z481,Z481⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u44 Z2197 44),Z6452,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7496,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4534,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z5537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6656,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3463,Z7601,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7758 u64 64),Z88⟩,⟨(R u93 Z1083 93),Z4842,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1756 102),Z6066,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2626,Z7113,Z2626,Z2626⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4030,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u56 Z1221 56),Z5002,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1984 39),Z6274,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2973 124),Z7310,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨Z1405,Z5186,Z1405,Z1405⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨(R (R Z3235 u47 47) u64 64),Z7517,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4655,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1505 29),Z5596,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6708 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3505,Z7644,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3850,Z7787,(R u68 Z172 68)⟩,⟨Z1121,Z4883,Z1121,Z1121⟩,⟨Z1821,Z6122,Z1821,Z1821⟩,⟨(R u56 Z2749 56),Z7146,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u16 Z362 16),Z4074,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1286 93),Z5049,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),Z6370,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z3024 u60 60),Z7345,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨(R (R Z1438 u20 20) u60 60),Z5449,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2299 45),Z6538,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3303 124),Z7537,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5645,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6972,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7701,(R u65 Z23 65)⟩,⟨(R Z960 u20 20),Z4800,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1628 u64 64),Z5716,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R Z7026 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R Z7847 u64 64),(R u65 Z226 65)⟩,⟨Z1169,Z4952,Z1169,Z1169⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R (R Z2838 u103 103) u120 120),Z7213,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨(R u124 Z3093 124),(R Z7387 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4495,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5510,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2332 45),Z6606,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3376,(R Z7577 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,Z7735,(R u1 Z44 1)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z4824,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5855,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z7087,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,⟨Z1199,Z4978,Z1199,Z1199⟩,⟨(R u102 Z1966 102),Z6244,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2902 49),Z7259,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z488,Z4171,Z488,Z488⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨(R Z2215 u47 47),Z6460,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3181 u64 64),Z7502,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z722,Z4547,Z722,Z722⟩,⟨(R u93 Z1493 93),Z5550,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6672 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3470,Z7618,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R Z7767 u64 64),(R u1 Z102 1)⟩,⟨Z1096,Z4848,Z1096,Z1096⟩,⟨(R u39 Z1782 39),Z6080,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7119,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,⟨Z1230,Z5010,Z1230,Z1230⟩,⟨(R u39 Z1996 39),Z6286,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2984 124),Z7318,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z509,Z4348,Z509,Z509⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨(R u44 Z2247 44),Z6500,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3258,Z7523,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z791 16),Z4687,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1509 29),Z5602,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6893,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3530,(R Z7651 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3857,Z7794,(R u68 Z176 68)⟩,⟨Z1137,Z4889,Z1137,Z1137⟩,⟨(R u44 Z1829 44),Z6134,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u102 Z2777 102),Z7159,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z369,Z4082,Z369,Z369⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R (R Z2081 u103 103) u120 120),Z6382,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),(R Z7352 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4418,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1442,Z5457,Z1442,Z1442⟩,⟨(R u109 Z2314 109),Z6550,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z7542,Z3317,Z3317⟩⟩,⟨⟨(R Z904 u20 20),Z4745,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1557 29),Z5658,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6977,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3582,Z7680,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7706,(R u65 Z27 65)⟩,⟨Z982,Z4806,Z982,Z982⟩,⟨Z1647,Z5738,Z1647,Z1647⟩,⟨(R u113 Z2557 113),Z7039,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3974,Z247,Z247⟩,⟨Z1175,Z4956,Z1175,Z1175⟩,⟨(R u109 Z1917 109),Z6196,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2846 56),Z7227,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,⟨Z1352,Z5122,Z1352,Z1352⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7395,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u68 Z605 68),Z4515,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1477 29),Z5520,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6614,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3417,Z7588,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3730,Z7739,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z7092,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4010,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1204,Z4984,Z1204,Z1204⟩,⟨(R u102 Z1971 102),Z6250,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2933 113),Z7281,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4186,Z495,Z495⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨Z2233,Z6472,Z2233,Z2233⟩,⟨Z3205,Z7507,Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4566,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1497 93),Z5575,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6680,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3491,(R Z7631 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,Z7773,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,Z4854,Z1107,Z1107⟩,⟨(R Z1812 u103 103),(R Z6098 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7128,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4050,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u84 Z1238 84),Z5016,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6352,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2991,(R Z7331 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z518 15),Z4362,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u44 Z2255 44),Z6516,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3263,Z7528,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z795 16),Z4706,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1529 93),Z5610,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6947,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,Z7656,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3873,Z7809,(R u68 Z180 68)⟩,⟨Z1143,Z4897,Z1143,Z1143⟩,⟨(R Z1841 u4 4),Z6146,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R Z2782 u120 120),(R Z7166 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z382,Z4096,Z382,Z382⟩,⟨Z1317,Z5096,Z1317,Z1317⟩,⟨(R u109 Z2115 109),Z6396,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3034 124),(R Z7361 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4430,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u84 Z1447 84),Z5463,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2318 109),Z6570,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3324,Z7552,Z3324,Z3324⟩⟩,⟨⟨(R u84 Z920 84),Z4753,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5666,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3594,(R Z7686 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
