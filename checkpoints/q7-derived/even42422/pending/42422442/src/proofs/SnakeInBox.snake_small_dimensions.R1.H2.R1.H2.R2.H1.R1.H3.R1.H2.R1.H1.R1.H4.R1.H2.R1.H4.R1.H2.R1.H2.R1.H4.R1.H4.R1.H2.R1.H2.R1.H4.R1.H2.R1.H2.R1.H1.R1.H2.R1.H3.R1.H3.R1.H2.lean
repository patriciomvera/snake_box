import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 9076734923155465437220) (lf 57349)) (node (lf 57728185999399) (lf 774711497837576208) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 1117002670428192814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943791) (lf 1130533261996294212) (lf 16040943791) (lf 16040943791))) (node (node (lf 9740205152082650513412) (lf 86865915133968) (lf 8707908145663846449220) (lf 9740205152082650513412)) (node (lf 12953444525) (lf 1008922871206674448) (lf 12953444525) (lf 12953444525)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 140204444672243) (lf 7231871349203642138632) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1543675923) (lf 1134999473396146216) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 1117009266424315934) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818512) (lf 85221278679048) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358969569) (lf 882782497342423052) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 14966841503) (lf 1135007169977540662) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 2023655) (lf 137998776336406) (lf 2023655) (lf 2023655)) (node (lf 3260709) (lf 738671708655091732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3260771) (lf 1044926379994841126) (lf 1204363)) (node (lf 1044928033423917192) (lf 900814488306286608) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495254455284170764) (lf 9372080992216517935150) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1908945) (lf 127553751547992) (lf 1908945) (lf 1908945))) (node (node (lf 13624254603) (lf 116553870237712) (lf 1153051260938453072) (lf 13624254603)) (node (lf 12282405043) (lf 7379454321087469649950) (lf 12282405043) (lf 12282405043)) (node (lf 1549287205854937160) (lf 9371954901322555981888) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9372063017957968363734) (lf 1153029265873731592) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14295670933) (lf 1144008871808360492) (lf 14295670933) (lf 14295670933)) (node (lf 516147) (lf 7379481348182792060968) (lf 516147) (lf 516147)) (node (lf 876579) (lf 137998104985612) (lf 876579) (lf 876579)) (node (lf 3227907) (lf 1062926485121859596) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 954873083104755784) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 7822284272944942678060) (lf 175926223028284) (lf 175926223028284)) (node (lf 136904835899561) (lf 90170356072484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 8707908119275567382548) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 8707908129171172032550) (lf 10000343173)) (node (lf 59926403964965) (lf 1144009971319816208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513262256791027728) (lf 9371846808334429126708) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13724936101522781798452) (lf 1071986464089030764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 94567463469188) (lf 774706001822973982) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593337380) (lf 6641611579735509680158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826971) (lf 9371909876321398472788) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 5460875833932270125068) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 1144009973803499566) (lf 14429642899) (lf 14429642899)) (node (lf 2056371) (lf 1116992774420742184) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 1130494775464869902) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 738668410120208398) (lf 3162383) (lf 3162383))) (node (node (lf 6641602578041397330052) (lf 1144030862041055299) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 9298122878036193493036) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389501035) (lf 1130517866820010022) (lf 8389501035) (lf 8389501035)) (node (lf 3473723) (lf 8560226081394077073430) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 130849266401336) (lf 2617434119)) (node (lf 1433647) (lf 1135007169977434128) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 7822320307239519846454) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664330421) (lf 7674476113383164837896) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671480971) (lf 136350381883422) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796951) (lf 8264961087021922041886) (lf 31339772796951) (lf 31339772796951)) (node (lf 6376054815) (lf 698134917183275016) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513899808129212) (lf 7674521151578461880332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10067542152) (lf 136351521988660) (lf 10067542152) (lf 10067542152)) (node (lf 12953559221) (lf 1117009267095404584) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 85222083723284) (lf 16443547813) (lf 16443547813)) (node (lf 3293463) (lf 140747018272782) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120682653817520134) (lf 139654620758083) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852101) (lf 7084369475098456277038) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324271) (lf 127553751547960) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391821) (lf 90165859516452) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 90119) (lf 3473755) (lf 1071946878650351652) (lf 90119)) (node (lf 57727112224777) (lf 864783491727163408) (lf 57727112224777) (lf 57727112224777)) (node (lf 614411) (lf 1117009267498057774) (lf 614411) (lf 614411)) (node (lf 1958125) (lf 1130538759554515012) (lf 1958125) (lf 1958125))) (node (node (lf 13490004103) (lf 95668450738192) (lf 1153055658179723332) (lf 13490004103)) (node (lf 1581231) (lf 1008923970718318608) (lf 1581231) (lf 1581231)) (node (lf 12617996333166656897046) (lf 9298059838636526469184) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204444672215) (lf 8707610875103090622472) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 9298122870339612098590) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 1130531058946473992) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 1062926485121597452) (lf 17249050873) (lf 17249050873))) (node (node (lf 1843393) (lf 954868685058244672) (lf 1843393) (lf 1843393)) (node (lf 12953575583) (lf 7822230229749414133804) (lf 12953575583) (lf 12953575583)) (node (lf 57731139051561) (lf 1130537656955863062) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211559) (lf 9076536755975767752724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1107976775717552166) (lf 1089541)) (node (lf 3154468875) (lf 136350984929296) (lf 3154468875) (lf 3154468875)) (node (lf 1712271) (lf 9297978767246163886132) (lf 1712271) (lf 1712271)) (node (lf 7986896947) (lf 138004682096728) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957195) (lf 123151745048592) (lf 1071986461069115480) (lf 1140957195)) (node (lf 16308953267) (lf 9371702681051725103134) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 8265096218100487585864) (lf 778315) (lf 778315)) (node (lf 9372063017957162926262) (lf 9002947931467330224136) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650327059) (lf 864786796906020910) (lf 30238650327059) (lf 30238650327059)) (node (lf 11585104751533025017898) (lf 7084360464600666636328) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925349) (lf 85221547114508) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9076861010750892507148) (lf 3326211) (lf 3326211))) (node (node (lf 29140078338053) (lf 136352864952392) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581245) (lf 9298023798844391161900) (lf 1581245) (lf 1581245)) (node (lf 136904835670185) (lf 1062939682415673380) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457327) (lf 7231862349700968775702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 936856480001851448) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 954862082686615568) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206729) (lf 8265105214304626065460) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320629) (lf 1108015261108060268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 25839664226315) (lf 810734798842003486) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322573477) (lf 7895990176750040891422) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 1135043459767304276) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 7231763265011608305676) (lf 2089211) (lf 2089211))) (node (node (lf 12282159239) (lf 864790088797028387) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 7822284270745919422504) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 936833944174329870) (lf 7315693637) (lf 7315693637)) (node (lf 3326223) (lf 7231871352502177021966) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357748953220) (lf 9371954890327439704108) (lf 125357748953220) (lf 125357748953220)) (node (lf 7315693613) (lf 1062940781927301158) (lf 7315693613) (lf 7315693613)) (node (lf 3375425) (lf 9076861016248450646038) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 1108015258624950328) (lf 10134610055)) (node (lf 34637770711055) (lf 963875879145439248) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308436063486623764) (lf 9298059833138968330294) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9298276040563618382004) (lf 639585917635510280) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 11745222791) (lf 1144003926154002462) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 7379562407478526738462) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114603743) (lf 1130484879457419272) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 7674584201973245181964) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 19059081228) (lf 1144013269854871604) (lf 19059081228) (lf 19059081228)) (node (lf 16980091061) (lf 9298167911833444024360) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 1044920335634071572) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 1062927584633487374) (lf 3440925) (lf 3440925))) (node (node (lf 100617059360903) (lf 774706000279355408) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 1116992774823395374) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740300070958) (lf 138004682096696) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3244369) (lf 1107975676205924388) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 9003056033251550101540) (lf 77978150488493595035746308)) (node (lf 10920940896786378424328) (lf 1008898681950502928) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7315529803) (lf 1117010367009701934) (lf 7315529803) (lf 7315529803)) (node (lf 1958097) (lf 114357464399952) (lf 1958097) (lf 1958097))) (node (node (lf 900812293645844612) (lf 100066497314832) (lf 1098992666073038928) (lf 900812293645844612)) (node (lf 105564794618024) (lf 136354475016208) (lf 105564794618024) (lf 105564794618024)) (node (lf 14430134423) (lf 9298113881832055013440) (lf 14430134423) (lf 14430134423)) (node (lf 136905775308983) (lf 936823494652919816) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704425491) (lf 900814488306286627) (lf 5704425491) (lf 5704425491)) (node (lf 1405158271937331252) (lf 9371954882630858309662) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 876645) (lf 1130537656016338952) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 8560172032700990390284) (lf 17249050817) (lf 17249050817))) (node (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371756731943835041836) (lf 17114325175) (lf 17114325175)) (node (lf 13282128667113555558440) (lf 1130494776941264932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326247) (lf 8560036929110215540756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 11611234443) (lf 819750793317302288) (lf 11611234443) (lf 11611234443)) (node (lf 1826959) (lf 7896071253637961613364) (lf 1826959) (lf 1826959)) (node (lf 16577880243) (lf 17180876888) (lf 16577880243) (lf 16577880243))) (node (node (lf 139277) (lf 16643547152) (lf 140753863868504) (lf 139277)) (node (lf 31339638579237) (lf 7084324430306089467934) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 1117010368754532424) (lf 1827037) (lf 1827037)) (node (lf 141303956300009) (lf 1098953083654438920) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 47832447049751) (lf 954858789453594670) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 1116991674909098024) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 1062934733606715404) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 6124985643284297842702) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 963886879429279828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 9298059827641410191404) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 1130537657895387172) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 8781388851895389683734) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1071964470836232248) (lf 13221798021)) (node (lf 11611234469) (lf 1135006070465789968) (lf 11611234469) (lf 11611234469)) (node (lf 16309199059) (lf 1135043457619820596) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028069) (lf 1130538762373087342) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 25840603750411) (lf 25840603750411)) (node (lf 846776247694688404) (lf 9371729702649489375262) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980386013) (lf 9371954913417183887446) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 6051198665889813790732) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 118209782145171) (lf 954862087988478004) (lf 118209782145171) (lf 118209782145171)) (node (lf 532541) (lf 9371810772940340330536) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 1130537656418992142) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 8707610878401625505806) (lf 3490065) (lf 3490065))) (node (node (lf 56628003282983) (lf 136354475016259) (lf 56628003282983) (lf 56628003282983)) (node (lf 1892553) (lf 7084360467899201519662) (lf 1892553) (lf 1892553)) (node (lf 15906726061) (lf 1130538757541249062) (lf 15906726061) (lf 15906726061)) (node (lf 3506497) (lf 747687704002871332) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1237127) (lf 94568939282476) (lf 8707800059272789360708) (lf 1237127)) (node (lf 11142328850567594852366) (lf 1144019866924613648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206597) (lf 9371900852629469298742) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260759) (lf 738665109437841416) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 44531361898509) (lf 810740302842593320) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730989123407855654) (lf 1116998271307874334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2089183) (lf 747682759421771784) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 9076536751577721241612) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 954863187500105782) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9372080988917983051816) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 1153049057485979662) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 864777994168942608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 7896071250339426730030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 17180876856) (lf 16040943791) (lf 16040943791)) (node (lf 3539285) (lf 8560172045895129923620) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 9076870031144286797860) (lf 1335429)) (node (lf 15637749927) (lf 783720896249823248) (lf 15637749927) (lf 15637749927)) (node (lf 7315529741) (lf 9298167915131978907694) (lf 7315529741) (lf 7315529741)) (node (lf 2105581) (lf 1062963871671484496) (lf 2105581) (lf 2105581))) (node (node (lf 2885804043) (lf 109955994902544) (lf 9003056057440805912656) (lf 2885804043)) (node (lf 7717953587) (lf 139654620758032) (lf 7717953587) (lf 7717953587)) (node (lf 53332287348821) (lf 9298122889031309770816) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 7674728314962298044424) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12147925139) (lf 136350985904172) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 6641602578033813061672) (lf 516157) (lf 516157)) (node (lf 876647) (lf 1130484879725854732) (lf 876647) (lf 876647)) (node (lf 9482770506747171569856) (lf 8781587004781436207116) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 15638257865) (lf 882795697320525860) (lf 15638257865) (lf 15638257865)) (node (lf 3244331) (lf 8560226080294565445652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 8707800042780114944038) (lf 2483200005)) (node (lf 15771984011) (lf 963865983540641808) (lf 15771984011) (lf 15771984011)) (node (lf 6510223433) (lf 9371810779537410097204) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415221) (lf 1130534363923857512) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 94567463469188) (lf 139648916504592) (lf 9076861061328427384936) (lf 94567463469188)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 1135043458961997896) (lf 1810587) (lf 1810587)) (node (lf 140754200477940) (lf 9003056017858387312648) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10256777044238822162438) (lf 1008901980485607470) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 7379517376979811090472) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 140747891376140) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 6125057700878335901710) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 136353670258772) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778691653) (lf 9298113870836938735660) (lf 6778691653) (lf 6778691653)) (node (lf 16040943819) (lf 91269867438118) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 882787994900561942) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1044949469739221048) (lf 1543577607)) (node (lf 12684992653) (lf 954863182198259728) (lf 12684992653) (lf 12684992653)) (node (lf 1089988771796639890) (lf 8265006136212335362102) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905641205941) (lf 140753998143606) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9961448981879765196810) (lf 954849988058832926) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9002857884217955877012) (lf 1116991674238009374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 1135043460572610656) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 666609716570521612) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237141) (lf 1008905279020367907) (lf 1237141) (lf 1237141)) (node (lf 8389107765) (lf 1117002670025539624) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 1130485979774369812) (lf 16443613413) (lf 16443613413)) (node (lf 3162391) (lf 936826793187803150) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 1144037459110920259) (lf 56628540203047) (lf 56628540203047)) (node (lf 1761415) (lf 8264952088618760306734) (lf 1761415) (lf 1761415)) (node (lf 16980484269) (lf 138001863180344) (lf 16980484269) (lf 16980484269)) (node (lf 3195205) (lf 9076545771971115532324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 116559171977283) (lf 1062957271447437380) (lf 40134926016521)) (node (lf 16040452263) (lf 136352864206864) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 9298167919530025418806) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390070) (lf 8707601867903835865096) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1225023080250851340) (lf 954855490918711336) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802505322663) (lf 1117002669354450974) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018385) (lf 882790748243132424) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249067261) (lf 7674593209172499939340) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671546511) (lf 1008906378532118582) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 7822203208151649861676) (lf 4228309039) (lf 4228309039)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 6125057704176870785044) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 1008893184392282128) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 9371810776238875213870) (lf 13490495625) (lf 13490495625)) (node (lf 2089199) (lf 138001863344196) (lf 2089199) (lf 2089199)) (node (lf 3539287) (lf 8560226089090658467876) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 1153035864822644772) (lf 90117)) (node (lf 57727112241161) (lf 783718697226534928) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9371846805035894243374) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 1130534361507938372) (lf 17114718439) (lf 17114718439))) (node (node (lf 9740205152083120300038) (lf 92369915805712) (lf 9003056050843736145988) (lf 9740205152083120300038)) (node (lf 1433773) (lf 136353669611536) (lf 1433773) (lf 1433773)) (node (lf 48934106587159) (lf 7896107289032050409536) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538391) (lf 7674593206973476683784) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3422724115) (lf 1144006675268616232) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 9298113863140357341214) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556769360) (lf 74775045799944) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304358969537) (lf 936825693676175372) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8191210140077751713934) (lf 1144014371850010678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 9371729710346070769708) (lf 8523341855) (lf 8523341855)) (node (lf 16577781927) (lf 1044920335768289302) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 8560027921910960783380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1062940778772758566) (lf 1335435)) (node (lf 3154485291) (lf 954857684640038928) (lf 3154485291) (lf 3154485291)) (node (lf 1712331) (lf 7084369478396991160372) (lf 1712331) (lf 1712331)) (node (lf 2105553) (lf 138004279394392) (lf 2105553) (lf 2105553))) (node (node (lf 11476787339) (lf 117653515821072) (lf 1153056758496673872) (lf 11476787339)) (node (lf 12148170899) (lf 8264898036627138740254) (lf 12148170899) (lf 12148170899)) (node (lf 1549291054346977352) (lf 1135043458425126976) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9372063017957968363702) (lf 936823495189987336) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 117110136283269) (lf 810743594935025710) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 8264925063722461151272) (lf 516139) (lf 516139)) (node (lf 942147) (lf 1130511268005314572) (lf 942147) (lf 942147)) (node (lf 3260675) (lf 140746884317196) (lf 3260675) (lf 3260675))) (node (node (lf 24741763391493) (lf 954873077803057219) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223028280) (lf 7896071249239915102252) (lf 175926223028280) (lf 175926223028280)) (node (lf 16712016073) (lf 137999715860516) (lf 16712016073) (lf 16712016073)) (node (lf 3506477) (lf 9076861015148939018260) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 9003056034351061729318) (lf 11074084997)) (node (lf 59926403964941) (lf 819754091852234768) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101206729) (lf 8265096207105371308084) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 1130534364192292972) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11543879812) (lf 783715955963707422) (lf 11543879812) (lf 11543879812)) (node (lf 93091568025198314593337364) (lf 6715398556030482104350) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 1117015867118059604) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 6051171644292049518604) (lf 1024123) (lf 1024123))) (node (node (lf 10671546503) (lf 1144009971319988270) (lf 10671546503) (lf 10671546503)) (node (lf 1400987) (lf 9297978760649094119464) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 85221681070094) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 8560027918612425900046) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113757855906) (lf 1008923970718318659) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 9371909854331165917228) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792478765) (lf 137999850078246) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 1062977062656868408) (lf 9597689991)) (node (lf 25841409253391) (lf 1144014369366392848) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 7896107283534492270646) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 8559919828922833928200) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745222795) (lf 136350045593630) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1116992773749653534) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523603999) (lf 1130480481410842632) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 6125057699778824273932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302683) (lf 1135006073083625524) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 8265105207707556298792) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 137998641856532) (lf 15369543845) (lf 15369543845)) (node (lf 3326231) (lf 8560172033800502018062) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120685952352403462) (lf 1144052854756982908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 7379517380278345973806) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291503) (lf 138004279394360) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440973) (lf 1044925280483213348) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 1107975676206186532) (lf 155655)) (node (lf 57728185999369) (lf 900812289282998288) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925323) (lf 9298113871936450363438) (lf 1925323) (lf 1925323)) (node (lf 17248936169) (lf 140750642700356) (lf 17248936169) (lf 17248936169))) (node (node (lf 11342520453) (lf 98959536447504) (lf 1044949469739286608) (lf 11342520453)) (node (lf 1417385) (lf 136353803845648) (lf 1417385) (lf 1417385)) (node (lf 103367511432038939215151126) (lf 9371846814931498893376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672183) (lf 9002758780282980319240) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7748434236364146507923) (lf 810742495423397932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 9371909846634584522782) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248821457) (lf 1062934733338279944) (lf 17248821457) (lf 17248821457)) (node (lf 141304224751841) (lf 140746884055052) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15033958558) (lf 954868679756505152) (lf 15033958558) (lf 15033958558)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059760200) (lf 1130538756467507222) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3227943) (lf 1153011674492731412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3228009) (lf 140748628885542) (lf 872488965)) (node (lf 7181033515) (lf 1135001672419213328) (lf 7181033515) (lf 7181033515)) (node (lf 1958091) (lf 9371765743541136310324) (lf 1958091) (lf 1958091)) (node (lf 16577896691) (lf 134148673929304) (lf 16577896691) (lf 16577896691))) (node (node (lf 106507) (lf 123156241842192) (lf 1099008059235991640) (lf 106507)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 1007711) (lf 1117009269242888264) (lf 1007711) (lf 1007711)) (node (lf 9372058511608756486326) (lf 1153035862943596552) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836371475) (lf 900815587817930787) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 7379508369780556333096) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 137998105247756) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1153051256375050252) (lf 3350935) (lf 3350935))) (node (node (lf 88253503491431971867082756) (lf 136352864206915) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 2105537) (lf 9371810775139363586092) (lf 2105537) (lf 2105537)) (node (lf 9150634525732254580904) (lf 1130533259848810532) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506479) (lf 7674584207470803320854) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221601413) (lf 3277175) (lf 107758045659192) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 963869282075574288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 1117015864970575924) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 1130538762238869612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204103) (lf 819744752982736926) (lf 17043571204103) (lf 17043571204103)) (node (lf 103915996881045) (lf 8264925058224903012382) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 1144050659022061652) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 639588118806249484) (lf 2056435) (lf 2056435))) (node (node (lf 14429642887) (lf 864790095440904244) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8265006128515753967656) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1130531059349127182) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7674593210272011567118) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 1135024762163740739) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 1135043457082949676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8389500973) (lf 1130533259983028262) (lf 8389500973) (lf 8389500973)) (node (lf 3408193) (lf 747687701855387684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 140753326932024) (lf 11208351879)) (node (lf 61026049777679) (lf 1008911876090232848) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308434414017740820) (lf 9371846809433940754486) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298262528114529304756) (lf 8559928836122088685576) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11745353871) (lf 1144001175226966046) (lf 11745353871) (lf 11745353871)) (node (lf 65424633258007) (lf 7822284265248361283614) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827031) (lf 1130485978969063432) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 738667310608580620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 19059408916) (lf 864791194952532022) (lf 19059408916) (lf 19059408916)) (node (lf 16980091053) (lf 9371954888128416448552) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 1130531059751780372) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 1098956382189322254) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 783713199668314128) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 138005084799032) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3375445) (lf 140748494667812) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 9076843009546522525732) (lf 1106053)) (node (lf 11342766245) (lf 136350716461072) (lf 11342766245) (lf 11342766245)) (node (lf 7315480589) (lf 9298122879135705120814) (lf 7315480589) (lf 7315480589)) (node (lf 17248919785) (lf 138002668650576) (lf 17248919785) (lf 17248919785))) (node (node (lf 1138699) (lf 100060054863888) (lf 1107999865461997648) (lf 1138699)) (node (lf 1466419) (lf 1135030259721961488) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 9371900858127027437632) (lf 16577716439) (lf 16577716439)) (node (lf 140204310421719) (lf 74772696727560) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3556941829) (lf 954857689941966892) (lf 3556941829) (lf 3556941829)) (node (lf 1405154423445291048) (lf 1135043456143425566) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 942181) (lf 1130538755527983112) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 1153029266142167052) (lf 17249018081) (lf 17249018081))) (node (node (lf 352291) (lf 1008911876090257472) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 7084369473998944649260) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059530792) (lf 90170355810340) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3457321) (lf 882786895388934164) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1153029267886997542) (lf 1409392645)) (node (lf 15772000427) (lf 864786790262095888) (lf 15772000427) (lf 15772000427)) (node (lf 1958031) (lf 8265006135112823734324) (lf 1958031) (lf 1958031)) (node (lf 9224480056519836713138) (lf 17181925464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 138546786885648) (lf 140753998102616) (lf 3020038157)) (node (lf 31339638579221) (lf 7379472335485979164702) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 1117015866312753224) (lf 1810643) (lf 1810643)) (node (lf 141303956283625) (lf 140746615881736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10256632915856606773254) (lf 963865988708352046) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 9297969753449839362088) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130533258238197772) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 666610813934665742) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 9371846803936382615596) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 140748495478820) (lf 7449960491) (lf 7449960491)) (node (lf 3424567) (lf 9076536757075279380502) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 1107993268392067128) (lf 7231862348606289805445)) (node (lf 11611234445) (lf 1144013269854748688) (lf 11611234445) (lf 11611234445)) (node (lf 14295916691) (lf 9372080995515052818484) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028053) (lf 140754334629998) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603750407) (lf 900809546275553310) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098981675319574692) (lf 7379508364282998194206) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16980353237) (lf 1135043459901522006) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347516) (lf 666609714423037964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100615985488007) (lf 954862082686738484) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 1130538755930636302) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 9076545759876487626766) (lf 3195157) (lf 3195157))) (node (node (lf 30239321546759) (lf 1135030262339436640) (lf 30239321546759) (lf 30239321546759)) (node (lf 15503909065) (lf 7379508373079091216430) (lf 15503909065) (lf 15503909065)) (node (lf 139104127639725) (lf 140748629434406) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 8560036937906308562980) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 95668450910254) (lf 9002947964452679057476) (lf 1368199)) (node (lf 11745452199) (lf 954873077803057168) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 8265105215404137693238) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162455) (lf 7231862342004387381256) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 44531361898505) (lf 819747502097350696) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 9298023791147809767454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826975) (lf 1130494775062216712) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 1153011673955860492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1288063580368977934) (lf 954863182198366262) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592303) (lf 6641611587432091074604) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 1130537656821645332) (lf 7986798631) (lf 7986798631)) (node (lf 3408159) (lf 9076861011850404134926) (lf 3408159) (lf 3408159))) (node (node (lf 8486322021408760414342) (lf 900806791724777488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 8265006131814288850990) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 17181925432) (lf 17114718439) (lf 17114718439)) (node (lf 3359063) (lf 8781532974780047196196) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 882796790993584166) (lf 1138823)) (node (lf 11342749833) (lf 810742494416699408) (lf 11342749833) (lf 11342749833)) (node (lf 7315431437) (lf 9371954891426951331886) (lf 7315431437) (lf 7315431437)) (node (lf 1941713) (lf 1130533262801600592) (lf 1941713) (lf 1941713))) (node (node (lf 5033287691) (lf 109962102112272) (lf 9076843033735778336848) (lf 5033287691)) (node (lf 3691405331) (lf 1144052852273938448) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 9371909865326282195008) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323383) (lf 882780299661443080) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14295408787) (lf 1135001675037114412) (lf 14295408787) (lf 14295408787)) (node (lf 499763) (lf 8264916056523206393896) (lf 499763) (lf 499763)) (node (lf 942183) (lf 1130493675819008012) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9002947933666353479692) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 1116992774689177644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257833) (lf 1130511269615927332) (lf 15638257833) (lf 15638257833)) (node (lf 3309867) (lf 8707800032884510294036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1044926379995103270) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1008901980485435408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416017) (lf 8265042163909842763828) (lf 5436416017) (lf 5436416017)) (node (lf 68727329300533) (lf 1130537662458789992) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9463480452) (lf 139646432993296) (lf 9076870070726705397868) (lf 9463480452)) (node (lf 64325255864341) (lf 1116987276191432734) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 1144050658216755272) (lf 1827027) (lf 1827027)) (node (lf 136905708437736) (lf 1153049057083326472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10256777044239291965446) (lf 136351120121902) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056383) (lf 7822239234749645635624) (lf 2056383) (lf 2056383)) (node (lf 1089999768121016482) (lf 140746884603916) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3260681) (lf 738668407972724750) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 136353669611587) (lf 99517413499013) (lf 99517413499013)) (node (lf 5704818693) (lf 9371900847131911159852) (lf 5704818693) (lf 5704818693)) (node (lf 15772246187) (lf 91267719954470) (lf 15772246187) (lf 15772246187)) (node (lf 3309881) (lf 7674728322658879438870) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1062963868517138488) (lf 2617319431)) (node (lf 15906218125) (lf 963870381587218448) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1116998272918487094) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 140754334695542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448981879765196806) (lf 963857187447791646) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1098981675319459988) (lf 9297969747952281223198) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8523620447) (lf 1144050659827368032) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131228) (lf 8559955859918876213260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659209) (lf 1008905283517022260) (lf 10134659209) (lf 10134659209)) (node (lf 499757) (lf 9298059825442386935848) (lf 499757) (lf 499757)) (node (lf 15906676933) (lf 738675560972320788) (lf 15906676933) (lf 15906676933)) (node (lf 3211543) (lf 78071231610894) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 138555109433468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1892487) (lf 1116991675311751214) (lf 1892487) (lf 1892487)) (node (lf 139104127590573) (lf 138002668585016) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260741) (lf 1153012775078117412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 117658683621443) (lf 1098986069003272260) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 1135017065582231568) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 9371954895824997842998) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386258998) (lf 9002749773083725561864) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1225023080250851336) (lf 1008898686447255592) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968320663) (lf 9298059819944828796958) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457315920) (lf 1130511267736879112) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 8560036924712169029644) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12819095703) (lf 136351656992822) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 7895990184446622285868) (lf 4228309023) (lf 4228309023)) (node (lf 16577847527) (lf 85222217941014) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 738671706507608084) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 136350045290512) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 7822320302841473335342) (lf 15638077641) (lf 15638077641)) (node (lf 17114718383) (lf 1044942876092203076) (lf 17114718383) (lf 17114718383)) (node (lf 3178841) (lf 8707800041680603316260) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 1044925280483475492) (lf 155653)) (node (lf 31338833158153) (lf 810740295393411088) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 7896161322331974303790) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718383) (lf 1130537660042870852) (lf 17114718383) (lf 17114718383))) (node (node (lf 9740205152083120300036) (lf 94568939094032) (lf 9076861041537218084932) (lf 9740205152083120300036)) (node (lf 12953444521) (lf 1135023662652096528) (lf 12953444521) (lf 12953444521)) (node (lf 65426915254295) (lf 8265042170506912530496) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775538359) (lf 747672310840082440) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10134659219) (lf 1144006672785104936) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 9371900839435329765406) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 141302345474257) (lf 137997836812296) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067233) (lf 76971719983116) (lf 17249067233) (lf 17249067233))) (node (node (lf 1581215) (lf 1144014369366499382) (lf 1581215) (lf 1581215)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 1892519) (lf 1130531059885998102) (lf 1892519) (lf 1892519)) (node (lf 3326245) (lf 8707601874500905631764) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3342691) (lf 1071947978161717286) (lf 1335443)) (node (lf 3020251147) (lf 963864884028997648) (lf 3020251147) (lf 3020251147)) (node (lf 1827025) (lf 7379517383576880857140) (lf 1827025) (lf 1827025)) (node (lf 1153052362330144976) (lf 129752774836312) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7453250302387237781643) (lf 117658683621392) (lf 1062977062656868440) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1116985077168144414) (lf 16308936883) (lf 16308936883)) (node (lf 1549291054346960968) (lf 1144050657679884352) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9372063017957968232630) (lf 8560226073697495678984) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 954862087049461892) (lf 819750800632234030) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 9371729708147047514152) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 936833944040112140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707908114877520871436) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 963880277192015939) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223011896) (lf 8265006130714777223212) (lf 175926223011896) (lf 175926223011896)) (node (lf 16712016041) (lf 1044925283906158628) (lf 16712016041) (lf 16712016041)) (node (lf 3359023) (lf 6125057705276382412822) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3162487) (lf 1153049059096592422) (lf 13221568645)) (node (lf 59926403915789) (lf 864790088797028368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712329) (lf 1117009267900710964) (lf 1712329) (lf 1712329)) (node (lf 139104933028083) (lf 1099008061853302892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 783713201077731358) (lf 1171471) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 7379481342685233922078) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 9298167936022699835476) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 6124958620587021942796) (lf 1040507) (lf 1040507))) (node (node (lf 12282224791) (lf 819754099167117364) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 9371765736944066543656) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 137998239203342) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 1153011674090078222) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 136353804476502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358554284229) (lf 1117015864433705004) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389501029) (lf 1044926383417786406) (lf 8389501029) (lf 8389501029)) (node (lf 3522875) (lf 140747555405846) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 1071984262045827128) (lf 11208302727)) (node (lf 61026049810471) (lf 900825483422728208) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308436063486623812) (lf 8265042165009354391606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9298276040563618513108) (lf 8707493781512778776584) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911367) (lf 1134996726899245086) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 9297978755151535980574) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321431) (lf 698136016694919176) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 738667308461096972) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269907) (lf 1135006070465912884) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 1117010366607048744) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 1130511268542185492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375389) (lf 936826793724870670) (lf 3375389) (lf 3375389))) (node (node (lf 100617059377319) (lf 1144052852273938499) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493627318318) (lf 129752774836280) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3457357) (lf 1062939679261130788) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 140748494929956) (lf 548871)) (node (lf 10920724715757726105608) (lf 954855485616750608) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1663115) (lf 9371900848231422787630) (lf 1663115) (lf 1663115)) (node (lf 1958121) (lf 140754334285892) (lf 1958121) (lf 1958121))) (node (node (lf 13490004101) (lf 98966985670672) (lf 1062963868517204048) (lf 13490004101)) (node (lf 1581229) (lf 1135024762163740688) (lf 1581229) (lf 1581229)) (node (lf 12618104422856248672278) (lf 8265096213702441074752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775440087) (lf 1153012773199069192) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1117015863494180894) (lf 35737953558569) (lf 35737953558569)) (node (lf 1153045214564942032) (lf 1130533257969762312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224751809) (lf 7674728317161321299980) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1335331) (lf 963875884313002048) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1116991675177533484) (lf 12819292335) (lf 12819292335)) (node (lf 1621353597059760168) (lf 140754333909014) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260711) (lf 747678905762365460) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3260777) (lf 7674728331454972461094) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1144008871808172048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663119) (lf 7379562419573154644020) (lf 1663119) (lf 1663119)) (node (lf 16443662547) (lf 138005084799064) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957189) (lf 123151745310736) (lf 1108015258624950360) (lf 1140957189)) (node (lf 8929043885775664726162) (lf 6641602572536254922782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680011) (lf 9371900862525073948744) (lf 680011) (lf 680011)) (node (lf 141303956300021) (lf 1044909887320686600) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 30238650327047) (lf 900815593925050414) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548467) (lf 7822230227550390878248) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1044920335097200652) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 1153055654421626892) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 7822320301741961707564) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 738672808166719510) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074183301) (lf 3309943) (lf 1044942872669356088) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 1008905279020367888) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 140754334613612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25839664226311) (lf 819741998096760862) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702859460773) (lf 1116988375703076894) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 1117015867252277334) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 8559928838321111941132) (lf 2056427) (lf 2056427))) (node (node (lf 14429905047) (lf 900818892459933748) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 1116998271978962984) (lf 4362575925) (lf 4362575925)) (node (lf 7852564517) (lf 1062934733740933134) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 747675609374965774) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 1144031964036055126) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358554259588) (lf 1144050656337707052) (lf 125358554259588) (lf 125358554259588)) (node (lf 13429788191944845590572) (lf 1130534359494672422) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440961) (lf 7231871364596804927524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1171591) (lf 3506559) (lf 936856480538820676) (lf 1171591)) (node (lf 11142112669538808283150) (lf 136352327270416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704470319301) (lf 8265096208204882935862) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 1152999579059339272) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 783713206178758790) (lf 774711505823563816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424633159703) (lf 7896071241543333707806) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 738675560167014408) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 8560027917512914272268) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 19059408908) (lf 864791188510081078) (lf 19059408908) (lf 19059408908)) (node (lf 1135012671898681516) (lf 1135043456814514216) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047274535) (lf 1062934734143586324) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 140747018534926) (lf 3490077) (lf 3490077))) (node (node (lf 6715398561535624495238) (lf 810734797835190288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333810761) (lf 7379562416274619760686) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718443) (lf 138005219033144) (lf 17114718443) (lf 17114718443)) (node (lf 3391829) (lf 7674728330355460833316) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1153049058962374692) (lf 1138821)) (node (lf 92919941079177) (lf 1134999473395925008) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529797) (lf 9371909855430677545006) (lf 7315529797) (lf 7315529797)) (node (lf 1941737) (lf 1044949473161969744) (lf 1941737) (lf 1941737))) (node (node (lf 1006739467) (lf 105564055535632) (lf 140751447720016) (lf 1006739467)) (node (lf 3691421747) (lf 1144037459110920208) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 8265105220901695832128) (lf 16577650839) (lf 16577650839)) (node (lf 140204310421687) (lf 1044909887320424456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 1405158271937331240) (lf 1144050655398182942) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 827459) (lf 140754333794312) (lf 827459) (lf 827459)) (node (lf 17249018049) (lf 936825694213242892) (lf 17249018049) (lf 17249018049))) (node (node (lf 417827) (lf 136352328081472) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 7379517379178834346028) (lf 17114325167) (lf 17114325167)) (node (lf 1621353596925313064) (lf 90168208326692) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3506473) (lf 7674728321559367811092) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 936839987864404006) (lf 2483134469)) (node (lf 11745452171) (lf 900815587817930768) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 1116998272784269364) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157))) (node (node (lf 106501) (lf 138549404860432) (lf 8781713156148537688168) (lf 106501)) (node (lf 64324987412501) (lf 7822194193255813709854) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 9298167929425630068808) (lf 1810635) (lf 1810635)) (node (lf 1153058410315284712) (lf 8707908112678497615880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256777031044682629126) (lf 1008901980485435427) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 9371756729744811786280) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130537656284774412) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 6051207674188580175886) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1008922875703066708) (lf 125905692598437) (lf 125905692598437)) (node (lf 5704851525) (lf 8265096202707324796972) (lf 5704851525) (lf 5704851525)) (node (lf 16040960235) (lf 140748495216676) (lf 16040960235) (lf 16040960235)) (node (lf 3178809) (lf 7231871356900223533078) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 3219847) (lf 140750642249784) (lf 1105927)) (node (lf 11611185293) (lf 864791188308672528) (lf 11611185293) (lf 11611185293)) (node (lf 16309215443) (lf 7379562420672666271798) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 1130538762775740532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 81604190059559036492267526) (lf 900806791725080606) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675319574676) (lf 7822230222052832739358) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 138553499295956) (lf 1144050659156279382) (lf 138553499295956) (lf 138553499295956)) (node (lf 1711436586065756220) (lf 7231790286609372577804) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 118209782210711) (lf 963869287243235380) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 140747891392526) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 1153012773601722382) (lf 3277077) (lf 3277077))) (node (node (lf 56627600613383) (lf 1135030259721961539) (lf 56627600613383) (lf 56627600613383)) (node (lf 14430052487) (lf 7822230230848925761582) (lf 14430052487) (lf 14430052487)) (node (lf 16980484325) (lf 140754334040102) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 98966985793588) (lf 1153035866970128452) (lf 1122313)) (node (lf 12819226791) (lf 963880277192015888) (lf 12819226791) (lf 12819226791)) (node (lf 134704470204565) (lf 9371909859828724056118) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 7674584199774221926408) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361882121) (lf 864783498371137576) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 7822320294045380313118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114587295) (lf 85221278416904) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 747674507715854348) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081174635470870) (lf 963870381587324982) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592287) (lf 6715398563727063498796) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 1130538756333289492) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 6051207677487115059220) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707295297670) (lf 954849988058529808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 1116998272381616174) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1130517868833275972) (lf 1958119) (lf 1958119)) (node (lf 3408215) (lf 9076680879959936892964) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 936839987327336486) (lf 1204359)) (node (lf 15637749925) (lf 819749693805658128) (lf 15637749925) (lf 15637749925)) (node (lf 1495239061718728716) (lf 1135043457217167406) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17248886993) (lf 140751448006736) (lf 17248886993) (lf 17248886993))) (node (node (lf 9597722763) (lf 109955995164688) (lf 1153049061915164752) (lf 9597722763)) (node (lf 7717969971) (lf 6641584558137745408030) (lf 7717969971) (lf 7717969971)) (node (lf 53332287348809) (lf 1117015865775882304) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 8560172030501967134728) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147925125) (lf 1135001672419401772) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 1116987276862521384) (lf 499755) (lf 499755)) (node (lf 843843) (lf 1130494775330652172) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 1153035863212032012) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 1144019869408149568) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 9371765739143089799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16712016101) (lf 936838892849070116) (lf 16712016101) (lf 16712016101)) (node (lf 3326251) (lf 1153035863748902932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 1062940778773020710) (lf 4630814725)) (node (lf 1417261) (lf 136351119163408) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1117002670830846004) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 1130538761970434152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 94567463469188) (lf 756691603313459230) (lf 9076897092324469669996) (lf 94567463469188)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 9372081006510169096264) (lf 1827019) (lf 1827019)) (node (lf 140754200477928) (lf 9076861008551869251592) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10671546515) (lf 1135002774548742190) (lf 10671546515) (lf 10671546515)) (node (lf 1466539) (lf 7896026211044618059816) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 140754333827084) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7231862345302922264590) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 1135023665269669972) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 8265105209906579554348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 137999849816102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 1153029266813255702) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 140751447654456) (lf 1543626759)) (node (lf 130303739076749) (lf 1008906378532012048) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 9298023804341949300790) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 6124949611188743929864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9961448981879698046982) (lf 1008895937332641822) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 6510338079) (lf 9372081019704308629600) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345131196) (lf 9002677717688710758412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237129) (lf 1008905279020490804) (lf 1237129) (lf 1237129)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 1130493676355878932) (lf 15906676901) (lf 15906676901)) (node (lf 3227927) (lf 1044913185855307790) (lf 3227927) (lf 3227927))) (node (node (lf 88859811120685952419553314) (lf 138555109113923) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 126458200129670) (lf 9297969756748374245422) (lf 126458200129670) (lf 126458200129670)) (node (lf 1135037413930598572) (lf 10402594872) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293509) (lf 882795691481956388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 16644333635) (lf 1107993268392230980) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 1144024264971190288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 1135043457754038326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 1153011673687425032) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1225023080250834952) (lf 136350717468712) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 855784546461073558) (lf 9371846796239801221150) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401457315920) (lf 936833943771676680) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002305) (lf 8707610877302113878028) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14966579351) (lf 136351656206390) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 8264925065921484406828) (lf 8523341879) (lf 8523341879)) (node (lf 1958119) (lf 137998776074262) (lf 1958119) (lf 1958119)) (node (lf 3178789) (lf 7231862348601457147924) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 1134993975837704208) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 7896107279136445759534) (lf 14027399305) (lf 14027399305)) (node (lf 1958063) (lf 1130531062973005892) (lf 1958063) (lf 1958063)) (node (lf 3211609) (lf 8781587017975575740452) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 1062939679261392932) (lf 548869)) (node (lf 57728185999397) (lf 819747494782369808) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249731208) (lf 8265096203806836424750) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17248936173) (lf 1107993268728021060) (lf 17248936173) (lf 17248936173))) (node (node (lf 11342520455) (lf 94562496643088) (lf 1153051260133146692) (lf 11342520455)) (node (lf 1433769) (lf 1144030862041055248) (lf 1433769) (lf 1433769)) (node (lf 12618104422856315822162) (lf 1117002671636152384) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672231) (lf 8560036922513145774088) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1117010365935960094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305041) (lf 1044920334828765192) (lf 15101305041) (lf 15101305041)) (node (lf 17249067201) (lf 1044912086343680012) (lf 17249067201) (lf 17249067201))) (node (node (lf 1843359) (lf 900825483422752832) (lf 1843359) (lf 1843359)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1062934734277804054) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 8781388850795878055956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 729663413244969092) (lf 3178857) (lf 1098969576328593446) (lf 729663413244969092)) (node (lf 7181017131) (lf 1008900880973791248) (lf 7181017131) (lf 7181017131)) (node (lf 1958097) (lf 8264961099116549947444) (lf 1958097) (lf 1958097)) (node (lf 7986913395) (lf 138004547862616) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 117653516083216) (lf 1099005860212703320) (lf 1155085)) (node (lf 12282388627) (lf 9297915704756752678942) (lf 12282388627) (lf 12282388627)) (node (lf 778323) (lf 9372081002112122585152) (lf 778323) (lf 778323)) (node (lf 9150697582724241866934) (lf 8707800026287440527368) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 819750794189783086) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 6715425583125804515368) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1130517865075179532) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1153049057351761932) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 1008916278633300040) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581247) (lf 1116998272247398444) (lf 1581247) (lf 1581247)) (node (lf 15638012073) (lf 1130531060825522212) (lf 15638012073) (lf 15638012073)) (node (lf 3408175) (lf 738672806019235862) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3211639) (lf 9076861025044543668262) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 900818886352863248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1843409) (lf 9298113875234985246772) (lf 1843409) (lf 1843409)) (node (lf 136905641320661) (lf 1130537662727225452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 17043571204107) (lf 810737553727979550) (lf 17043571204107) (lf 17043571204107)) (node (lf 99517816152213) (lf 7822203200455068467230) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 9371954912317672259668) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 639588116658765836) (lf 2072827) (lf 2072827))) (node (node (lf 14429708439) (lf 819754092724666420) (lf 14429708439) (lf 14429708439)) (node (lf 2056347) (lf 7379562412976084877352) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 1130511268139532302) (lf 7852630117) (lf 7852630117)) (node (lf 3260687) (lf 747675607227482126) (lf 3260687) (lf 3260687))) (node (node (lf 8412526037914533249156) (lf 136353803845699) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 116561655931012) (lf 9298167914032467279916) (lf 116561655931012) (lf 116561655931012)) (node (lf 68726792429613) (lf 1130531060959739942) (lf 68726792429613) (lf 68726792429613)) (node (lf 3350935) (lf 8707908120375079010326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3383707) (lf 140753058463800) (lf 1122439)) (node (lf 61026049810447) (lf 954868679756480528) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544182333624451366932) (lf 1117002670965063734) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9298276040563618513076) (lf 6124958618387998687240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671480967) (lf 1134993975838007326) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 9371765731446508404766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843423) (lf 1130481580922486792) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 7231862344203410636812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1117015864165269544) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 137998642118676) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 8560226076996030562318) (lf 3391773) (lf 3391773))) (node (node (lf 127005875314855) (lf 756691601501437968) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745221) (lf 8264961095818015064110) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740300103726) (lf 138004547862584) (lf 1648386740300103726) (lf 1648386740300103726)) (node (lf 3178833) (lf 1098968476816965668) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8707908128071660404772) (lf 548883)) (node (lf 10920940896786378440740) (lf 963862685005709328) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15772246155) (lf 8265105211006091182126) (lf 15772246155) (lf 15772246155)) (node (lf 2105583) (lf 114359611883600) (lf 2105583) (lf 2105583))) (node (node (lf 13490266249) (lf 98960543219728) (lf 1071971067906162768) (lf 13490266249)) (node (lf 1581225) (lf 1144031961552699408) (lf 1581225) (lf 1581225)) (node (lf 16577650899) (lf 1117009268706017344) (lf 16577650899) (lf 16577650899)) (node (lf 136905775440055) (lf 882780298319167496) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3556941843) (lf 864785697394393132) (lf 3556941843) (lf 3556941843)) (node (lf 35737953542185) (lf 9298167906335885885470) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 882782498684698636) (lf 17249050849) (lf 17249050849))) (node (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 9297969755648862617644) (lf 12819292319) (lf 12819292319)) (node (lf 13282128667113555558440) (lf 747687708499165220) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309863) (lf 7231871355800711905300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 8560172046994641551398) (lf 2483101701)) (node (lf 11745468587) (lf 810743593928343568) (lf 11745468587) (lf 11745468587)) (node (lf 1958111) (lf 7822284277342989189172) (lf 1958111) (lf 1958111)) (node (lf 16577880275) (lf 138005219033176) (lf 16577880275) (lf 16577880275))) (node (node (lf 3020038157) (lf 16644333584) (lf 140753326932056) (lf 3020038157)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 1558312547588390986) (lf 8265105225299742343240) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 136905775554793) (lf 1062924286098604040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 47830836371463) (lf 954858784151683107) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 8264952085320225423400) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 1130531059214909452) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 6051198666989325418510) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 1144024264971190339) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8265042159511796252716) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1130534359360454692) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 8560027923010472411158) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3342711) (lf 1062957271447273528) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 136351521865744) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 25840603766799) (lf 864780749256523806) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 9297942726354516951070) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305045) (lf 9298167937122211463254) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 1152999579327774732) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488019) (lf 900818886352986164) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 9298023796645367906344) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 1130533258372415502) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 8560036925811680657422) (lf 3457297) (lf 3457297))) (node (node (lf 25841275035655) (lf 1144031961552699459) (lf 25841275035655) (lf 25841275035655)) (node (lf 1761481) (lf 9372080991117006307372) (lf 1761481) (lf 1761481)) (node (lf 16980484331) (lf 1130537658029604902) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 7674593222366639472676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 8560226106682844512324) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1135012667535654928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 117112149942421) (lf 1117009268034928694) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 8265006123018195828766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967038111) (lf 1130493675550572552) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 8707601870102859120652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 156134677839884) (lf 900819991971561526) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564735) (lf 1144050656069271592) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 1130533258775068692) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 8707908115977032499214) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707362447522) (lf 819741997224149008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852041) (lf 7822284274044454305838) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958123) (lf 17181139000) (lf 1958123) (lf 1958123)) (node (lf 3424597) (lf 882795692824231972) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 9076861023945032040484) (lf 1204357)) (node (lf 11342766217) (lf 1144006672784883728) (lf 11342766217) (lf 11342766217)) (node (lf 5436383245) (lf 1117015864567922734) (lf 5436383245) (lf 5436383245)) (node (lf 17248919761) (lf 1130531063778312272) (lf 17248919761) (lf 17248919761))) (node (node (lf 2885787659) (lf 105557613084688) (lf 8707908152260916215888) (lf 2885787659)) (node (lf 3557187603) (lf 138555109113872) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 1117010368217661504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 140746615619592) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 1008900880973979692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405158271937314856) (lf 9372080983420424912926) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 827427) (lf 698136016963354636) (lf 827427) (lf 827427)) (node (lf 17248821441) (lf 8560226075896518934540) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 136352327295040) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 16712016103) (lf 137999715598372) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 936830092259754004) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 8560226090190170095654) (lf 4630618117)) (node (lf 15772016811) (lf 954858784151683088) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 9298023803242437673012) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 1130533264412213352) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 368653) (lf 138546787147792) (lf 9003074085033454960744) (lf 368653)) (node (lf 31339638464533) (lf 7895981169550786134046) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 9371954905720602493000) (lf 2056413) (lf 2056413)) (node (lf 1153058410315284712) (lf 8781695088973470040072) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256777044239291965458) (lf 1008901984982138926) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564843) (lf 7084369471799921393704) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 1130538755796418572) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 6124994650483552600078) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 1008922871206674499) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899512325) (lf 1117009267363840044) (lf 4899512325) (lf 4899512325)) (node (lf 15906726091) (lf 140754334023716) (lf 15906726091) (lf 15906726091)) (node (lf 3211577) (lf 8560036930209727168534) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 114355115524152) (lf 1006706695)) (node (lf 15906218149) (lf 900819985864507408) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 7822284278442500816950) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205973) (lf 140754334679156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9961448974183116652550) (lf 954852741804097566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098977826827436180) (lf 8264952079822667284510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 9372081014206750490710) (lf 1826911) (lf 1826911)) (node (lf 1711436586065690684) (lf 7674512144379207122956) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7896026205551422750854) (lf 963869282075697204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499765) (lf 8265042157312772997160) (lf 499765) (lf 499765)) (node (lf 15638241445) (lf 140754333843470) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 882783596854050830) (lf 3293461) (lf 3293461))) (node (node (lf 30239724199943) (lf 1144037461594194016) (lf 30239724199943) (lf 30239724199943)) (node (lf 1892567) (lf 7896017207143898185774) (lf 1892567) (lf 1892567)) (node (lf 15906676909) (lf 107762541953080) (lf 15906676909) (lf 15906676909)) (node (lf 3178821) (lf 9002758795676143108132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 105564055560256) (lf 1044942872669519940) (lf 22541129293831)) (node (lf 11745419407) (lf 1008916274136809488) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364932) (lf 1117015865104793654) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390102) (lf 8560027915313891016712) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1224988445433233416) (lf 900812295390167080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 8265042151815214858270) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 137997836550152) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 7231871351402665394188) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1288081174635470862) (lf 1008906383028650038) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 1908967) (lf 140754333892628) (lf 1908967) (lf 1908967)) (node (lf 3473695) (lf 7231799298206673846292) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 963857187447488528) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 9298023799943902789678) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 107760394633284) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 936838888352776228) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 91265371144230) (lf 1335431)) (node (lf 15637749897) (lf 864785690750451728) (lf 15637749897) (lf 15637749897)) (node (lf 1495254454881517580) (lf 1144050656471924782) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2105577) (lf 140754334384208) (lf 2105577) (lf 2105577))) (node (node (lf 11476770955) (lf 116559171977232) (lf 9076861048134287851600) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 7084306415907579953182) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332425) (lf 9298167925027583557696) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 8707745983091911983112) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14295408773) (lf 1144008874291871788) (lf 14295408773) (lf 14295408773)) (node (lf 1007677) (lf 7084333443002902364200) (lf 1007677) (lf 1007677)) (node (lf 942187) (lf 76974068793356) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044912086343942156) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1144019866924638272) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7379562415175108132908) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241449) (lf 1130517866685792292) (lf 15638241449) (lf 15638241449)) (node (lf 3375405) (lf 1062930883168370708) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 140748629147686) (lf 9463472261)) (node (lf 24741897609229) (lf 1135002771930857488) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 9298059832039456702516) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 140754334580840) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11543879818) (lf 774708756708950046) (lf 1153056760375722092) (lf 11543879818)) (node (lf 93089501971846011145191444) (lf 9371720695450234617886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056415) (lf 9298122900026426048596) (lf 2056415) (lf 2056415)) (node (lf 140754200461544) (lf 1153051256106614792) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12282159251) (lf 1135002771931029550) (lf 12282159251) (lf 12282159251)) (node (lf 1466523) (lf 8264961092519480180776) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 1130493675953225742) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 7674584203072756809742) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 1135023662652096579) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1117010366875484204) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 936831191771381782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 127550328864824) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 136351656099856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 9371810780636921724982) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 630578718380752904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911371) (lf 1008893184392585246) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772796967) (lf 7379517371482252951582) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523604055) (lf 129752774959212) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 7231799293808627335180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220745) (lf 136351522775092) (lf 1220745) (lf 1220745)) (node (lf 1024061) (lf 7896161319033439420456) (lf 1024061) (lf 1024061)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 1062927584633225230) (lf 3277079) (lf 3277079))) (node (node (lf 88859811084653856798556166) (lf 139654621061246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 9371756733043346669614) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 16845045816) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 936838887815708708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 89620801110032) (lf 140750642413636) (lf 79791760605864921497911300)) (node (lf 11745468585) (lf 963886874261880848) (lf 11745468585) (lf 11745468585)) (node (lf 1098999269653250196) (lf 9372080996614564446262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086115580952630) (lf 747672308692598792) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 8265096195010743402526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818520) (lf 1130517864806744072) (lf 193520556818520) (lf 193520556818520)) (node (lf 17249067257) (lf 1153012773467504652) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 1116988376642601004) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 1130511268676403222) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 7674584206371291693076) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 1144001175226662928) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 8265042160611307880494) (lf 15638012041) (lf 15638012041)) (node (lf 17114718443) (lf 1062957274601717828) (lf 17114718443) (lf 17114718443)) (node (lf 3277145) (lf 9002947946860493013028) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p30787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d6037819905f645fa8eac2dd23a944ce418884f226548ce3e3873f0ec646e2918c02d010148be0718026a3934724040522d83320bec88351878e7e461c2c751398c0a44e2915c67f010147ae24991eaa45310c4266522780e212541ee481d8bca149441b885510391d7e030875ea42f179428f867c8bd706442b8826b0b5a078490b85eaa27b136c89e5225870a0c02911c2bb0f6920ce42a8832a443155490fc04507911ed60ff82e50f6a021290ec0d72437214c3a04839909220e290cc75f2379485e3c887c710791ef643387bd06514856080921388be00ec08b521186ce0b62907c4e70a19483631586a0a4170b74099520986d20b42901cf7f1fbe3ffc16b9202a40f0664883447f8d220c0a23ec47d096611fa902c10108be04e425087630f8e200a901c2bb187948062a985aaa3ff00ec22f8101077a04e43eb91fd90a61d628fdc0470249145e28b850f23f30b8c0f051f780960f228fac2610bc902160c88084a3bf0b9417191df200147ce3ec845f10aa1ff425251f1820204e28f7c277226947b602c8080a3d7123c26651e989d613328f3c6810a75479617b82f90691478e3e3884ea3c3215440e852483e706640f9484590a62112129c57707ee15542d5409f808e027c12980b8a2eb064402d80858ae645d2041c083000202128ecc3ad00620ef27fcd1d91ff1477e24a8faaa3bb1d9c3b9516b846e0d2233fd16b0fb119ee15781248a3719fc28d867aa3b700c48e251d98c3e400a8ebc04f02c147561578312a3a7082c7ef51d18abe0f228e7c3f31fed46ce8d98790a39b15b417191a922d2472a12cc25904a60d228e5c53f0b21472601681591efd471e29a8664a38b0eb42a5845d0779470e273818aa2cf0fe48b351c1889e125a8dfc62b0abe14ea8dec15f1efd46ee22f83bca373016409c8005010146de0188080a36b0bb48d451b38f8e20c42c651b1805e00ac77451af905e02048d6c80f0e790c162c0806707b90c0e1818335060946ae01f9182a2bb063c8ae51a9832246828d3c19105ca08040f091a5a2d2164a3c5c78b0e8b21243a251a3a2de02028d0c56d00c207823afc19102020b8c0f081390f1a0b6e41d875e85af0b6c19682d6a33f435c0ba510780e6441a8cec14709de125a8cdc4f10bf21bb2888c395222146668cc8c3706ba2e128ccc353069a0d3c5c75197896e12c41c886f0a32b1a2c393466d86ea13748a946698cda14ac33451938d8602cc8a685cb049a217e42f87a1907e1e828c8c563039111be23784cca31f18ac333518d8c56157c333518b871e0e4c0fa5189871a0bf28c3c7c71061461604e80eca307027405e46a98d921b1c38c46a58d4a14c43545181833245fe2c181f4a2fb133c1e6517b90de1f1619487d50f8921ae43587b390a21eca8bcc09d017545de0b380ba88a31144319484190aa21028bac2e503c145ce00f853aa2e31e04421c83b108545be8748736a2db01fc3bfc77f22d7215439c5169a1d2209a6b9cdeb056e35ca3f7c8510fdd459e02283caa2cb14ec365862f0999458e19487c910ce1ef242cc37307391cb642c872d102613fa8b0c035007a3b528afc2e5167106b60c781ac8da71b0c369462d8d9618b4266515d856e151401c81aea2b7150c1f385908f6b0c4c3c388530f69456633086dea2af051c2778182818713d41cb86f2817f02fc00a80c2a2ab10f407c5153a29213fa8a8c6c909da1a74378512f86e644ba8a7c65d0c9614ea8a6c35d0b961b5a8a5c50122930e848a3c81710321f428a2c38b0de5450e3978774a28313fc230816a8dc31b1c36f86e10c56156429d513f809e0f1a38fc7390e3b004438f871ca27b1404374913b90ca204289cc3950de91d5e2a281ac8e4f0e4437744718e4e1d5a236c46d08e2133289bc4f7031544d60cc8579043207c2899c67d0a261642898c65b0d7544be1a983a0a25b1e143db5125801600048928312a2570ea40c546f58d921bd2894c83b0f71449e0cb8051004d449608b87530f6d448e2aa83c4a243156c1e2475390aa1d4a41ac8531069109621184250922133288fc785105144762b1805107911f7640787dc8f0b21543bf472b8e561e12052c1670149446e13a82730691445641d87fe8ee344543b851198d9207d42bf85830de9445e0cc81f4a22b219c40851138236047c01351118d9213c430286f2a21f06642c281f48eab20ec3aa510d8c561992885c6c70dc1442642a87d8a20f16140f947f390ce1fca882c76710251fde86f88128e5f1cbc3fb510389421f6442a87fca2031ebc42887688ddf1b2437750ff8fb22154414485d8f5e214442e50fd8a4e1a8a87dc76d10c143e60cd819d06911b5636186d48e631cc43a780f8a1ef1f2c3b3c85b0ecd1d46877839c8e671ccc3a850f59136009a245c44d091543ce15090f1845e0d9c1a450efa1be1f2a5f1c37306e22f8a876c55f079543ae3be90e990a61e1a873c86f0fa70e7439ac7350fa51ea641f87a88f4b219c3d250e5820a009a871c44f08f543860db8220a1bf216c42c50dd82ee436e3e490d990ce1dc286bc86d0ef320643bc486590ce219286ac3a121a7219443387c8a1a30dcc867c351219b0e8405790cb8fa205b43b6c7330ed94326057816d218f03e4862c76710b61d321d2c0b7016228a21d1c3a506320e8a861c35102d5430626e837502e9) (ReplayFast.packedGroup 6 0x15dc1ee47ff87f21ffa2f5c05f0bd5208e2b691a690430d6c864442f8ada10ba3dac05b0f69207e10091cc90330d748c9481783324462407c05b2445145e03085168eaf063c3ab480d8d8645323eac6c722b106c60c781b08357063c0d541af831e06ba0f1c19103c5076e0c881da83bf06440ef41dd83220772372c6c50dc91bae36286ea8dcf1b1437346d78d861b5a374c6c50dd11ee61f387b88ef71f543bd476f8faa1dba3dfc8190f7d1f1e40c88168e471f1c39147298f8e1ca23a4c7c70e911cfe3e3873e8e4b203c3924801901e20023b0c80f0ec11f9641f87e48f2720fc3c9474f907e1d3a3d7c8510f5d1eb642d87ac8f37216c3cd47e190b61f823e0c8670f811ec643387b0853f20ec14f480b9076212a3ccc8490f311fa642487e88f2f21543cb471b90a61c6a292c8250a4920264118524900f20842924805903e1492257c80d095d1f0e40484ae8f83201425747bf901612ba3d6c807095d0ca63e183288f3b1f04194479b8f7e0ca214fc7ad053d08b63cd822c8f331e6411647978f2e08b2391c79d0459004639180108e431c84008471b8e360042392c72500211ca639480109fff06648c54ffd832e4642228c6cb08a13fee364919a9ff300e48b04ff782c6455a7f6c20722b93f7e36491448217059408546338d9618ca11dc19b04751bb636486ec8de31b2437846f38d921bca0f8c19903e107be0cc81ee8393065c0e441c7832e071a0e1c197038507160cb81c483db06640f645bd8d9a16f236fc6c70dbd1b7636386dc8db71b1c36d42ad833a0ab20e0c1970381060e0b181828dc71b1c3714fcf86be1b527d5c4f122713dfe2c092269e7f01ac8f74ee987224542061c6c9018539d6039910e9b3f04f4013479187ce18b2002c00502ba1e423ecc62b0d5507862b6819107aa07823c8c0050fb23eac3c8805d1e7e36762c2883180ca066410b827703e1200e25a84348f231e447fb47ff808a47423c8cff90fb20014032879107be0f9c7f680450fdb085c048409f87ce027a3ecc0051f563f3c0308ff90ada3f7c3c8820107be3fdc90c87ed00091e467fb8fab000a3fe47ef87d91f9e06442b6820105c646843c887c7100620c48ad85911fda14f41fc916708b612843f6c481090a0c1480047d99fee3eac00280670332161410b910703e20b7413c82770fb20f7424084eb086a130c20584970d221a5c4d5853b0a7a057c7bf920323fe157c7f647d9800a0fe47f68ff90a8606642c2800500ce085c0f882791ffa15a47fb858b105221543ec91bd0f7300ec04f4787871a43ca3b1c7c70f211d6610091f88e7b03b4148918501461b6630c825e8c5b00ec8ad90ff013d11ce8f18762885f080404283d5a2d21642002cff91cea474c002428584c2035a002ce751ff2473c00241f59026037642d87ec813f0eb42a191ba800b027c2408e751ff2001402a805b00b2015c7e78fab1e7e06642c2849504ee40040fa82dd02aa44cc3e3873f010602c48c28ee8800b18b40ac8fdf1ff23fdc04f8e750b0e3eac06e9001000a0f540398fcf0442477c5ac86911671001604f8ff91fee3f7c73a8fab01ba400436c862d000a11cc7fc842f24823fb2002cff91cea3fdc7d580dd2002160404f8481104e20b441788531076203c3ac87870ffe1cf48fc84a3010246e47e784f7000a0b7490381f5026a0a143a0c17103151b667ef8ff90b0e06647e7822123be23f434888f28c5b39d47fc809f1efe48c439f87c71062058424a90010ad6164a12cd0f70735027e04f815904b110be01891af22b5096673a82591f9e016c7fc856d1fbe3dfc918873d101e1e3c04290010b021b6212cc09f00e239d47fc8587033216141ee8407085e40042b5825900ae3cfc3168f7f020a013c0138741013a20bc774880f01621cf4041462d813e161403881991cea096402b8f3f04ee07d416e842d08623fe421790010ad6161c1ee84071fbe18b43a0882d105e20ec40787b90e7a0c4c04182bb01623ffc774855f00960f323a0c5931ff118b66cf8d9d08b6449415d846d1ffd096604f8e7523923fe421790010ad6096439f41098c5a13340848458885f3fe404f85851cea3f7c91a923904ee3ff479f856900ae1b648e4409f9fee39d47ef8ff91f56016406e9001013e3f3c2b691a523f109663e388310b2503762429232813f3fe42c380730b0a0f742038e751f56016492292311efe490c416883b0ffe1ee441388530e8239d47fb8fdf248a3eac02c80812362000c01492311efe3fe42c380730b0a0f7420381991b3e3674217809f1ff60964903917f04c209dc13f82851e7e02e406e80a102e2470c21a4ffb88ea3fec1d586be885f01cc0cc8279085e10ac8bf846f04b1027e04f87ff0f7201cc0cc900323ca09641d48ffaa00701cc0cc920722fe1a9413b827f09e202e4050843484b30b7417c82f70626096415780b9004204927fdc45b02361294013917909ee028421a84f303151b6639e880f0f761cfc3e388311ff216448e5853d0a823fec7ff862b20061ab436c86a723aa199a922c73f0f8e20c47fc858700e616141ee840702c2490e92084738a1e1652237c47308dd49060278ff90b2214f42a08fff247f11d41e6523385ce48cc899c56b226548f60c8826b03bd0ef61d683bca47706440f051f9832215b48fc523984f248d291bc0ef00fd)) (q (ReplayFast.packedGroup 6 0x110627f87ad102510be15082d085f3160c0f842f7846e14ea13ac4bb04e7130c21a40db9ffe1f9a06cd0ff0b25002606d800901b1096e04d8065042e057c63183df04b609cc28b8d9508823e041d685430b0a481c2b4803b02ba162c0f882dd1f5a209c130805d020247f441a81330bca031c290871a84e7096c0ae800501e2026c032821702be212463183df07f2161490381f105ba0e3413987e704ea369c6d28faf1f063bb47f8805d240a00fc8ae875d22cd09d604d80650b0a085c90381f1071a1f9c139826102be212463183df04ea150c17b805d1f623dd42b487fa85ef0b74032821702be21241ef82f70a86019410b815f10920f7c002808d05f21ff42b4858b105244243dc842f1ab635748ae875c85f33e2421e8fe085ef150c1d682f71f62455c7c342f78ad6150c2c58829104e442441a88450f7217947ba851f090a19f212dc09b042e1d1c12d805d167a096c02e809b00ca085c0af884918c60f7c002815d1f5e3ec43f4827484b7026c10b806518c60f7c00282f70a2e365422085430b0a15a42c5808d03e2209c130921b082e035c775809304b50bde0ae87470136019410b884918c614446d38da520260fe42c292071fe207c417b82f922361f9c1d48005011a105c0c5915d1dd914460ae8747013601942c28217240e07c41c687e704e609d4631884907be00140af85110ffa1fa62b487e88ffb36b46d78f8723ca3f841d491368fd3150c2c58829082a44243dc8f850c323e2a288c09b00ca085c42490190ad214423a3c09b18c60f7c3f4874700ba05747d7856b04ea150c2c5882922121ee40af8f748fd3085c03283df0a2e3654220858503e209843fe900c8e8f057404d8217240e19bc032858503e20e3418082a704c20b740cc8c63011a057c013809301ae1d1c16d87e91f5e3e0c8b391f08fd319bc2b5851198c6023404d8065042e06641ef8585240e09d40f8854304c20e3418082a7004e024c06b921b104e162a220c849201109d604d80650b0a318c1fc83df000a366c6cc82171092481c0f88ff305ba098413a82730ad211040788ee7007e05740af915d1f521f9c7be805d0a223fd43aed12b23c9144624291f10eba1d8441c884d242d1106032821710923fcc130851104e609d46cc8d9b02ba283c8f283a9088213dc0c587e789e6060a288c5690fce1fa441a882b0bca14442c54a0f9f523f747fa8301090a0a845078a4b05120c3c5344d9587fe401259ed00b245a3eb23fec5690a86162c41388350bca16b430c90068ff71ee43edd0ff0b15145e1fc8fee8137318c1ff809a8a1f134436d44f98a7e162a04dc09b1fa63f2c63183f91f9a3f4479c83df09f2057c7bc44f98f72117c7f087d70fb613dc8fe8755222a05747ed84a11f4a0eac242805d020248547ec82bb0b023f5c0c586ad0c5605c490586a68137318c1fc809b1e863d0479e8f3b0ada08048ad8791104e3cbc874815b1e6a12960308758885f1ee428b409b98c60fe42178b3d228a0f7c0ae809b02be3f8c7d782e300be3e0c080803b08be143c27c84a48a1f0eb402f81910ffa1fec884871d23fa43a41de81330a1e03440f144f988be00ec08084f7202a0eac27c87d723fa1d0409944f9a02a0ef42a48619201d026e0028c6307be10bc1fc9145167a057402f81910402057c7d38d95075a3dec080803b0f72117c3eb87db0e361d5488a809b012a485425284a106ae05b427c84831fd31f043b24fe1a3e61ee259ecff104023f72217c05f18c60fe41ef842f200a3f848c582e302ba3eb228bc4171da110be631805f03220fe48c983df085e05747f48b3d1fc63fc47d783ad05c6057c7c181010076117c80181db0a2e032486483bca0071e243c6871d05b6031c0994fe980be284c59e815f1fe23e0c22f8a0d08fa1ab480a4b3d8b26209c874815f0ada400c3ac8fa90f223dd2217c05f07f20f7c2178fe920263fd42b6917f0f2243cc0ad8f88885f0fe41ef815d085e0c0c17684851679464e0478c62a323133c23c518ba2fe3fba801cfe30ada400a12dc415017a096c803517f8a8607828bcc5410b2145a62a583bca2cf40142429012a2c313cc1c781828e8b1d1406b4c6380ce219c631803f012245748a884f322b145762739159886a028605080baa2a30a3c0c550039fba3dec7f187911fc13ece2ba86af24193b0e153810a8e8b1d143904c63a26600146318ec3082e3cf2631d12518c53bc610b80651091318e00291332006057403383051076057c181842f00ba318c7f7900520163f448a88fe098c701746318fb301e23b9c7728ef122a23b8a631d0131fa60bb46314fb39f663f747bd8fe91f960eb42a182ed22ad3ece7d98fcd1ef23f641d6854305ce455e24291fe9f670b8c52b442f9f5e3e9c7d48fb31f4a150c02f842ea2a3150c217500380ce20948018fef07c64012631c48518c516561e483c70abe11ea2c9c5950a1e164a3f6c0650fd945360c882e30eb208040f087890a2a1c728a2cfe1200a08047e850ed88ea43b2899c067008a0f7429383c8a24b019c41251198aaa0f22887c4f50305441e16d8010a1e70b8c1728fb2a1931c6c3eb500387da0f847f850018a86163a433c57d07b9216e35f862b0d7921562ad83c890a70e3417f4851881a009a425c0d70f16077a424c2790afe07c241fc755002120ee2c283dc904b) (ReplayFast.packedGroup 6 0x15c91b4003800646b4417851f1f0242e414285928007147c0018f29050a00d475e8fa38162020a7c1c3f522393dce02883ca9c9700ac2b480f5230e01fa28fc0351d7a3e0428f90b880073e0485c80351d7a000c28fc3f32159000e83480351d7a000c02b8f73013a016c823819900b23f2402a8f812172392c80b8545217615a414282771cea147c0258047210a3e8c800911f1ef1000e7c090b91c96405c2a28003217615a414280351d7a461c0404e4b80060a1401a8ebd1dda3dcc02b80811dda392c7b94eed80923bb2725c0351d7a015c0248f81217242ec39b91ad21d220bc7d890470f1709ac3ae40039f0242e485d80351d7a392c72480010052000c0178031005a405c8428fa30ac63f4484f8fd91fde3dcc12a8f830426411c13580d70f161d727f7c563085a10c423783cc9fb300d475e80f31dda3dca7e8c3f523ed3ec685d8f81217215a414282550426071429e85909f5f013c87647c38fca1f0a7d3c5551f4d17a621692288bcf0ae47d745198bce14642f4482b8ae200ac077882a9f5f15340d74fad856e2caa7c5c12105a93e2615083009f0f44b41894f8585c62ce27c1c0351d7a00a401781c5202d3dee2b8805b01e620ae135807f22de077a142c0351d7a0a147bd90b910563e1479480491f053e167bd90b90052004c7c39047006a3e1475e4f87806a3af479f91351ee6098402b809501de01f490e87369ef700d47c48ebc850b00d475e8f7b1e520a147c5882ba15a00d475e83ef10550a1601a8ebd00563e1c7b9805701de01f439b921b1f1600d475e80ef012a015c7d6901703f6411c039828522693eb62ab8fa7210a105c4154fa787ee0f227c3c0351d7a3e9c7c390b89f4f01b40fb80351d7a080c82382771f4b16140f84f8ba1723e2610590689f0f3cfc8238f8583fe41a27bdc0351d7a3dec7c1d017040a41a27c0c61f217d3dee83481f7006a3af410590b904aa3cba7bcc03b056e06ba7bac2a1071a0c027a1c4b1092d3d0609090e29e7705040854f2f8aae0712775c44f23d136be01e854f1b2a0adc3ef872b035d365622f83bc8f03158c0e34273a2f61b9201ac0351ee6057c7d18781208e019410b827307be36546318091210a010c01f90171e52063c04a90ad240e20ec0a68fc920d236b602e82b70ff9365684f90ad04e61e04823821700ca0fb41f090b908064212631c045080202423fdc563038909ce3c090471de242ec10b806502be3e8c1398f29007e02441fc83ff210a42b485c85690a861fea139c781208e085c90382dd00ca057c7d180351ee60254019827307fa20ec0488481008a010c0a69085202e3f241d6818f00ba0404883813884e71e048238ef1006a427c13983f9082e4212139c065107613ac0ae8273092d1fa612a81c48f0305743f490b918c642b43c0815f1f46019c2bb83ff08060f74048908509d6010c22f8497202e113c5a981f920d11fa66ca856d18c642b43c080351ee6017c0af8fa30fd2405c02190690f2242142b181c504aa3ca404a803302ba3f24080914c8fd315143f4856d0f0a20a42c84c638f02057c7d181f7043e086c85c9069202e15b47f6911f18c5283e02181c08f031e0484f83df006a3dcc02f815f1f4642b450790b90ada0f9c8428067008a02440fb821b20d2405c7f6877d21d2077c13584272175283e3c0882b8c42427a3fec03b075a040441f92148f030f7c85683ed07c242e491090848eb3183c85f440580ce3cba01ac063006a07dc2028f3b210910168348781006a1d6480b84052172283c7948445082e427a202c03503ee010c3c084050aae427c0e282550ff91e0601a81f700c60244021901720d21d6610381f921723cfc82340358f02087c85c8035210a1d641f18dac8eb300d48428daf105636b201ac3f9008a1e0410d9017043e42e45078f29006a15148348217208e3bac7d190ed02b642f47e482b900c206bc87587589dd71e04834821f217242b410d90171dd63fb43c2882918c60fb46d6c429213d1e0603190ad02be3e8c7a090b90806421401d8f430086405c2a79069056e06bc3c08755242a36b27a1c06301220f7c6d74403808a100c0484f419dd642b40af8fa30f2242140318f3b808a3cd61fc80909b5f018c6d790b9043e3cbe1ff80909dd7159c2b68831208d36be5078daf0ffa427a6d7c06307fa024410b821b202e411c8348daf1f463fb43c187dd0f7242b26d7c15b1f920184171917e941f00fc214909f1dd6283c10b821b208e405c2b68f2f210a0f8c6d74f2f9e5e0fb48564f2f8a8a15b4834858f105220b43c291291fda3e8c1fc90ed217a056c15c831305c63f22507c03f00c6024450783f92109283e797901700c600fc04883df1dd6283c6d790470ace20c2797c03f1ddb02747764eeb813a00fc77590171ddb095405e4eeb840e41a26d7c03d0a8a163c4148785035a08f48d54dad82ba3f226cac20120d1318e10d9017167b15142c84a0f8ada40044148827221243a485687b91f46056c83484a51f9120ae01f87fd882e3ca23f4cfed20d11d762b6820303bd1d1e02d8203246114865458a9109322a0a13dc27b0afe445a28fc027029e03b212dc38f060104ce08081328137026c032858504b6318c1fc8f3d07fe3d0c7a083df02be057479780db1fc213dc7a285178756062a12dc25b07fe318a288c7a10f39))) (q (q (ReplayFast.packedGroup 6 0x1cac198816702ca449c12f8d310eba38d401a8e1908523534077927507e63892425c0b714351cae3ae8e35125a37fc4258029007e01240238d0b1b5235b4104872b013e3892469c28d03151cae4968dff0fbe1cac4698de490971d7471a80351c32109c7208569125a37fc2a1816502ce02e48d48027085208f46e481971a9a36a402f826b007a07f4425492d809645da469c54f02ce06b47bc823d1ada011c05c475d806a188470c426987d23892060c03f012100d601a84370eba130426584350c1a38d41f68e24806b059c0b280351a62392c02580c100ce009c1fc875d1a9a058c46980bf21ea0244067827f1259030601a8d311c96012c3ae8d4d018236a466f8d0b005e03cc02b916d2352372490d807f1ef609a49448e40a35305940b3819900e6009a8b6c1f70eba03046d48437099613040fd8dc900e645b2725c437099637fc3ae8d4d018236a401a8d31098202fc8bb823d002600fc68580f307ca015c72581f703f637248b6c8490869392e2a7803d22da06b2425d26b03591d7601a8d31017e059c0b1806d050603b2060c0351a6209540248167018100d63ae80351a9a05940b3806d224e4a323aec84b1a1600ac07a803519be36a48d48e3507e208242a292791b92016c725875d00fd49e601a8d4d02ce058c035827701d949ce13b8d16a353105c6ff92730686029c198825f235149ce425921ba516342a8d4c84b1a1603d41fb9274a2df05940b39272806b00d4685884ba51a019c022927907f214b41e44035818a10dc26584c1086a3794425802b02ca4a2c72481f70426086401a8da91c6a1ce42a28785035e105c2f38fed055e37fc7228d6d009e11d40924e4984f2345a425cdc924364a2c01a916f012a03c402b8dc9109639047248d87250e46a4944c60d1c694a1e1718de49c93372402b9287251600d439b8e4921d248ec16e92889c9315b42b98e351c923dfc1fb928d882e37fa945c3ef1c494a2602b816502c601c40ab8495000602146f2484b84d615c442552879b92486e0ff8de481ab064490d90e903be076c06a851d02521c6a942c4e302ed4a0e6e482031c694a060b3816300c603b26a4c53f0406163a692c35f0dad345e0398fa499cb1e843e74ce199ca338407780f119f9338667080f31a4933966728d1701ea352293fc163031520fe41f8116a4fb14b401344018ab6011420083c8a4f705343488300a4f305940b38045004d49de37b86dea4eb02dc5104a01816e2802939c1970086009a938c6450c6540662719018a4df3dfc0b0526d829a0582935d0eb03bd49160269244a4d30b3c09252678ad61642932c2050101498e0ff8080a4c31cac292525f85ca2c9a6ccc4291a9933e667c8051008a33b267cccf90086366292ec4290009487626e921ca4b715e40f8525986ea0e7a3eac4d306d21f5292bc0b702d949560908160a4a7127c53c5251811a022c505524f946e127c51a524d8ab6156423b524b89de1a440aa84968f9b1ecc3e652498d9a16e62dc84cca48f136c36287aca48b0b3c90a52438baa173c29d52418c9a197c29d523989b2136c64d5237a43248ce88284fea4574864914d1050a01489e03c80fca447130c25e8496a43b05dc127c77109fd092e127831d049548661ad80af02d9485e1a791689cf339e480782031fa948562b081c8a41b169435e520b8d1213b4378520589d6050424b52038dfe1a247fd51ff8d123eaa8fcc06d07b947ce0f28302a3df1c148f1c5fb23c546ee34e91baa3d330f41848c66a3cb0e4435351e3872a1bca8efc39d23ab434c37351d38b0607ba8e7c2231031473622b810aa3930d9488551c38966125a8dec06b03d946ee0a68300a3730e0c27186e8a363103405251af8aba071284fc10d213d469e1ad90050c7a1dbc4319166a34b195416951a189e23f7a8cdc55d0385464e36286c31979462e0e6826ca30f070c2b0855d0dc545a6111824ca2cf172c369485d8c7a21728aec6ff0bf646528abc70b229b195436f41e983d246222ebc725101117462eb85d10a75451631a8fcea25b0ddc373512b861e2162892c3590c7a1b5285dc36b2175447e15082d4a2371d4436a51038cde049c18150f3873a43bc36b50ed824211ea42ec35910ba1b5286bc7b30ee942ee26890baa17f15fc0f750bd90ca1ba2229c45302151fc63b787f0a1771c3c83450b983660b4a435c1cd0dce21ac17850ad87ae14ea84fc63505a942160e682f0a0fb043416b50698bb2442a42fc85f0491411e1c08383158940661c186e721ae05da42ec85d0585405e2278476a0271efc436500b876a126c83e50098cea1b9a7ffcfff083940161aa80b7200704540b74fff8fca1daa7fac5610385215623b804f10a93fc6093866f0601399605b85cb1cca3bbc1028f089fdf155c0e14fd983860704293801303e13f263a787769f63117c01d910307793e1e1ff91248f3b179c15c8f8684f701ac13d475d8a8a00bc39c87370f0a43a43ab81af0eba0d54111856d00b61d7491d829506f209c43d4879c9f0300c491591c48cff00b4918867f013d118e23191689ee715b48ad42698a8a00bc2b680570e721cdc3c290e90eae06bc3ae923b052a0d5413182690f7a1e7c12641ab856e06aa794c5631ee53af689483128eb301342b082cf038d147e02583c6850b158c02883cc80071d6400140358056) (ReplayFast.packedGroup 6 0x17bc2fac5f50a75096e150825a9f6315ec2f7853a9f4b13ac21a45f7888a18922f8c5f10bee14ea7b9c0510171392e362913c9ab7139c6ad467b87e619ea6a4c56d1a9139161a990f29c83016c931482b80be20aa71ac3e71fc1132e1f384ca89f315a427c45418a82499a1fdc54d07f538961c891ba9c33115c9024d9584023dca3a3c367217106ae1f98746814300e40d54047808e02823c5c05b0f1500ee01d8d94853f065414f422d832608b2391c1930e451e660c987988f2f064c3cb4dff86b6495a6dcc4e31b7136861be8da099f30da467c4dfb86be05b2343c4f10d0d37961f491da88c700ec2314de186ba459a6c7c4f31b1d153e2af854e8ff701443fd483b80e620ea6eec0511ff937261c190d910ca138c6dc81750cde049c24b4dc5873e43dc92b4db987061b9a6d4c35f0ece437c0b5909f1f9d36961b481210cc20b526d0c4df2011366627483910de1364e27190d910ca05d417386e69b1f0e4c07581829b0f136c27f4d838e0e3f7a6bdc4d909fd34ae2fd86ff018534a66958d29099935b60aa91609ad30c341d14d6182ee3f2407d4d5b888e353621a84b50a1920fe04a8033107d350e27f8d31a2761b9a696c4f5072e1bc2685c145071e0bf267cc6550db933d62fc80c28d0f180c34386ec925b0e2c4968c850e0a33d41c5892d190a13a45014cf5871624b464284e9072a2fb41cb8ae914ca033c1b784b309a23224058835f02da1d9486c817702e613840938c83092e1a246434cf186be05b4676c76f10c61b5a66fc6890d71280e223850c8fb71f6c21a492d872e0e2c89b4899816205b23edc06d23091f5e34391e68ebb0e5c27a80c30de217cc8f3472b872e443a33fc37104460e6c19482df04d900de021821b006d19ee2a187db23b5153e027923e87ff0ffc91044cb840245fa238c64905a90fee15e81ae87ab0f540ef425d85c607820d8c6530dbd01a60348156835b00f42a781ac81ab012406a409f806a185401a809f08e209740d883fa84bb33d412e8d0688e3027c0fb80370c3609a40fb8013109211c2134c2691a0e33c41008cf488e31304265927308690cfe34e830684d309a419f43fb9bc208246c941b1841606c219fcde1040636e2134c20b03fe371212ec207041633b20d8cd07040a369206ac55d04ba071204fc15d02be185406a8043013e06c46f08da503f237120d8c1b1040e08046c741b19b2607f46dc409f807e010c022802903ee06c419f8d7b1ac2377400980451bae00a404f87d723fa3e94903826904ee0b742408d4300ba47c219fc013008601d40fb82071ab633e42a18da107ce3ec4240826883630cc419f82d11b0635a46f08da51a5a040415b8dfb0a9e35a425c84c708f23884909845f08e229243c180af036103560fb816502ce19ec6f080d51b4a07e41fd8dc48cf707dc0b2816701aa19ec10381fd07f636e233dc16502ce364c1008d8f07f70664032802684d33bc426584c11f4a20ec13b83fd086903560218036810f05940b3927c806f095c8d74035806e00d470c8269010e37fc06a8da9007a00dc1ef80351c320fec71a82090cf6020433f8d6d01aa36a401a8e19006e0fec71a8209010e37fc2a7803d07be059439c91090f0a0ef40d7875708b60abc8fd80b71a6119ee01a867b1c3119fe06a8da9006a386401b83fb1c6a082471280871bfe0f7c33f867b80ae366206ac0871bfe00dc1ef80351c3203540098029008601346858d6d07f6389471a87b90cf61f7c39f874700fa020c6e4805703ee3e9413b8d4c8cf703540218d0b009234c40778e4b1a99035601b80351c3203541fd8e3481ab00dc01a8e1901aa09a61fe8d0a81ab021c6ff85430b0e065c01b83df02ca059c01891a9004e389494180550cfe35b4040873922120ef48ed845b24d23912043c0351c320fd401bc0371b0e00dc33d82691bfe00dc00980870e56342c0178da90ac60f22043c2691bfe00dc043892d1a6203bc44c4087940600dc04380351c3209a46ff892d1a62025450181f70eba372401b80551a16379439b8cdf01a9379601b805500f5280e01b889904d237fc50180ef125a34c2501c75d006a386450186212505280e3ae80c51b9200d470c834306723794501842704f9379601a8e1919bf09ac66f4d8780da353266fc4271c8109a601b82691133019c685426984d237243aec073006d09a601b82690cf701c46c34269824e09a433d81cb006e015419c833f1bca0bf40ff82e3167245fc10e8e348cf709a401b8da903f6153c01880550026059471280810e7244243c283bd1b2a06bc22d867b1ad909a639582691a151cae03380378eba38d466f8dff006e0f9c71240378e5634c43ae8e3519be37fc87a8e4b1a9a02542a18037075a0d0c198916d1a1603bc93a889904be01340dd8d6d148e045408783bd00ae43228b6d0f519be37fc25c872b1a620d0c19884c70082010c71284791ada097c22f80b7175943d601a8e190852337c6ff872b1a621d7471a80351c320d0c0b2833102ce353487a83eb1a16109c013916f04be45b287accdf1bfe1cac698816502ce43d40778d0b012207dc10d815f1c4a37946d48daf1ad9337e3958d31006a38641a181650662059c893825f19be009c725842722db35340cc8dc906860ce4720827d04d622247bcc0af120d392e01a84291c31337e0228d0b0686)) (q (ReplayFast.packedGroup 6 0x58299fc5d90e1233e2997c351265d4cf69588182a65f0ddc9815325a5a61f2a973c1591b1d011e02384348dcb4b9c37252b586a247ea950c35102d94a3e275883aa17310dc07e4cdb8cb64ae23d4c65b0f0f048416b477786ce42e4168431d863a17ee1a892b4863b336c18e87a90bf64cbc5e4834f06d2195405793250f961ddc63d82a105aa0b4c84f819f0ed61e84123832307411dde9978bc9264a1f2c1a792a08bf7336c18e87a9265e17ec94787770f0e31ea997c6f722211ea618e8cdb0bf633741ca87a905421a2c712c301028a062a3d4c5fb18f21dde1b8932c863b336c2fd932f05420c7432a836905aa04343bb8c1b06a20dcc98147778dee1a2c8cb86de863b337460c83911c4a1a2c1b98ccf06020bfc0a281cb161e033c970877721b21ea43e4826d063a0e8299dd3010ebb030c2f6875ca67308dc94c52278876489a99ad0d9019e0ba42558176a6670d4499c5331a3ba22625b1cb631645205e1b8835122760e6a13dc81704f648828b9c0b1218d336e9989173266a336a947c6c90d8e33728b9d33126660a848b9928f0d8e0da499d933d03154bfe2fc92fea67b0e440b1814501860d2439585ed014545ce998933305420d9c94786c70bb21b74145864d0cbe45ca947c5fb26624a3c66e41e583ca342a99dcc1b21a22f2299cc37322fd45ce0c58163028a342c1c783490602160c119917303e14cde37c9110a6674cbc99893329b8b0d446e25335a626062a999d11119b54cc62fd8cdb0df23362997d279265b0d448bf532b96d2073460c532987464c9e3e593258ece4c8e1a88898a6430b6488e847ca63f2c8c0678aa2a63b055c0b0531ba622062a964c5a90d7d484e21d83b508413fc6903827c961b049c17e45fba592484c1a985fb06ee2c3415083a1071a1f243e590d910ca1d9c95f92f709c635a66dc8ff102e92c362fd92c92426062c1bb835307421f2c3b387c910ca4bcc6d0931125f117ee90985fb161a0a840f28d0b03152c3696483531ad231ec58690c8a633048415192f09ad3484c964818b1a5635a289ec247033e0b5a6b4d13d17892c361b892c08bf74b2490983531ad217ec86487670f960e841ba92bf162117ee1a985fb25fa4afc98c87670f960e841ba8b0ca6330d4c97b837522fd4b5e1ba92c0a3531f2c1d04d69a3522dac63d90c921ee35a28d4c18b1a564b5c8d4531782ba1cac0c55315833a4a5a989c5fb01854c261bb9308a623051c6c7530f88364122117c605045d4b2614192128f0f49fc3c352b3a5623fda909d21325660d4c987837725914c3e60d912f0f961d9c86452b3a4260d4c9598c1b256b0ddc8bf52b3a5664ad2986c6cd04660d22985c367037a196416952b386e64aca174d0d90f4a0ba43de527389c649ca946d28d01f54c2642b88631b261f4a983c5a30d75367e0a18d9ea60b018c04852a98d164aa2981d2c102d5484e2fc9212a60319642ce86bea55f06f432c82d6a4274abc90952ff89e21bca909d21310322df2909c35324254abe95a92af03154bf637f9194a55f0d9c1c882a10d92058c910814521f21a6c39592af03660b44398c119023a4ac224dc7310eed122e24d848aa5f7169414852f9a4322ef297bd21915714bd690c8b7ca5e748645cc52f1827a114a958c0e725614bbe09884e125db0e6c975d0db02e94b563d887a5039a0c3496a4b6395464b845b152e985261ef2973c32704ca0bc2917c37f02ed03a6074922e8e8f1d1c972c2d10c6a04341af92df02d54a9e07292a6a5c706ec08e82d6a5c3033c1bf9204a55f342c0a292af03e14b7e87d8fcea5bb485c96dc7a10ed54b661a9917ea5af2d9c1868c76a5ab4214193826ca5a71d9c0b552c987421f2c3b3921925914ace150835325654b461d092cf9b521f2a966cda90ee54b2e03781f0a5930d4c9098b7ca58f199416a52c58d161af289ec353227a31da961d2bf03154b0687b83a0a57f05146c752bda1b60e8295dc7cb07454ae616b87fb08f94ade047812702c14ad61a9927922ff45fc1d052b387421f2c1b38da8a56303840134817a46a205c957c06b0e5509ee13d881700de060a956d1450d754aae1508da8a55313c43784343867a0cbc1a182f6a54f037c01352a5854a18ca951c2d305aa01340e252a186e20e8294fc9150a754a7636b929ba3ce218a117c395244208bc0758d8f04fe48b413e5299881616f294bc2a3004d4a5627a815903054a4e8e78bf2a51f17e494742e984da0ba40b94ced86ba33b490c529186ba172c36b88610eda495a947c0c30315486e34d921aa51b1ccc3e8528b8ece37ea944c0eb03154a1e2c086a685ef43e417b8348a4f30dcc93c5283a1ee0e8a8d4c353235149f61e68406a4f30dc45f35273819e05da935c13102e549a629585270d4d498e85c82d8a47f01940f640a3814608ea910c4f5072e1bd290dc6950a753f862e58fe0a42745fc897520589c205da8fec37502ed47ee8bf839e90330d4c406881910c60c8c8f3c735074146ee1c78348a35f08cc2de47e980921fa28d4c3a322ff1f2c8bbc767113145be09884e102e945b6090847ca2cf21848b0c76d113144f61b890cca2771f2c887c767243143d690c876f10c62032879c2a1028a0c02864d219179142e619e825ea13f04340b55009833e092a7fec6850d1e14ea7f0c0b304993ec67d886249f93) (ReplayFast.packedGroup 6 0xc422ddc63505e915e638f8080898f4cd4188c76511310126147804885eb4b7c90c42e9a5b6091a14ec76f26d901260c2804880c702bc9af404980c60e14024836105420b440ac8d1726dd06961bf83811621018e03180c98716459a031c049008e032406291bd034a4bcc1bc82e9039a018c0af83ab26c109be051834880c701241b082d10526011c06480c5034a46f41d5806325e60de406282e9039a4d820d1c5590aa61892031c0c5034a4bcc1bc82e9039a0a7403a806301ee03b400a809105ea09bc1e781a285eb02bc5e441a386f249cc0d187730cea1d9c97c42df9cfe39bc1038e8684df02bc55c41a386f249cc3b987750ece1ecc97c813105e903261378049008e03240d292f306f20ba40d181ef0af248fc1d58e6c8347073416f8f471e723b14733820702ba3d3c79b861505ce3d447a982450d5e2f12064c04703464bcc1bc80c883472f9c60d837d0193011c98f8311217e4bcc06780cd0192068a188c635008e3ec216fc1cd1e8e081479c429d8e9a1d9c3a590d925ee49cc86441a597ce306c1be81a484df011c05f41a598362b2c97a91dd2509068e0c781cd161e2ae446f8b1125ee1b0c1af8223034606943b287bd0f4a0a6c14e934d04de1ca42f1852480930614024426998322df42e58f5e80930e9c8b385bb0ac2011c0e28015002603b4167804300920e9c16487fb033e0d8431a8fb1217e0c4413481f10a6214bc332823b05be0d2426384b908f10b7e26284b708f109a6023936f05fe053431586a11f6614bc11d82df04d21a3c6a2834885bf0b7c5b4468f84d23b2c6a0834886230e6438a831103e244d434786bc86230b7415782ff0d5e0c447ae8f331eae38d47ad431186221edc8848ec11d923b2c0578b1a9d9708040ff8e6a9d933cc47a48f4f0f723d32760cec11d9a3b243dc8eca8b77158402381c5002a004c076804300920e9c0cf863503da16ec7a591678e0e4bfa7a5cb671f6242fc97981cd1e8e3d2c31091668b77011c2b081c50086012400a801301da0b3c00b83a705921fec0cf819706c2192438a85bb24164c722ddc1ed0b7616fc30d86151ebe42fc979927d1d8e3d5c20b8f589ebf2df497a80af0ed61e8412545bb83da18d47d890bf25e616ec93e8f5f1d8e106c7ab4e6981ea39a2979d2f318f62b849bac76507024364939527d86f2459c174cb6916362a8c361835f2432088c1748764a2cf07347a7820b1ccd42fe0678b0f25ee2ae41af876b015e088c3d082468b7718842cb860d19c214ec0b086cd02ae0d242dd8fa49e973b147a580f51ccd3ec660c8b7d25ea1dbc4318de0870f17fc1c341e983d2062a3bbd0c501f907a60ac92cc829305240f44047808e0a3499f831d19391d1e27886f30de217fc90d43878c0649020b4c3670cbe176c36e413d816205a2023c13d008e0e1c1c9818a808f04f419a90bf06ce011c0d98746808f345c02343cb821a06061af816a808f0a2c9ab937517e604f419b8335217e0d9c5a5937d071e05fc0c08c59039a32749c1804704ae459c31a82d2808f04f419a930b26ae0d9c02392e305a60b5412a8121079611142d1927c808f04f419a930b066e4d5c1b386491f6209543bb82d10c46183c0234fb18cb619241b3825f03764e023bbc13d066e4d5c4c8833526164dfc85f80a71bf61dac3a78fb1086e11143bb80fca7074c2c1b3815f05a20b540dd825504ae192432d938193224dfc1e584451f62183c1e887989f633ec435e43cb991a32141e580b1076a3bda9bfc60d0b2e1e629bed37503154dee9b88772a6f31154341864925491e662e892990a751c863cc8720a6ef0d7c44c5375874e04f2302c60504f9467e1c184e3233e46e29b9c0eb04f904f6141813ca6e30d7c8bb536f85420bf29b6c8630da54dae4328da0a59b4ac43f342df8cde0a8416f931f15461a7480c8b6a96c7199416942dfa59a2d8a139c2df04e504f6146813c9ec337cc71f82071b6d39b67368f7104163d829b4c10d05a14d9e2ba86a2a6cb018c048801501d94d8e22c84cca6bf37ec86280f6a6bb118441f535b89c20e0c6d08131233d0b1e1638348a67b4ac41518348a6771ec43b2427386f20b941318272a56708cc94c51458c6a1aea3bbc079190904f60c5828b027a0a840a2935d1a1504f6145935b26ae0a2c5a58bf318b21ddc9ab90bf039a4cec64e8ca102c626441b391450376094495986230c1e21441518119027a4d7a428c4f32562060c21a814310a14ace8158e8d00f2082c64285a3208945169b084f313220d9c8a282d10232056408e933ca28b26441b3833d05461b640538dfb0eca1dbc43288631b42451464a92e325654d868158e8d040a3f6a99dd3571322327437f933a8eef4d5c1b38777037609444c893608eef4d5c4c890bf06ce057c16882d7067a18d48b38777007e4d828b3c35f0b7e459c369536182c605740af87e725620a8c9afc10b098a0d229aec3010b0607c403587e6a6b707b48de806f0fcd4d66150868b05fd474e2ef86f2a17f4d5c1468c9e8ddf42fc8e986eea6af0e6418e53558d1634b2878c39321e14d4e348815506014d4627583910d3a4d0a9a7c4190dad4d3611585e104dd4d2e1cb93498dfe4bfa13dc4f5072e09ea9a3c7cb225d4cae9958c78a68b0d4c36a53438bf21bd2909cab924e62df25dacbb5175e02c49095341842a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ef61b281b0a7771f2473f53b989d637229dbc34d069e2e2a372c6c50dc94ed61a683a0a7671a0c34685d0a2cb16048b253b1898a042a9d7c22306aa1e6a9d6c37526594eae14a83711ea21f3417853a986d60d229d3d0d70ee5484e909816aa74b435c3a642c386ae0b0c8dd53a38046007c076539f872213c49cf85ff0de9072e1938293039609b29d0c68923814e7e278853b2436180c37a469d8d3a4702401c4b110053ce61bb8f388fb31af43ec86be8cf715a433d500b8cea402a95dc30925754e76010801701754e6e3b3813aa6630d441d042c58c6a0b1209dc357113104de1af837f2661002e09d800b026d43d61a890f4a7331d9c8dd50fba37643ec8925397874243dc8dd531f8ece4c7a9cac1450fcd4e3e1af938ea28b19bc8a25393a6e221a29c8c0b101f14e3e434886f271b435c3e9538b8d221af20d8c4d303610b0e08a82c2a71300fc05d5387854e0c029c2c37106ee31ea9c1c21f0d754df686c88651ebe46e4062937ca703090c3de52c186e2495e1ad92c124ad4dfe32986b8a6fb177c13e517b828a1caa120c24122f54dee31586a2a6db16fc8e45331a66249ca8b0d1610f454d862bb853aa2ff0d5c8bf50cba1960e8246ec4370b7e23729abc6530d7d4d5632986daa6a70dcc6e2534d8df233d2288c6f726a90ace15b82b30a22091a98ec35526394aa61c892a8a27744ec1d153358dfe4d5298fc7cb03b1435e1af90d6a63b1d943b587bd0f424bee19382b1048d4be610e86bea5ef043c0898728a5eb1f149b652f38aae071a96fd3311ebd4b6e0a68d1708fd4a8e30a86bca50b18d435c527d829a13ac8e052778aaa11f2913c5af0e4148960b58feb24270af47e751d38cae1afa8ddc357022a05aa42ec11510b945be1bd916ea363006c00980baa34337243b2516b857a3e328b3c20920cd1e060288780a27b1da43d782bea1af1d9c86f816b05763f3a179c13109c20bcc86b8174a26b0dc488d51018aa6199a87ac30923f5439e1a9911aa19b4334613830f18b14336185830d18650b0e88082c2a193195c29d429d86be0a746fd4f598046006405d4f498df24c4a124cf031d2203bc7ac4049869e0922023c049050e011a798c5a50d7d0c7632a8e64808f3d2418e8f31008e1c2464e4047863a2d2c0238ba5015e3cc490c876b0e9e327491386551cca321285fc04f05a142b67b28f1501de3a8a84fc2d5009a0b4a83ec20504954026271838302e93ece1b4866109a61b8a6c9c3831b253ec601f87ec9ebf0e0c9424f5384023a327a8c37107353d3631a907c9e97155c2a982d69e633cc47a4c289009114d629a852f0d4d06fe0df82d69e73439c3744f37846a46c2799d0d705dd0716168817d03893cc6023831d174a43d464f46658cca1ba2797c6cd22d53b363b28dfe82a7054c0a7802685d70df42718db905d605d2764c3690caa49da760c5f9086939fe1a783a08397072c17e4e67886a102c8564d83871e4d4a6b4c4e3070643644328d6882fb0b442b082d4821305f40844bb5854246ea2ebc2d30aba4a8a26bc0b30b96092a0f4c5a30c4901260f480490bae2ed46c183690df239fc1ad80af04463b0476482930542135c86887bd0d8a32826c1cbb50bae07a41b480490dba16fc7668e7e976b175c733460990ca36e22ebc1e906d2012438886dd0dbe16fc25885d71d9a2ed43048d829d9b0d6c05782231cdf4864126d2db04992ed62eb804903d20da438886dd0baa173c2df87d5008e2f241c08bb50ee606149094bb5808e24543b387e1027a2ed408682d5054a0f4429d45d7809207a41b487110dbe12c40238b7d015e48643b2876b21b21e840c285d7183617e46c145d7809207a41b487110dbe1b742df804716fa24dc25a84b10baa2b2c271838302ee03142eb900905a5175e1528fc90c3610d20f4d35703d107661bb83a083af07640eb85d68dcb0de443287b10dca1ef23cac223048d09a63b6879483d301240238269193e2fcc5d286c306ba486405782230eca1dac3d08247033e0b5c08e81191cde0b4c195899103d13b2e34583009cdf0a4c15087bd06f23162134c0c904d139962d186be84d30d841348e65030a39ba760c35b0eca1e7c84f913c9cdf012402381a51d820d6c1118ecb05260a847374ecb815e3b261ad82d305aa067c174909e9d83011c5e24e658e2a09a41b08049008e061473281a505260a84760835b044639be76490c9162239bc3b24ec986b61b14188c7bd06213b060d28bc717924dec909426984d2305a732c2d305aa047435f85a51e5d09a602380490e2a2df460c80bf04d2067c16b815f0d7e18542d28e651645399e18e8bf28093399c024831d0caa327273fc047063a2e92736c35106ee4332733c0490c6a011c18e8c9f05ea2e9246ed2fb0c491a3e2c086a28093061402444d786f20e0463d404980921a3c7368e7f09ae237473344d78dfa0e2c11180cf062209c61bf90d90f4a05dc13884d723a539fe3478e6d0cbe19341b08711074e0a3c0d282230d8e0d6c05792190eca1dac86c87a50e9e1e8412682470b7e442c25884b5097243e473f8aa3244e2bdc760826d03f603da760c0c51f92111421a4e7f819e49cc13680f703f62daa737d0d9266a49cc63d4e6d8caa305a733c6fd070e46823d9c2a124491c7e1c592fe8d1f011c32a8bc48ccb1db4436431186b6) (ReplayFast.packedGroup 6 0x3a8c1058b6ea86b10fc9fb54338522508ca01822121c25082a18c3690dc550be20383d10dea0f320bdc02702f6042a9f5d3eb10d950b66988500a8570d449815429a17a2042a0dc4db22594b065d984db0a02204c86f90cb18d70d44a0d4bb399162ecc9608c6aa72b0e3c9ca4b43a5022d0aa13c2d7284a05643f35425866a0cac16954239cea35b441d542186d212d420686e31b3e0b3c0b0541f86b6507626d941b86ee452a128c60f04a150261bb8e4aa37b01ac8de4251a8121c541289136a83310f49fb541786be2ea299ec37724ad094699e8250a763065c0cd86d8a62b0b6494ac1850e312ed61f5906c8e0f058c5da42d98bb23eca128d4090e2a13dc0c5817902fe039c075816328121c54a0b836705b213dc30f8623051650048de825105be501494a87071bea33fc70b83eb11ed094607380e1032e06ec128873110a24c549d85417a8121c5430f913701d60a44a01929483b30d4c0ec54158aba1772a09c43914f90a8e22b82a2a8230dcc73f540f88722882a06c4390e9146f68de82f91f11502e3b68dfea813502438883690d8e13dc0c581630e0d502608384f707561c62a03c14d26dd501621c843d14154b1e96389e8a80344741e2913f0abe0b5a8e3c559238e17729fcc5530aae0b4a9fbc43914f14d8e33a8c96a51302c453842d985b20a1c14785a709ee4a2473a8221032e062c94ac73108b14a260c582a108b2342c0cc8730a5030ddc94d4f3b86a2454a6a1d2571785335690c8abe829f01440a7489b99aa126466546f5803210c61b492410dc50b6644d82831a2e0d9c21882d90e121c5430f806d088a13dc203818b01c2116498a81190e62449c16982df0c6a4fda218c2d90c3e0f3c218842d088a13dc44d836705064fec0b186f5080d226e16c871509ee4a2414842d98c3e18641e8806d088a041c27b82d88e67136c6a142d98756062c38c86a902c605fc07580e106d243e4148873104a21ccc94b93150466490416c473386d243e420383690096053c12f823324811c1e0c5817f08b243e439846f58e12005c027805109aa0b441a082a526c5041e31184f10bf21bd408387070dfe13dc21a84c3096a062c1cb9221252a4fe439546f58dea0a1c14581070df21c1c37f9401280a4a0410d821700ea031436484f7031605e40af83972632022c79d82d7256218d487c834b11361ccc07d88ae8e671d2c3a6874f0e661e9486f87cf102a1b54280893d1332246c4bf84ab0cfd226e21c843d11355016083870709ee4cf40c55403832e066411054018dea041c38384f7031605e40479254a7ff45bc4c653f791de23fc9fb88f4956337fc5584f3b85420e4417e42a385463cea9fec37507411bd638384f70dea062a336c3510cd94fee00a801301d91bd631185f924420e5c08386ff09e21bd421a92950e56130c25a93f98b0212540a2847b0c9e1a9a37ac1070dea4fe44189305024600fc38380eb27f60d9c14853fb8e0e0b4419e86d905214fe699e8106a0c310f45324749887a29ea37ac1070bf2039c07586f524420e5c37f817902424cf4046874926de14e4830533d82421162987d30f20b5498e6ff8ba6a1973f3c6444fe39352127c4dc4fd398ba45bc64c4e7186a2432a571c7671bfd1bd62788e7505f20e4437a4aa595e22b8c55241078c461c1c37f85f909ee041c30f8e709d2b0dcc92b4e7780ce010c04847718ee205d2738c18b072e488494a872b1fee16040ae81451efe1a9c203862b050a0b5a127c4dd049e05d2083c70709ee041c0c5483180864c12317cb93246e295216fc62f1ce220c40fe820905bd39c6317820b04020b7a418ce7104063f2a317c62f106207e410282de906340840fd8e948c5f3f8c7e981ff1ced11660bc816084a3058c1b390f904a206ec99e414f86ce012c0279262820f17e491083970df21bfc364858101ce058c27b84d50bd24fc431783dd20c21164083814f26de20c40b053f786e64a6a9fac5f909e24d441c883dd0d361bd29f9c5710f2120f641e8c96a7e3123c2f453ef869e0d4c48d53eda2de295294bd0f9252e0d229f5c7c70a0143be87783a2a7d34f8c9f3c3cf27cb494c54153e389ee14829f0c4dd0a012d8e0cb819d16c54f7e31a929b86a64a6c9a24b07960e12645804b638a7214b45b153d7991e127c6434ae3861a2b8a782cf0520ae105c825521d86fe4872963c80d13f94a1e8e78ab0a10b0dcc8978e7f157941861e792869eb70de4842483d8932323a28cc2d50c5614623a4c17925620a8c229451982fa4b1a004d3d720c23d6c28c80090e9220f29eec34f06a628aa946d28d07454f6e21a84451efd4f6626c8486a7af3d6c74980ef1e094f568dd936da3ba45ba9aac01d002604920b9c37f02e5432632390c8a27b134c9aa4b1186ee0dd4588409f89724db404f42ef822a44f48dd4173a1b21ec43de817304c60bba9e9c295275d4f461e4847ca79f4e8c29d4069a79e01a2866d0cd167e2cbc1848b4aa79f008400e80eca79b0c3c64e53cb89e2109c7ef42ad855a0d229e4c5db0ca21b729e3c32b0dbd18c631882ac85e70a541bd82f2a0070d5c80153c583422d2a9e1c5590cd54c7632d8f8a85674c74159816ea783049c8c4477781621ddc44c52f583fa3a926b0c0cf1ac149ce1c0927285630d5411f82b905624bd28cdcff523361b729dfc2950585)) (q (ReplayFast.packedGroup 6 0x3412687c4271a1d00b610e821b03ee00b46848cf319d6344c2b684a50b0243a49f4882719f6456c682402d8d9a13241a384bf096e065c0168dc71af2374402c858122ca4fa42b08dbf1b9e46dc6e1942d0e7100b602d8d750ace160471e8d8b094a1e3c87491ad104e00b41f98e2ea36f0fac8db4d7580b61b34365819727d214ec29e85611aea50cc2b6805b04ba16446bf8d891b0250b441454339aea37f471d942f8062020439c8e23285b44246f24d759aea37f472ac3e91c4535d61f983eb1bf100b67d1808122f234dc0168e5504aa49146ba54298a7e1632a13c2e505da35f2a11c6751bda37441718d8aa84350846fc83e31c2550861f383ed1be9505e2138df4a81f160424a86aaa7d70fe41e453e98d9a1b2c0cb85630a7508560328043042a02422a5c55f2195117622e854b0c854f262b6859087ab15b41ea417386ea0d3414a839b02e61f229dec37509ba452a8abc36909a2455a9d8c7cb0fa24ce63b390df0f8e4c568a08fce89271694249526f85c62512835c04f20bb01140b0406982f201a2249d05d0926013c02283df24dd124e82e80190b3a15d4358862120d63e1c34184931f9208cc733853b0c2a18049fd81850521475e2308b2ca0bb1ac4202905d0c4241ae8358ea11d660f84755506ba0d60fbc1f49074a0d741fc1f29094a0bb16741ef83c891e723cc47a830911e13e9e358905d1f4e0ffc74b4fa7a0d601d482e91d71f4d41ae82e83f71efd4176358905520ba185420a906aa0bb188482e5171a2e206ba978c10d25830ddc1a99302a3ab12646bd503386ee137c8ea81d89f7b3ef41719032a52b1d9c0c0526b89b64fac896525b86560cb47bf883b05f949560fc8e82a49f12ec286522f89b650b290ec83b228b1a4490350ed86ca1b72865c4cf21c5419638a8e64a0c306048ee8174a04b136c1a985011022204c43290df225a451436a4f8b85423e2a805c70d23913d7638693bc9e6f1c2489e4f0586ae05aa035c06b24b53ade1c0873296df0d445b74ead86d64f2274dc37b24d53a1e08d92f087f700e41fd47ab81c63cda300c601267119fe3d5867e9d0b0df45f04b6586a22d92735c4db285213fa66dc37706e60dc45f54cc19d360f8c7564cbf86b605b2635c12119b52ece195830096df0d6ca0b41bb83760b425b2c25902d90a8e08c82a296bf136c26e84d916152c862af83cc963b033c90e48d3819e48ba415c4bf0f33132421a474989ee234a37ac07107b91a9600d8013017119ee90c8b1c8c3b161429d4009801213dc28b4251981612646094239841207ec81b417b847216f2004c60f02f6094400486a50c32187c311828b050620aca119401037a187433d87490dea23dc24f88f88cf7094400484f302f61a9430f862305160a0ca1186191056500430e8435081a0b7c0cb82550376367c0b082cf0cf61e6459082011d06397420b8e8096433a947318e871d6e39ac078826b249d1e667488e8f082e397a33dc67b041607fc8209037082a40ba33dc79904064094813867b20351e6681090591eba419413580f3249d187630e82df04aa3c143cc8ead04023a123ccc20b03fe40ea30ed4050c391d263a48b5309322d523a4c49f093a2d7a37ad37907ae08ca0dec6590379053e0a783c6837b06f42b242338a7608cc3cc46a589e611141e885a3086a101c20594270cb61d220bdc009020e13dc98a818504a213cc0bd800909ee041c38c85d90c3e188c1458283086a508c25a9431098650049ca86f505be1a941eb937b23391a963528b6516c22d645b7900b16811bd60cb81bb28411876847908b1eca3a8c81a906d04d60fac590460789b6452a218c4db18d505ee12884f30012041c27b844507a210d425a840b081a06141b387190bb210c437a80bb276100260bd80090c0e18743058bb28c3b0024303817b04a220ac30e8bb3a2623dfc92a48558a4e0f72415c4f30cb610d43a4c12107b5181e12884f3001205ec303810709ee4a52303cfb30cc2134c30b8607086a130c42a83da82f700242798251020e13dc222817b0cb604841ed860f08690f6e26184b508f505ee0c2844509e61c647d9866109a6181c21a84c321d9002630c825109e6183c30f8623001250bca008709075610d4261810727d218d432486590d5a05ec1c98287257e481c7f8919d067a0cbc1ed8cc109b61d249608501093e12744098da9197d1d263a4849f093a10fc53f47498e924a0483043db817e3c1441583db09b613fc40990df08721d249a290ca87b70f6c5d9482ba1163a8c105882a87b710fca09417b89e610d4206840b0992130c0b18291284608eca01822121c214ec16782c9059a0f6c0bd8348a7d350042798435081a102c26486bb0cde3dfc2c087e71b1e0cd4195836f071e50941489423213e4fa416a81f7037202f4086853b26f250cc66084db0dce21a443687670f8e140421e940f286f0d6c0b54cc19766127c24e8cc0a86720ac21e8733282520ae847908b20da3c547b28ea3206a0fac415542f89e610d420583d1080e509e14294270c92196429d801907994fa60b1940321f20e4c148400984a213cc307861f0c4610d425a840b09ee041c1d587192862197ca178171272a50cc13082872622002426d93e927ae13fc409876724c54fa626d83771e764fa421e943586a2452a004c0bf11362ecc00494352116) (ReplayFast.packedGroup 6 0x1e4488482570a8214fc0f081971046082c2c78827105e43a48d683d51c0a15840da83130a2636fa1eac41b0ac638b42b083d48ac70784018820b0f7239048db80570ac634d47768d508ac700040cb85610eb2158a411c0011bb2377c6f587b90eb2358a12bc2550a820ff4407879103c218d4884862304ad1e462b485ad0a7e07840008829106e163c6a4820b0f2236f2407c6231a291e468fa8d1687fb00041fe4563836a357a2a0c1b70a82109c000861b1c02390c2b483fd1a1a00c42b18e0103c20004713880f1c8e1d643c88d6e901f471487f915a8ac7186c000856307fb0ff473b425584aa077470d4255901e37d420d82551a4d203e6fa80bf1a4e203c36686c72829203e20d8e1a9017106469141dd8d9a1b1c2ae81dc81ab389c06a8d288d1f000472380d51a6919f60008415082e18766b780d51a31168612a80be87ab000426484bf096e131430d83d48b1b2d6c5a9863d16550f5671387e907a9158e6f3820b1a19150630d8e368a2707fc8ba43d5883634a212bce0d1c66476c72b41e187be00040f08e7704ad07860f081b707be0f5488e8dfc87ab07841ef83f3223a37e2167c2e51681095e0f083df223a33ea0f0c1e107ce0fac1ef8d05000239da10dd2f70a4907860db83df0002395473b8d08836f065c2ab8002836b1b34365861c8003084c00041058d961b242c186a080d31b2c364868e805b33fc1f68d04800300b4082800100d208746e381b5036e38f412b8051059e086c0f08d6a859f07dc71e91750f1e46b412a8d2f005644741ef8e4084af06dc6fe803103ee38f48ba878f235a016c6bc421ba48a1aea0f0c80f0f6a38ec1579214836f12fc0db8197096e1b34264834722c9077612b85dc836f149c2b085631bfa016c0fb86cb0d923dfc24a83df0d560b740db923b0ae238e430792c8836f00c48d141b5843a01a40008105005a07dc36686cb0d92065c0db93e91bfa0eb429d853d0aba15840da8e371c76077424a86a083bb371c0c8833b0d8e0d0417f8e3d0ae60b948ba86270ec631f45cd85c30a4906de2c08001043a371c0348105005a132425f833b06820bfc71e82e5050e38fc311860f1c2e38e45f48a5f04d603d46a58d2f02f21f6a040d1e9190d01a6000821b043a3422001c6cd0d964d82000c105005a086c0fb833b0682000c0408cf319f615b42a181b70002017c67381e105fe344c172858d0436344c2a1856d03ee1b2c3638829104e4424874884503ba098403484810cfa341431383e70f2234441de8ce90ac20b3a0f0c21b0d9a13241a384bf096e065c8b284290aba33fc20a8d0c836f086c2b681f70d961b240db882721d2021491d8d1305ba503a0dbc21b1b2a3412040c003020a00b40fb8197010236fc02d856d036e45d4874882710460fc46fa94290c3638020dbc6cb0d92382418984950b023dfc29e86ab07be0b740f0408183ee0fac06c81f7020a02041f5854307aa46b441793c9036d0f560fb810501020f540dbcdcf1bca370a040c3eb0a8600c40fb86cd0d961b1c2b085130ad616444148827105e442487491ad23b245d422d866b036e06cc2ee8dcb0836020468e805723063502289c56107d6150c36684c90d960d1c25f84b7032e14ec8b285670b2220bc8d68512859f116c167866a8a2737441eac05b236d0c4e36684c9068e12fc25b91651c1106ae41785928007158c10d81050d9a13241a384bf096e065c0018cf322ca344c1728d1527d2159c10d81f7051618646ee8d0d055e50a475e882c800706ac08285630d9a13241a384bf096e065c8b2800304ae377430c82af1baa1ed472d40039b96000c713805b07e6208a0d5c1f7020a00b49f4857d097e158c0cb84b70d9a13241a3916500e214fc2b38313035616346e68dc3104e20bc2d683f3106a46b47d180831a3a3f446e080f31a8205e48fa9184862714fc9f485671ba23944717805b07e6472c1ea882f04d646b46a98fa31a6e095404e8f72835746cc8ba4105805a086c0fb8cf71b7a0c4c6ec93e90afa37a42bb8de300e201440cb8513104e20bc87491ad0f1635146ef83f30356358c0828027013a3e8c6904513a7d215dc6f185131a92379c30c8df286271b3436581970626378c2ab9360862736f40cb802d043633dc02d83131bda15cc0fb83eb1f064002189c1f70d9a13243658347097e12dc3648f7f092a16048b283df0d561a8429e85a105ba07846f1402d843607dc10e802d19ee36f46f1805b0ada0c4c6f6880b0a8237646c590009f07016c6c5c82f235a46da405c3eb1bb215062c093e88627086c0168cf71b7a016c6be821d1bc607dc8da878f21d246b441383130a2615046f592452462358a189c21d005a378c0fb821b19ee095c6f383130a270fcc6ef43138a7e36f46be91b521d2209c9e4402d843a07dc01685130626371c02d91750f1e46b44058dfd006235e672a8080901707dc10e8dc722ea1e3c8d6880b043a371c02d81f704aa34bc015807b01de03d46a584291c2d0c4e189802c9aeb0fcc6e143138a2607dc14583130b260fc41f58d75101637d43118e0c9017202c6ee4d759b823e0c6df4313904e20b441790e9225246b48ba8d7900b20b9c18991b7055e37746df480b855e1ed23c6c57d27d2505a289c21d043634246798ceb03ee46d487488270f1a202c172856d04361634289867d090a))) (q (q (ReplayFast.packedGroup 6 0x30468a820506660d04719807b1cb6056c72b82d30d720ae4313895f0f6a07746ea8e0d0aaa06d20adc553000601ec72d80c11a2a37cc7198069000236dc0cc8dd505ca1ed44b782b707d235dc7d78e0c80f701a46f980011b6e1b343658333068215d40ad859d0d5e124c29d8e5705a60ae44a640698182345403d8e3f00d206640da80011b6e37cc017820505ba1e7472b855f1c1a0fac41d833b0d8e1b241a0814d1b1a0c0406c86910e7632ec65c912925020c5203dc069033206d46f980011b6e030468a8205005e154c2aa8e571c1a179c3c187dd1bca38ca034c33b06820bfc7bf82fc80ab0cec1a0805500e601c417e405580e6015400f8df30d9a13241a384bf096e375403d8e5b00e201a48b28d8d1c66167435f855f05c638fc2658e0c80f701c46f980011b6e030468a8205005e375402a80850f1e46b4172807b07b236346ea8055000236dc017818f068a12fc19d806d1aae060c0798e1f084e394c13e826b124e2b0c5f2812b018e1c920adc6cb0d924d9a060cdf3000236dc1ff856b0b1a1fb46ea80c1043e38fc2b68e3307ce38342008e4d02b650a2060c0670b1a37cc0008db706660d04060882701211fb62c68df3000236dc19983411f62085c3f688279a7a01046bb82d1056e02c4502458d87fe37cc000858d1b6d15ae1ff8df3000236dc2b5858d83ee3d840fc8dd51f62019430a8c631a9515ae6f980011b6e0ccc1a0856b1baa085c3f680411aee0b447d6456b87fe15ac3108e3e8ad7209c6f944778a4e1a821ffcdf300020ffc23b8f611c7e23dc72d856b0b1923de70f86cd0d96209c6ea81991f62160c29d8d3d1a92156c20b8e0c904f00046db85450ada16440adc829104e1e148748fed094a35dc0ad8d8c8b1b00046db85450b2220a43c28fed02be35da23bc3ff1be600046db86cd0d960ccc25b86c70682131410f8d4f1baa07e447b8d511cb615d429d855327f2155472b84770b19354619d83410cde0bfc8af4d4f9f6218546a443ff9c3e0ffc70683e11c650ffe70f83ff1c7e0fb47194d4b9c1a393420d8d3c9a93393470f84191a79351e1ba8e709a8b44bc86d92729a831b1c388809f069134de19e832f05a134d60d0824a9a6734cc69a8f15082a3c3a69ac419083641b2699d08d1e42105c83c4d2f86ee4cc23e9c30f0fa51f8e3f787e2855b0ddc26d82ac9a4f361c8a38d209a4744146c34d2186a20bea68ec4db0a99346637e8fde9a1f1c3467c4cffa21e204a673c20b040e39f25a9c7151093168c35e48458e5a1b5a41acef903fa3c5a415c3730741208e1b4914c903f48a46ff42ad86a6454a11dc23b0559203e37b92a890170d449de47f18c6a1cfa3f4c7e510291f7e8a3839e8f732b8c409479183fa3dc23c6c37f1ac11d6686c88d28ea30e3c879473f86d6176436e46fb86d641a2347d1bb0fe211a233ec375260518b60ba91dd237518ae38887d48c3b0a841c88eca8b430d643a891248b1f0e1417e458ba20a140a2bec3770e65159e18783a28ac70c347a8455d87224d622a6c43d0a01152609390c08a87196c8b6454189a213a437d850c8a7f19ac35f4513852a2172231c4d108bb139428643fd82ba3efa1eac31326ed0ef60c981950f350c4e0588ffe85f70ddc1cf425786be1d9c86f8255a69e37ea0f0c62b246a0bec35386ab0d5a44420eec54d007a45c422e41b781de01ea06cc059005e499206ac6611f1501fe23c91d108f5016e01e83bc807716048df403187f24472000c00127d20f4488e8001800200ec21b80311a2e01cc1ea4031806206dc01d80d90062035401d81e100b636fc6a4882721d210646918eed1a8e1e2c701860f1c19016e12b8031836e035401d81e10d9a1b2c0cb81dd1c0238dc01884171a660954721857d0a76158472383131b9615b4101805b1dda353c079807f235a20bc8bc431383ba095472180011c9109560ee803b04aa372c0008d170bbe10dc13b425583ba00ec70084171a6606dc71b80d5006207841018f7b1dda353a06ac1b704aa0c4c06a81dd1a1903560ee80d50b4234ca06ac0d507fa105c01d43fd8d9a1b2c0cb8e011c0615742fa40d581aa077470040d58ad200ec0f080010a86162c4149109082e03543dc83fd0d1e1d6430e40d58002132425f84b7098a03521fec1e10ad200ec2a1858b10524424231815f0cf90c4e12a81dd1c6d095601d82550626036412b8e03032e1b2c366857d0a76158470281e1000212dc2628df908ee3bc46df8dd90402207c6bf815b1bb20ccc1a08d6502fa0aec8eb43d5909209de13b882a862700ec20a8cfa84ab09542b4803b0b5a0784000825709f2209c41a83131a8e3bb440543138bca09841358d171b7d095e20a803a84ab00ec06cc4151bf900ee12a80d9007606dc1fe8d08807703640db8dfd0076378c0ff8dc71c4606dc0008d1704ee352c02b8197036a158471d803103c237943ef873f00fa03bc2d08d2e807703640db8dfd04aa15040188549036e07840008de304ae371c02d8e231c823e0439c8e3b221215843ac841b00761fa476d4257836e078400081971a2e06d413b85611a9638ec02b942e81b3095c06c878d1c05036612b825501b20ff468740d984ae09542138de9041638a40f080010d9a1b2c0cb80d90ac21d6429d8d710ace18b206cce291c9e03646f2425784aa0ff42b48541101e) (ReplayFast.packedGroup 6 0x1aea016c19900b1008601e80010d960ccc36383410042157c7d782d10ccd008601e802d00020d0419982d3187a0aec02780690332008402d806f21c9016e016800106820ccc1698c3d0d9232ec02a84bf0676131402d8497060232c46338675061637b202dc02d097e00041a0833305a630f415d810d0d8e32e43648cbb00aa07dc03484c5020a345c6c7807315f1008601e802d00020d0419982d3187a0aec027810d0d8e32e43648cbb00d2066425f833b098a00840ac92cd15f2016c08280739b921d940c0405b867600b425f86c919760d042628497060232c49ad8c6680ab00f40348199036a157c016803900020d0419982d30b0e015435d8c3d0576131441d84bf02b2125a02ac039007a01a40cc81b50abe00041a0833305a620ec02d802d00aa12fc36386c9098a3dfc0398b2b187e30f462086911cea363c13f8ad3170e372442b880c80e73dfc41d8199036a157c0398593105e46b403d8d89057235f203dc2bb00f6020c15c815f1a21020e15d815f19ed01ee01791ec80e7000424086c71b2e36c403984a1100206aa039c63d19721a4463483ab0612322202dc0390002368c6ef8207007a00b403481990b0e0ccc36086c70d920d040da883b0ab6157c71382d31c5a132c6208b2b187e30f436886bb0d2219bc7bf8e75184a36046c7827f06fa0b845698b87048236e201ec02d00d2066401c80550002016c6d18ddf1bf206d401e8739105201cc7bf8d8101b20b3a039c0011b46377c103854524ce38ba01ec0011b4600f46ef82070a8a1e140d784cb0ab2389c20a86231c25016e016806900720154000805b1b3600046cb883b090209e4677820b0b2620b44179115235a128c8db808300ae10f492e8d3e80b701a4016803900aa0ffc10385870b2620a441791090f0a46b413c8199036a14f4039883b0b0a000430c86230c1e159403d8287222e016c67d80d9029a35fa02dc33b0d8e0d0401e805b035e116c157927b0cd10ffe6ec86190c46379c20a8dda859f09e4682402d80aa00e403482790c4600b213cc623059d01a601c858700aa00041a28333068215a4034822104f200b420084f907fe12dc6778d051a220f9c67d855f1f5e185c8fb82d119d23434671825f0ad512de000834509920ccc25f84b7068213141f983eb1b4638b46fc855f1f5e185c8fb82d11ace389c12f8d290ad70adc1228b1889f3377c1f98cf6880335d467943ff80020d04199863505a6161c110856906760ffc67782b908023dfc17e8ceb05c62c9a1ffc00106820ccc31a82d30ad20fcc6d1802f0996179c1ff877d1efe43a42528d8084f300e42c3800100d208842b48b5904f2043401c8587000201a411086c90ad22d743638b5b00aa1c549608b4685cb18d4940427980aa00e42b48587000201a411086c716b60d0419982d116560aec31a85910676131425b858d05fe2ce43648b5d06fa1c545a3830921cd01a602a80010c32188c2ca828b0c2246ac0348d1b000a10646d5406980aa18642ca828b0c2200e42b5815f2356183c27c856d0ad2151459e88290f0a0a2c04584b7098a00041a0833305a20cec363806902ba11e47fc82fd05ca06bca1382bb0b1a09e46f644f9800236f46c88dcb1b9a13e441487851fda15d2308c61100a915ae311856a8c2312fc311860f0f31165602a8623007215a40008333097e0cec1a0859528420eac022930502ba057c0c182d103161c4c2c882bb1661165602a80390ad216543898b588b2b15a4000833306820eac0ae815f0d52165416886ad05762caa2b4c0010c2215a46cb46118002081c1008d908b2b1b245ae833b06820bf459c84bf098a125ca118b548b231b2c25b86c7098a199c334855f08f116363568669231a11e22bac15f1abd15aea10804502be01a22b4c20703fa36f201cc0550c3e00e2265cddf057238b21ffc34106760bfc6ef8dc307fe38ba200cd13000233bc67b833b068233cc17f83ff83f2497a1cec6b322010aee000839d1b2e36c415d8d5c873b35cc15c82bd1ac50d1e65e8c4121f632b218ad0fb15e909e613c82e305ce3742172cc25172a31848d38c6884f336046ac8daf1afd00e602a80391a120b9402a803904f2371c00082211bc6369c684820506760d046a88e3d1efe361417e8f8484f300046d38d09005e378c102819904f2361418a80d90e721e1431185e71c2e38ec0da855f0ab237f420a8e36862b3424172c6231c2e0fbc7114279833200046d38d09005e378c102818f06660d047bf81b51c7a14f4711827907d20fbc6fe8e170abe156c30882d31c761aec71b8e390572179c31389610ade16b493042799bc6388c0008da706660d0413c8dfd0abe0b4c71d86bb057230f213cc0011b4e08146d781591ad500e60008da71bc6015419983410c460eac0af815d05a235ac01c82b704f20b3e10b8ef100f509e66c280011b4e378c19d86c70d920d0417e8dc703f20b8c6158c2918460ddc3ce929a84ef458c1ce415ba5161f2a060d3af0f9500b601683f107e6384a03dc2771a2d01a625b84c50b2901662af81b480ab00046db8df301823454102805500d201ec71f854502b63dfc7198d8d07e6016406c825d235a375441791810b2215a413c8e5282b701ec72d86bd00f601a4060815b240e07761438e7482b737cc0008db71a2a08146ea8221059d01ee6f980011b6e)) (q (ReplayFast.packedGroup 6 0xdc448987bd0b5e09fc0eb893090030c3c39088012506430a400c30f21f621e43618351033206340ce81970226043c4008fe7056a0e8c3e487cb0ece437c6fd8d25105a342c44f8971243202a41b887bd0b5e074a416d0d910f2063446b837509ba26240bb87bd00c2098c04a8243244d200618782bd21de4d12390c199032e3f2c8b5902683a707340e987208d4304bc4e9895b21f626d219fc37506ee0dc447289e3067e25fa333c63511490aee8e1850c8573276c4af90fb137104be15c812f0576276c470852d0a72199c1a883a125361f2c400876711e50aee15c89db033204bc15c882f0656501c0c388cb032e08fe1a883a1047e4a6a15cc187033204bc05d86110e263d6415c92031196065c47f86a1105a25fc18682ba8d43260c18686a091ff23fc4f188e9117225ec48148ff86a2065c362882d11ca25fc48d88b511fe486414387670eda24f43e580cf0cfd0ae60cc819b033a065c145836705a2097c0af86150d7a0b7c3448903105a23fa097c2b9025e1c1429985391ff6479497f48e186ea061c470487d86ce20a23acc19d032e484215cc12f1406007c011818701da1c0439c423f8c6a1f2c15c82d6825f08fc0978351033206743ac89cd117221f40c3872711d2138444c876521b24b840ba93c1128125ee2d2828b2806247c03a828700c6033c4a0487d8a6614e43558983061a240c389920c8eb304bc3ac80bb032e20b6940863525e20b5a40bc7cb03b11d6605d8351033206744e489e309be0ddc0c388e5102e1d64416832b06ce0bf448d812702ea1dcc3b39219116920b605d8351033a065c168810d02d6182630487648eb3278c4e4935b12fd08fe09780bb033a065c0c387270eb208fc4e688e909c221f4416812702ea41843b9810d0ece0b4445c83672432247a43ec19701761d6411f89cd030e23a42708727033a260c09886a120c20d9c9b4482d832e02ec11f8199033a4dbc8c4832b12820b4408681810eca436497088b88eb3061c39380bb06a227244f188e509be4bb40938759026225fa3acc197033206749b79189065624f4168810d02d61d943ac88b4902f137c0cc819d032e19bc33a897f06060bfc093832b02ea0b443b9810d25a508fe1bb8351047d1a864c1891f102e22e215dcdc5123508fe88d8f4d0575086e3e487cb0f7a1d9c11f8cbe825f14cc29c86a112f6277c1bb89c509be2b0c26f89db10fa0ddc1a8818d030e238492c92ed1c8a446c15d8b650f92049c097854721b2219441681771b7246e44af80950ce619c42d6821a9587276c0cc819d06060bfc093832b071e20bc470895f274e05d24bdc9df13b627144bd86752065280e27491ee93af0d4c89a498989ba4bb2416c199033a065c9b7832b105925be24c9152929b1cd40ec48f787220bfa429c16310a50cfe1c78199033a055419f48cb86ea0dc446548f38302229608690ca90bb136c37448538d920e5c87c484599ea247a41fc1270b1d20be0ce8197105b0b440908b62905306740cb92e505a520064ed880112bd209e1858fea900318f44dc47ed8332065c0028ef91e063b8476b82b724dd0e261c4836521f11f764bf881912191ed60cc819d10a502ee05d8025003204943ccc4cf0f071c4c347477186120e8a39dd2950f9502ee0c4873b0d6602ec4cc88b5030e23941ba917e86b3026c0b04173a1be1d9c1ac87b481771cec359852d003214e4011871302e622542738a030176133c058866b131218f408a8edc82e71c4c361873b032e1dc40c3887f0fba22e4274808323c622444448295061205cc42e81270262227c2ca88a48ee31c4c39d81970fba1e0c1ba87708f071c4c3cc84e90106478c3c1837106e624923eec35903b21f2c3b390df0f6b435c9124799830e23a23c1c71306b2020c9bb87670f960e6c184818711951dc69bb87130e760d64359852d0a721d9c3e581d907360c3c27384470a1a133c33586bf0b4a23cc04189028e771acc44689630312061c4a5835126ee4b5c46347398bf2356a2c7c199033a163a396cdb912cd1c9e1ba837711d10c1e0cc819d071e055434883068da3133c28646cd933a0c244c146c186160c3c4b546b38e161a66268868f888e483a30bd3ff12d518460a6847e8c0713840cc819d22de05d458689448bff194c87145f59be643e22f3c8e5072624f22cac4ed2741164e0cc81970b4e08822c6c8e92182275a2bac32b05f90bce18482f28ad7173c2b586f3096212f4885832f0b7915ae1958337221612d42de4569a4361c9a2a2c699048113e618493be899719847a044c9808e29da262c543223a1ea225fc6c30f5912de20e84ad08cd128e21e93bc89430dd42e5833288d3154c88640d981b21bc2200c6990d2614ea1ffd0d31a410d0626e88d2867702bc737433386a64a72167c4db0e5a44920fac499089a13f40fa846885770d449928d208573043494a42798b5244c2120c4ed0dd906de221920e836b045434741af8c0617fc29d41ab811a022401341058dbe12c425c86f121f21f5a06cc57b221616d437040838d16366203dc5b50be900ae02b802b036d01ce07b90c502d901be42b886121b21db40bb8069830220fc6fd405b86821b1c199800105a219aa02cc4dd0ee213f202ac4ed0d121bb201ec04527d500e626d8844805b01141e3402180aa07dc01e80690072161c010802d243a) (q (ReplayFast.packedGroup 6 0x53a119cfc904650c6e18d92fa8a930d747f0434587221d1a1a1c3450685149637f875c897313b420086f081b30d941c586fd01b2346224dc6f70361100e1c5870324150e263ef84fe86c7066c0ce86c907160d221acc6c727510cfe0ce819723490ca61a8837509ba202c1d080f121b90c1e1a89396831b02c40c641cf839e098e1b5819b032e17647ac825e839f006401180b9039d079626d922a839f1b1c13181e507560d940e783a721f212e48e4861b05124e8c670423f8df24bfa0f2c30703ca13d41cb823f04c6500c37c860d0de50c1e116818a83cb08fc0f28263033a065c058830706d20b4c33094030caa164c310843d1fc63c52183c287060e0d6c21e8307067e26744a5892924322084362838104461db40628329052a4e544b5433f83320674114860712ce371468586cc860f243c16ec229265908fe0f28263045a1b1c148818b02c60e4c7a490f906d208fa168c377256908fe058843d047e06640ce81971a160b7c16886211e0508fe47a823f06ee240a0f2c22d008e24544ad80b305ba26440cc819d03160c1c47d81e51b8a0c24685897683cb06741b8837312ee079449b43079bfe1dac3d0835503420c3c12383231b890b76116819b033a0d941d3828f1a8223ea131c15f05ba01d4116826301620c1c07e843d0876023c4d343078e9a1d9c183921912110c1e9cd874c85bb01d4116815f04c602c416e88fb11e20d5c21e877685bb057c131815d0d8e0b741d58365074e027c87c42dd8332007c0ce8197052246241688ef51dca07f478386150c42100c78487ed082a3c02168c6c112960c344a24263833a065c904423f91f623d44768903069e181a116c70f0d3108a61bb837312810756268910b0c36483a0e9d173264507468ab80ba839f058c3638388831b0d04067849a82e71264127412b825e274a04cc35f26060af494d4097864604ac1148097013205cc0c682dd06be05b43b290d910ca073c487898d1252185c4678da1045e26720e7c1cf03a20a0449941d186c6219486c8e9b0502230c4298da11281073e1448906831b0d7c0c6816d0eca43640e8896b131a13640bb8721119d06364ca8919050224ea0b9c6cf032e08fc5b2412b86461b3c0c6819703a605cc0e78723045a1c940ea805f04c604ac168823f847e0c3c01242d186be1b3c0c6839f22361f2c31a84830ece0094861810d0eb22462095c12b121a0d7c367887d06b200943e9886282571b3c0cb823f0255098e131896b131a24a426c89950e42233c3da81770cde1a2c3bc899d10da1b9a131c1d1051a24620e8c1d1120e243439087b5117e19bc3459019123d07461408199033a24941c2872105fe230c337868b203225020e7c1d302e60c8c0c6826504c6073c0e880110e521d54183833f05a20a344c642d1867e05cc14682d086b306347e7887d09062512168c4d906460d6446781770ee61d9c86f8181021a0634168894b1f9e120e31d86390a490b460ce819706ce0b421acc72112d50cfe486890f070a06640ce89190e42163c17f88bf024e1a2c8cf891e860f0d7c0c6930306664a6c2a385250c7218dc08b417386460d7c1d8887102e61f2414683a110ed074e191818d03a607341d8887310e205cc3e482ad050221da156c35f04ff0c341cf41738d860ebc43d84d90f8104ae0cc861103320674095868b11ed04ae3908025025e0d44393812b074223a45af872706a2065c3e487cb0fa243643b390df0f8e16340bb90c32426140409380c5021a10dc1ac412b804a1c84393938f16be1b0c1a88199033606740cb941b0dd219bc99887c90f9643643b390df21ae430c6fd9213268a349415a80a70f7a090c17f83030f6a05cc7e5832b024e1b6413290c1155501be9c7941a804b009422d812f12b6258c4af82ad00de204440990d90ece437c8619345021a18d4183895509b221d40c68721118e0dd40bb90c100ba04ac034406f855a116c19f827f0c6a01bc9a2433f8332043486187210eca184446390d910ca25541ba90c10c0635ec24283910e5909fe15686c306a209fc0b687650ede436443183071a4a255426c8d7b0a021c8446390c10822120c3e04307860e113c8718691118e12c42a4849684ff0ab422d835100de09fc692406f90ea06640c6885721b21c8430888c712aa0dd426e817721820174095806e855b0d444a2837125360e8419993030c6a1f2c3e8810d0ece437c3e38dfb04ff09fc1568954857312746bd42ad89b24d3c280427f84fe231c20c93e084ff14b40a38161007a11f2012c2b90a5a14e4335835103321a8401289bd12c646ec3b387cb102647544e4833f073e0c24308897e804b009400c812504fe25441a88801118e1c844a28371260620044638721128a0dc41a882ad22360e7c23093b11a4e13644b38955105b0e5c3448ff708664882156c801118e1c844a2837106a20c3447883a10fa21f1c94d91d508c20ab44aa8967028e1a249c1816090030d441ba84dd27620e8213fc0250032049413f472183320674685427fa1f606640ce880111f209fc86b83090ee6204c4b886111a1626c446b8d7b093a430495b89a084ff43ec40088f906a206640ce872104fe49647a888d71a1625c213fd0fb10f21b0c1a88199031a06743e487cb0ece437c8618dfb268a3494089810f0c7618e415a882d1a16227c4b892190152) (ReplayFast.packedGroup 6 0x18ea29cc0190ad106ae00c81aa80f7006403d41af803206ba200c019080100ee00c803a800700640014233803208ca29bc0190e61054e00c81528a6700646cf452d80324eca292c019273d0e1e00c8386898300644284449803216321b7c0191f910d8e00c92cc868b00641a240e9803203a219fc01925610ce600c92a685bb006429242b58032486a158c0190dc109ce00c87d684cb00642e84263803217c212fc0191ff9095600c9112848b00649214229803249020eac019229d074600c853a804f0064013419b8efe0fea0ccc34d2839065e0838cf4825f39e4097904103f63ad2097c20903fa3a22095c33909821bca087c30f1b8902f605b92dd1bfd02ee08080330e4102e64018822804b07e48224023a0ce40ac0fe8fea803f0d7440685cb10bd00660128289050602e4487828711ea225405d801f0a6e14b40cc8019032e008c2ee80bd0b9602cc7778f2b1dfa187c0fe8f24817302e4012810f01760a0c00f83530bfa04bc39383a10f96437c3e48199033604ac0ea937d071a07443ee41d59032247a0e8c86521b217f4097872706a61b0c1308f5f1b7246e417580c70ade1ef42d985e5106e20643cb412f8332066c1c993728257203445f410f804a02e405d8283117222140ec87cb21be203205cc0250512280c05c40bb804a007c05d91110dfe276a05dc01f13c60094144801f133204ac0128289003e26641bb8283123639fc3e488650332066c26d86e90bbe02ec9be827d01d6239205dc0250512007c4cc828327de22d413084a30bcd02e60c580eb0332066c1ca860481330d7c3bb4097a51a4e9407d4025817602e41468025012e0e5c9a48994812f02e4145828d004a23d44948895017614dc299852d0a72065c9e788cf019e025c0e6896b0722062c27387050de63d143068790812f0a340cc8f550e0a062a012c0bb01720a2c146823d003e04bc0c5885306ce009445a933312790096012812f03160e5c1a88199032e1b0c0e88889110622ac1b9912f25360ccc9818099115e1f2408982b5021e1bfc90587bd1fb616bc04b41d1804a04bc0c58cf50dfe23f41879328817702e414680bb133a0b7445c40bb81720744146801f13320d7c44a819b032e3d6444c80b10ece33c440985bf1a3a097c4c88367017626520e8c229265a007c45a888906a644bc3e587d10ece437c3e3812f1156136c0e7c2550a01067626784490a1902e600f85370a6614b40cc8539039e4f3c0e883ab074e0ea40ea8263116a221443f88890d860d741bf80b906c6067487c88b91baa09cc1358891107e467a05cc6c3110a00640cb80231b6637bc05c8d3910520914446426383a20ea41d383ab0032008c131826521f202e47bc8d3884cb06646ea82b11be607e414788ee84c7073c29c852d0a6e14cc9e781d107560e9c1d481d5003e033c47291cf117d07566aa8d5721f107460e7801f0a7214b429b8533279e0064011818b017204bc4678895121e24a40679219015e3b3c3b2870521b249cc4ce41cf839e07440b1801f0032008c45a899912360eac1d383a921f202e40578d3c83a3073c0c29291121d073e00f839927de0a440e881cf03aa098c1328cf51171099600f81d503a24fbc1cc8291039e098c868884483ab07440e783990522007c9f7893d19ea08a44a083a109b607543e485df2179098e1b983a10f92219426d86e90bbe075413288b483ab0ccca0e85bf086e18942d285a7115e10fc4d441d1803e04bc455893721a224520e7c4f7003e073c0e883ab0dfe007c0ea93ef04c622d44f18265887a5072131c01f075607549f786ff04520e843e590df04c620344424263803e0eac0ea93ef0dfe08a41d087cb21be10f4406941d123d075644a8999121e473c49441d18756007c38c81070e8207441b6885283a3007c43f88cf11ca206445f41cf8a6e14cc29685391156274c49b91cf253d06761d583a7075217d200fc1cf003e22ba0bfd0d910ca40248818db8803f007c1d381cf03a222ac44a836f0332062c1a88393071e05fc1cb8889112222e419f86c509b622340ce83a3052a3ce43e487bd04ce09947a3401f84c60a1c14781cf051622143a386c70032066c00f8023033a0da494b927f0e1e07520cec895033206744468309112222bc685872c8e8f073c44a93531111098e0e7826303a222ba131c747039e220c0cd819d04c60e9c6a042638e8e1b1c93f90f904c6062a3a3c1cf110600640cb802307520dac1b48895110a02e4446830f034202dc77242638726098c1484745a28a47021e1c2890f324c6a026c7fb009a11f2043c46f0786021a396c0bb03151ca61c1837b18fd1c8e080805d0e351c8602e80950e891b3615391cc8d971a14154830088a3134c32987091e6e17542e786df0d6a0cb42cb84510a751b062ce91d28d431ae424986be8c0f13b4303469d8d2249f234cd309268919fe32d8e65098918ee37f92fd0d1617b42f990c90d71163e1a6858e84bb018412e463986f24b5202dc6cb00b5185e0b190f083c3160c0f04607829a1a7219fc369067d1176267845c8c07133c0db456b8df215aa2ffc4d30bfd164e267901681ab0da406a4343866e0d0a041c70101050ac60008db6848b091415842b386b60aca139c26b04e5075e0c881d686431f4433f41cb8642072a2c7c30927550976100825c8b1b13ac733414fa242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f7e06281270cde202a3cbc0d909b60ec41d79247102614043ef80d907620ebc92387cb1a5d1d1606c84d909b6273a390c0d907620ebc36284db095d1c0606c92a912da26042018f5d020a25d44b989470932107a2dbc2a924e113c69bc8cf90caa0914233c68d0d7104163638ec919f20da432a84b3096217542e7810504e60cd431986ed0be6091218ec0d9063a26cc4a9849d0caa39944d1431d81b2126424f8957063a269220fd1bb022a1da43f78466836b03644e089cf093206d420f8920836b0ec439f933f0c6a06d44b4441f875a0ebc05b8dff0ed61da43f287ef083e119c2df811519f225a2260c0190baa173c246c68d0d060742179c44f27710ac61b784c081b303d406c89d90562264c24684e309be237c4e1931105e622b2246c0f50562264c1a880d913b20ddc362870087ff0ffc896447f829a11fc9478744870f0ec41d78796856303d445683af076203d406c89d90d8a0ac43e08765008e04ec4ae42b181ea03644ec84e31089036607a89d101ea1c844ea86f7107e123407a872113aa1bdc15889c3070e237c06c89b727aa257432a86b8891b03d415889c3070e237c27083b10cde1a2c2468978870f03d4390934d13a90bce999893881b303d439089d509a60364179434586a24bba179c6f9278e4bfa0d7c32f2531036607a872113aa13c406c89930cba19844ae864b035e13c407a82b113861c844ea86f9269a1bb41a288df0cde0bca158c0f50e42275437c885109da03d43788241066a0cac1c58395132624e415880f50e42275436f84b30c661b7407a872113aa16fc05e89170bb606ba158c0f5056226dc42884ed0de20e2c4c98ee912f2090439089d50c6a13e41c3895c856303d442884ed0de20cac120872113aa134c36f910b0cba192c03d412b8d921bcc095832b056213342db910a90a303d434489d08ad717b42b547218e4203d44288939045e4a4448b485181ea03244c98373265a22b2390c0f513a203d446f872109c2480c4e1472181ea03243908992908b061446f483fa55225e2179c2f312f11236098916f22861232417c4390a0120a646c849f11a9208e21b880ba4463e92400d12f11891fe64e7849913811fd64e3849913751de61d883af20260e0c3bc47ed914e126445047eb91b6126446c47e3931e12644c547df887a225a233c3ad0762119a3eec5f30a891f5e1d883af09ba11023e9c70d0dee267a3e1c5f300a91ed61cb8ff68f5b1be47fd438987620ebc27f838910220c7c3e0438987620ebc1c483250881036626980d88e4f13c406c4313883a1f8c23340f583120c4c07a8727133e225c1ea899b088e150207ac189062603d44c3843b112d1c9e0c486c5062603d44c38187112e234421d84e3075a0ec41d780b10e4d0f561d683af07a91e5e7f481808f2306144754667a1be1d9c0c086671f9d1dfe27291c08ef3110c398c4851b710c4e18980f50e62480c3bc47558792164a398c31301ea0fd638284e90bf23fec2238d4d0b0247e2189c44706261cc4267870f241d0c4e0c380f506261dfc36183b1075e1e5c27183f4862726b418988b68e63061c07a87910eaa1eb436280f507620ebc1a8879709c61f043b2885721864c8c23087310daa22da3aac75501ea1eb64d1831311411d563c887ad07621b141d787b509c61f043b2871326460ec41d686c5075e1f043f584650c6a1d9407a91bb1bfe223c3aa88868f6b03d43cbc79711a91eb607a87788f2f0c4c440479181ea1dfe4d7831311751de64d588b1062710ec1894777911e248c06788c88ebb0f1c1e2801310a91d560a7907e8e8f1a4446640f58e8e03d40c3872d11cd1d1e3aa87470bf61d5407a875d0e8e03d40c3932314061d9c9a388c48ebb061c47547598542360a3aac0f5030e22023a3c18901ea061c4684313875a0ebc18993228e7719bc00c473187620ebc3e08765217637fc44340f581ea1cb6268870f036d1c9e3e1841c88870ec41d784af0ef605d21fcc4e30dd503d607a872708861c841fc444387f2138c22193ad1175110e1fc83750e0a110c301932d1141110e1a9929b0742118439d43f98d860ec41d78189112e110c27083f88e4f062445b93ad133510161d883af095e1dec3b7817701e205b207ac0f5080a0f3c1ba932d114d1c861ba83530d861c061d883af23ce12ba221c4af0ede4dda202c18907f30f3c4c743f5929a12ba1e5c4e90e02143207ac72109c20f2c3b383ad07620ebc3d686c3063e37dc45b816d07ea0fe470880f51a050f2e0c484e107621dcc3e587f522de122424381270cde0f2c4c0889312da234c4938fab03b226121e5c773010606241d883af0796279445b899b0d8a3d7c46984af127e1dbc2218f7523e64a844b2890101e20c3c82b43cb87620ebc36184af0f7e1dbc43092ad0b5210141e58160880b0234202472189c20ec41d789dd0d8612bc3b7937711611b861d8813109121fe43bd916e8c7713c49a1417d854205f412f8f888673193c0e841838672060a2fac047152509de1bb86c504460d3c13b41ffa0ce3aec0ff90448be334742f3d105027517761d783b10f5901b603688248ba350949b745b39896330c31e8cd8810b07e404245af89b61374582458d8a02136c26e8b148993132461d4569a07e0bb47e2445186a6507200cc01908a1036600c80d88973006425c453b8032) (ReplayFast.packedGroup 6 0xebc34581330f821d9424d8fab1002239a099c0070e4223ac1d686c311ce1bdc70583f70d7904ae00388e3000e1c8490188ea801b001c07a88d106a2036400688db0256239c09987cb0fa21d9c86f87c725424d3c2814133800e238c003800d11b604ac47380f511a21c8447591ff1001003600380f511a21c8406c8523001a0ec428e84d91af60e2440888130fe61d9c24493d921860b9c0998761109a19e2095c00701b20904095800701ea234406c850310261d9c861810d0bfe238a095c0070e4223ac37c800711b2107c464836901b204ac2818241879e10e446a412b800e03d4468872111d6107c46483ad0762204c3b380dd21861194086863511c60b5419a920a81eb032400387210f2100c606c843d07a9001e06c80310fae1b0c00388b7000e036401887d70d8610144cd84dd09fe204486c923706822474140893e810b0c948a94031810a036426e83b1075e00c409586c306be12bc3df85dd0ede21844098fcf228203d4064898a825700c4042800701b226fc24c89dd2406272a018c00700621b0c09589dd000e272c9018084825700c4361800701b2137409590d91022140421e88b6825700c4361800701b212744d689dd064a021426e83ad02ea45bc093848513020e4434586cb1c0e0efc2924031810a001c06c84dd07620ebc25787bf0ef6218409580310c6a3f3c120916f13ba260434586570c8e1492120c3af0762036426e87bf10c204ac01886351f9e12bc3bd8085000e272c12090c1024e16544ee4241800e0ebc1d880d909ba1efc430812b006218d47e780850192266a095c0d909ba0ebc1d884af0ede001c08683871e0a04844b2403181b21374003847d02560c641ab835f08862594093816100621e1a095c0d909ba0ebc1d884af0ede1efc43080070256349444c88b68257036426e83af076212bc3b7816d0bba204c20c850081eb0ebc1d880d909ba12bc39a93fc810b001c06c84dd0e420ec41d789e50d860d7c25787bf0bba1dbc4308813039d01ee01e8160800f001c042844f09a603d418e84ed068a493419886df0c9601ec120854502550cc6276832b06621bcc92484b8868b13b422784d30d8e1b6c885865d06560cc425c85b90de50c7607a872113c21c8404287d512d20d5c0038f5d0bfe267c086867c81eb1c8437c870913c102160b880f5010a0d1439087d3132e1bf411f408581b2021471887d6810b036426e80850bba204c18e8500872b157c1e24085800e036404289bb093e0f3c4d5423f8e422782042c72101b208fc1d68e0b09021c84291800d0a3a482c3448ee9072a396473a86771ba60a144278db50ec602146f8431d800e05c406c80f503160c74201843d11610c7639080d9047f270424f83cf135d001e06c8007047e1fd418f86f7063a10143f187ed279610f470e440582e203d41a2c39903150c7618e80d909ba0ec41d784af0e6a4ff406c84dd0bba204c280831d000e08fc3fa831f0dee1b3c3f6840506f61c0218ec00701b208fc3fa831f0dee0d5c18e431f8e421fe406c423f863e03644e3872113c213741d883af097612bc11f8325066a0e2c1c8899712fa0d141848da512c112ee18f89c70e4227843bd916f12fa0e4411fc721047e278224dc65309a61bdc24d913d06560d2c0b5810d08fa11ec2ad84bb0de21bcc2da8272863f05c400741178e123d74390899f064a194c0d887d525920dac4b48905021e2482007cf5d01ea062a003c0d90e421f5c3bc800708b603643eb831f09ba13fc19288110fe61b3c39085230762147428a86e127b219e442388410c7e003c4f0877722a6265a007c6531c55001e06c87d7063e137427f88130ece05ac06e88110fe61b3c3908523076214743cb86e127b219e442387531082001c8dd89c11376203c4b940078a460eb400780070762145408b864108c91e5e3908779939e271c37b8e308eef1bf4718472181b20ec41d786c509b6110439087770ef2271c1d883af01b2491c43487771b7219bc3b99009024e46e426d88130a023d7c06285df10451dde3cb80d907620ebc9238813030a34744404747a3723d7c8048db90bbe1f7a390c8530f2e036426d83b1075e491c40985010d8a11040c287210e8e20a41c18405113a127c45047478f2e06143bb885307620ebc06c924710d21b1426d84410cde36e437387eb06fa1d1a3bbcb530f2d1c863cb8721030a1c3406c83b1075e136c923877310d20c641ab835b0dce19bc35c86551192242c7af82810eed1c861d783b101b2136c36287bf10c21c846928853248e204c22089bf23aa127c4e583cf13591c86429879701b2136c1d883af248e1b1422087bf10c221a442f86351f9e1c8442a89bf0632127c373884513591c862df879701b2136c1d883af248e204c28087210ede06146878d1d08721064440816d07060d5c428894e90bf16fc3cb885f0e1a43b242fc8530f2e03641d883af0d8a136c3df88610e421dbc92388130e2a419435089a3135a0d7c98a48538f2e036426d83b1075e491c40985010d8a1efc43087210ede3d74429816d269e215642f88e70706215242fc1850f2d215606c84db07620ebc92388130a021b1420288b690a71e5c7ae80d907620ebc26d924710d20c641ab835f0dce2594337865b0e2a1ae2428c79707620ebc06c924710d2136c37388458cde2d4a41fc5970489)) (q (ReplayFast.packedGroup 6 0x10861848a0685b70a3407c4281830a03e2089c1010272044c14040f9825608b407c41b186d606c207cc18b05b600340238c49192a04ac9a68cd106ee03e460782831b1e2ef40a28dc5061231ca07cd3230ece1f2c0238c49269a3344666870906ee1b143b5874f0eca1e94058834d07360c24639838f272a051406286cb01f2072c21d87bd195e088c73283d1177a194411942739d5a09ca1a2c49f076a13f43f4842085b70d1416d800d063310f421842db868a04ac006852301620c6416d449b9e92062a18cd3371786351c867849b16150b6e006812b05b64d3418c8d428a4704ac006852305060b6a291d34d05064ccc60a43458256003421e8345193648e42f8922b18622e8c99f8c968a3b0a8430b9395028a0e3c8de8d0a868b04ac9a6818a85b70d14996428185b600420f4c5db0ba60742095c1e902560a040c48c9885030034095851d03d304ac09bc281001a333c09b8289178248643b290d918260d040c28b08826f04ac66782811782003464c81371cda335a09bc00d02560a045e0813703d234ac66941e983d22c2228ed32d06ea061c5844281851a0a02244c35702d90a061418280866344149914281825604dc64c418d8682436440884dd0a9904de0958c1326660032095c18d031206340958a030a3a00340c38489265904ae0c6812b030e0d14291412b8256326c5f8818d001a061c09b8aec825700340c68bf1192e4ddc095876b17461e84198412b8e0a04aa0c6c28107320632291d32d00190a060c585230a8a003414092d909374afc24d42818a8a34ac141828086330ddc18c4545831a062c006932d06ee0dcc1b88c1517ca4cd4608418d831a0a24291452587220ec2291c18d0a3b0a0c9488ba28a2b14043fb880c89db12bc68e44bb8b76419225cc43f245505f61b38163054205141c79395261a14dc0be4325a3ba4862105c20b1ea50636006818d030a0a341928c0f239e2ef2192c0c9087a12bc68e8b0b182a02c40678324895f4dc4409418d801a32545f8843d095e063457644af992a325c00693770ece204c68e934b19350f56271837506a60ccc94d83a10b8a17043e48865225a46e42b7862707a9128e2d286b687ab179441c83d489370ddc1b88c7489130ddc1ba8b0a800f001c3914483800e120a034c00700d1110e0038578883f001c97b41d7800e075a202c00726b90046003801087ef001c38d43d5800e20121d8c00710110ebe00391e0875b001c4034391800e1c921c4c0070e390e1e1188152868b0dd41b98ac88663088c2a443298c9219641b74325a18e37ea18fc391063b1c1497f431986e63052175c2951eb50a069488bbe84834cec7ad423f800e0d741c185011c962044409886521be36e46f086d70c4e15bc2a385c3103907a61a784a2836b1bfc0da41cf8652351a099c1a1104d04ae22381b4810b172c05e400d810a00344fb934b15150216042800d13ee2a3c26d8187151102160428a89001a061c4fb40d986e6452a042c08502561c245454085810a04ac37f8a8a810b2a3c06c8a25151a0d7c1418a3907020214534823f04ae46a2095c00d13ee04ac09981cf050628e20e7c1cf151a04cc37d84d314fe17641c08241086e10e453a8281149646ec3b288650dd2177c0f48a8a85031cfc2ec81690c9a0dbc11985990c4909060e78a8d02661bec2698a7f0bb2140440987672376292c67c8a8a839f073c547800d19ea27da11fc37306be452a0e7c35f010a29a4a0e808514d210e453a825710d244b43378849151504ce00689f7144a02145348133151e3a549898a3882670214534933d144904ae67a8a8e810b00340c289f6801b04ac00690bb0265003604284dd151204ac0068705088e2a2c0dacffb0bf21a043438265046616743124085951a06d4544835f001a280c51c837f010a29a495e800d140628e41bf870502ee031439c41b589ee04ce00681710192062a095c08514d20dd492b8a24810b0324006c007025629a40428a39151e138c1c188a306a250ac1d087c90f964364432876720123d7c374816d0202034c06882670066045c006412b851a021451c8a2502563a54534412b810a28e45128223151e0e0c362835b1bfe1d941d387bd022e0a4c6b48a5a822f0e0c36290d910ca0bac3de40f586c20a846d48030817707047fa804c810b2a3c1c18085144a02ec544818901e902ee27b8171017503d692b8a6881b34a4454640bb8512062a042c00704c20e0c451828114d20d441d087c90f9643643b390091ebe4a8405d90c280631dcc4348db9201219bc09387b2801b441c8f84007801a021400388b1269a00c44ee4085847e0036006872101b20ec41d7812b0e8a021418f84410d86279438481b4810b0034390812b139e1d1407a899f06a2001c06c83b1075e021424e89af022e1f043e483a106e60dc44a192bf1309045e00687210d86045c4f2412b8e42003400380f5133e4c444a19333117502161a880d907620ebc0428440820b1bdc082400f8eca204442b81ce801b4d2c003c00701b20ec41d7800d0256236c3f584d911c604cc3e487c10d86003c4734133800e0364006812b11b6127446a88e30fd603d446883510e4223ac09988cd1ea20c2418688c9117a1ea432d81b32592230437b929111cd04ce00380d9001a04ac46d849d11aa238c26c87eb01ea234439088eb0762) (ReplayFast.packedGroup 6 0xf3c3118e7527ae10f40a78fbf0bfe10c4836447389a6132a218cc57076a31521bed30126f20df4346823286fb1ae435e86590b2e08ca1a3c37106e628c20ddc4f7031606ec005807b07fe13dc1a3818a83770a0c0dd416982d21cfc32682ce83770df4222837d086213dc0c581bb00164f940cb862308e619bc2be8a9888e713dc005818b02aa051c8598e750ad2297a1bec3cf06fa10c40dd93e527ee4252225c43914ad0df61e784f703160d1c1be414f878a157c0a7437d89ee10c438c81bb27ca062c0058155089619bc1be8a98889717640a3919d0ba61154a1883d70cbe08ca218c1bd001510ae30985970b8106f69bc83d7046606f432c83cf029d0ffe0aa844f06ce0f3c090919d0b021a8c9bd82a5264101ee0908543028e4abc03d41bb89ee06ec0c543a386ee0dc457341bb85060d1c0059327037605566b6853702a906ee1a88cdb074105561b382a1071e05548e681bb06c50d1e0cb800a85cf336c996427b8bbe199204bc44f2495020696d85a5271501be64091bb1859002e1e784f7031601bc04b808100160e8c5368ca509da328a037c06f086e025c0408283089e002c8ce866f085235b413d828b07fd09ee17381992666307a037c1630042020422784eb07ae0f6433e808100160f641eb844f233a025c27b8719068e002c04b8081089e09ec8ce866f0506336c54b8a4f00de2a6213dc08104f60e8e2ec84d306d61b8c32e864b059d09ee04b8081089e002c27b8719233a0f5c1ec827b068f35b434b80e1086608cc13282550c4a068c93b427b889e467433782830516173204bc0970f6a03840739351050609ec67a8081001610a41458a6d169a10f412a845910624e24002861f016220d204bc5f9244219bc3da80e101ce0314040934d26a20a0c005828b012e108412a8459260a011423e863507461f243e590df268a28545308639147d025e1738347018a095422c8075087a025a173d33317b5020627b818b0102002c9a682e7079e4f942158a67148a299421c858b237510ae9f28a991b0e204c3b3842b0ca510b68dd8a82885710e421842e7879e002c17393d7087a140c4098767027630d2173c081269a0a0c00582e7087a140c21888130ece185c8dd85b085cf10f431e84310c65020627b818b085a002c67a80810b8a0b9c40984db27ce13fa040c3cf085a002c33480810bba4f5c8584081850610b467a800b01010d1e9998c1c810310f41a38081212a10a46b64347887a18f421883468103020431e842a885b13dc0c584f709aa002c35481630e321ed42fc93f1244110ae040843f0a06204c40d876721be1cd4215842d23763142216d12f224a2f6a215ccc9225e3022040c08106a22f8c1cf87cb0ece437c28d8cab224a30f2120c5d91e6d002e12083d7089e002c89b919d0d061b04119424189ee062c00582411d5a1cfc32282cf87ae08ca120c2830016480c1678241085615242a2814707ae0f3c06dc381087a10b4725849f212a0f642148f6d01b609ac81f42cf879e0f5c901863f059e1674249847284830a0c005824107ae136c21e850110222194a0d866f233a1af422a859d0465090690185b10c2e0d348bb8813079e0d1c21e8578801744dc005844f24960f0c901919d0cde0a2c12083ff148a29c45198a551412136c2cc8295061621aa1ffc4210896136c1ff444b94a62904531858f142d09062e6843d0482136c22542419872317c5fc8b5102760a5418582408b9b173426d912d10da1f1c2a645cd99b616c495a9333061e2c922d8d33317bd163e0e6858e801713dc005818a8a9313b4648451b827630fa225c5010b3234c2220d0fb191110ae2158c928017146c1e7870924060b3c311800a885b13b4644442b987243ec65342cf8c7e0b9c2158a4514ce0b3c537442b89b618fc21584ff1026206c3b3873503b219e2215c49f0872409454242e78c822a1a005c7090a36051c141842b09b6002c21e85450a020e0440888151c9621943a785df0dce19bc40580c52721002e26d86c5028e0f5c0b8823d09020ddc21e85012812409440888650dce10b43378fbf20ae467435d82e70016112c22a866b0eb61104132853d106616c42e6908c8a370f5c358859d08e7467422a8232885b40940cc854888571c2427b84d5079e0a0c9018347087a185c24f81471f7e0f3c010828302e2058c2409057085a424c358842b211510b6173851b08e6002a215d05707b214b434891eb23024234215842d206a17fc8478f65040217aa33ec4d3099a0756269840b081a075412a847a8b8b1d9c86f85c50cf32a148dd8a508cef2a0c32bca4f21f62a5a329ca732376291a323d1bb1489190652990fb153518fe5398a4721f629ea31ec43f27ae127c62281991995144e18485128c67322c9998c028c2f324c9998c0c81b30d3406c45ffa06a0b8c82b44218bfe108450245ff861e0c3452145238a462c022eecc35194618f464745db93e6127c4fa437d8e6615f41be8a548ba712cc7a145c5949e449454145c18b7a0742105c20b03fd16e635682d4858f0004163448d814a488c207848c8b6b0ddc2ccc3811d09060e1c981828b2b115424b4579893e140a0f4c68303d1156e22a8632895b05347ba42cf893e0b3a20ec4ad083906f613282330b3a06f22a4cc47093e0f3c61f454597ee2f445f791250fee3472291c63d15b1))) (q (q (ReplayFast.packedGroup 6 0x1d9c40984d90a990a5e1068105087a336c26c943484b70a6412d8bdd052e28bc21e8450855b39b414bd34b17bd096e14b817d055a28fc1a3857504b62902156c29702fa15d41734297852e28fc9488a18852f4d2c14b858f06ee136c94d833303b2114431a85470f9210fc43286e9283616b4337856f0c4e1794983883712560eba14bcb811cda0a5a14cc299055a4ccc52885c305b60dcc1a984d92536454c8198635093a19bc9838a46855b4ccc14c82db09b20dcc2ba85cd06a617fc156896f150d0ab61a9836705b613641b987a90cb63e2c0d98a63142e0ab412bc7cb04ae452a2ffc37304b70d4c16d84d922a64a6c819849d0c6a19bc33a825b260e295a2e6c2db06e62a6c1a885cd21aa506a2e6c66f0cea1d4453043ad8cb64c747c586b90d7e0a942cb86aa85334ccc14c8a5114360eb42e1d34b14a50eb6a0887c910ca0dcc19985c70b864a6c44584db0dd2506c2f18627075a210c2ff864285334ccc14c45c989b20e848a987c9093221942c4ca871b42296214cc2990aeb0b7437f930085334f741b983a10f961d9c86f8e95145628b4950934f08a10a5e9a58c2081a3138c362837f04460d546ff876521b221943de900905260a6414b8127060219bc37585e30bc203422b5c6c3277639149c08b648a4b0dd40084467827e4e1a229c295039a45bc0988f32839703140e5420388a639ec80882031fad0eee03d83ba82af005c009815688a7114c0fe82091d15114e82181fb1d7110062008453040e07e48204453a01e08047ea4401a0c63f940fe902280f7100403d858a88030f841f683ef1d390eee6608ea287633abc85282032079096655c825915ad01967f59067004608240f880651d2d0a9e269864b0b9906a63048dfe82370cb42ba40d3854e046c22940d184460d5432f82e91ebe17240d480d301a214921c8c35b0cbd0ad61118688853f1934434425983422a8a0f4c39903d2312a024c22328223394024420f83422cfa106c70905a5069e3848f370cfe4dfa05ac6f90fba100203ec56b0df20eec8cb869b056900461a88258800f0d4427183770d8a0e8498f87c90f961f3c95090c321b221943c980ab016a40240bb91b91b72040402e80070bc61784133826b0722004439b879b022e18a41d8829f034e0c3c107820d0b1201f20f4d3cd16cd065623381e88233046408e80268327064c0ca87bc8d2b0ed4789427f86e609fa2bec1a11de509668dd830f04b10ba605b82e91bfd03061b98309052a03042be4689816e0acc6e2427786120a5413b4673884647aa2f9c3d703a1162e837908b07d23a92034c10100d114e6093877e87771be42b583bb0a4e14e215ac695056a09142c545398be614e22ebc3290c4915ee36283811d6e1f1433886730d9509ce2b586fb0e7e3ab413984b10af506fe8ca855d037e1872251c35f0b96088c32f42d386d2195467c82a10baa173c2eb825f09450b1e8ee926284b70d9c0b1838f0542447c84f82d3261a4c2c163825f04b515ee32286ed0be60742061c6f90e7e15ac69680c30af608a21accb9d28222faa118c2a1071e058c1ac823106ce4c3434446e18c6a4d12366c33d065e0b52365c29f07590e1e38487d484b70e1c12d42bf864e0afa354cdff143d1a8e2228f1c8d1b37fc5bd46878d0e304a344c6552616427c12f81531f111a1e6028f5d18211a162ef88028d034d8c62d467f8baa173c12f42ff8d7a0c0417f85a50b2e4b2a33ed22b0cf310dc3b385988cd733fc2814665869e0d3450d4515887a1452007c35f001d197e6ff80b70499194e21c843d144119361c086c527a519063488b528c7f2c5c4068abe8aff30844068b82837f15fc96541238cc6048c0df463d816202dc51642cb887a504a0fac4d903e90b1e16582c684e71bdc13944f18e1213c231cc7131cc918ce37f867e87470dd41d142db80160b6a30bc6ff0f8516de34285b688d31abc234421b86b6086a190c34f064117fe1af93b0855b0dc415645eb89ce353219dc35b067517361b585d90dc517161b98375159917061b9837706ea2b422d8c37306ee2902200c6f90ad60da41dd822909661b742ea824508024a922ccc8690ee61d1a1ddc36904521b7a1dcc3bb077214922c7c8191705162e1b4865f0db913062608f368afb0d3c42c4569a6f219640e8417b881e05ea2a4c357233115165b7816c8a7f4a640e8400b851a002a28dd2db1ce9132e6738eba8927167c0e840c78196031c1c8437d83d60df223cc6c709a63baa218c5190f650ffe29590fc86fb1a7c18140a584620292020c045008211e2167c16107b209520a8c1510d9907a636e81e90d71082e002820b1d2207ec80e420b840a4952012c0451641008e01180250402081c7ed41ff83fe082c74b8203205506ee00281bb040e07e481b41bba0b207f480e4025804a4052083c77321b21d9c86f88112629036e42d853e80f70fcc1f38e98801713dc0c581070016036c67a807b07fd05a665392891bf501ee005807b01b706ec06d82cf14d9036e27b931b09ee062c083800b059e06ec1e78169028e33d46528bf50a920f5c06d415586be0552167c10706fa002a0dec1ab08b1060e27781470305041e08384f726350556434933910d9041e00584f7020e055416c81210e324abc9bc82ce82ab002c0dd81bd14da13dc00581bd001206ec0c5815d02aa) (ReplayFast.packedGroup 6 0x11469488a96888706349488a9a816b002c199871109e202d4018c0bf031a2a640188a28875f1ecc50e4031816e37fc78587650ece364c0188a5e875b48cc6ff43338666002c06483af09b60eb44f484ed15790eb6948829713f90cce27880b500160ccc19dc8130ece37fc55d43338b1a10f44fd405581f2055403b833b06660eb4005805509e2063426e83730886114412b8a2a88a30214a0f83cf2819110e54d84a114590eb600584f100aa0eb21d7cb1725222afa1d6d0850f961f4486f87c7258e347431f433389e20ccc0c682e6868b329c9488baa866713c41998af286770cec1a28155075a0b6c1bf84dd1d2a095c5e543ad831a11cc9f381f485cf002c173434582aa0cec0c68a6c867701dc0aa833b001605a219dc07715e10cce005928713e1041e1af810685a7088c8c540558dfe015211fcabd015e27f20fac37f03e905a674a8aba82ab01640b48155051a2f420b4c059145e01641998bdd05a62f5c11f8bd116e605a403b8ac109ba48dc17a849d0c6a41945e9433380b20b4c5eb823f17a22dcc0b48077158213747ae8bd5093248dc51742d380b208fc5e88b7302d2100c5ef8a2f00ee016456084dd245619e490c423f80ee0164560837524ae2dca0b4c05917b5055602c8a2f00ee073c560405982d201dc1568451051a016416984dd02aa0c6451b8b79181a24bc11f82f5087e18d48328bfa86331ea42a1828f0ff5055602c8155143213b45c1415580b20b4c26e871506c20c641c1833b02aa1b9c24f866f16a61ae42dd8a348633016416984dd148248ac17a843f0c6a419460142d395560ccc4f5922b05ea10fc31a846484a30314342405986c20c6438a80591702094460583ad079e1312128cc21147e116c90c876709ba48ac91b84370b32094202cc71509ba343c32a8f5d09e20b4c2df9065075e0e0c1a284430d0e2fec24e8058868b1374257805914320d1451a405989ba10f402c84fd10261d9c90c868d02622dd2257c499093e2ff218ccacf15562b4468786551eba136c2df8ac7016e0c64232d0651589114606482ac888728fc7ae8a36823b04740b043b989b20ac202ac61719be01542f68568875f2e0c6068c03068b02dc18cc439068905a618c816900ee2b341b08a3d07722dfc16d84dd075e15321dcca3d09ba14521d7c811102643646d4916f05422fa21a3c35f087a48a444c433b86ba137436184ff246e204c3b390df1b5205b436b82930542090c518837b0f350cce26d80c915a10c6603b8acd17ea073c51e406980ba01a40b5416980ee0c645668c1d02d218ac6048499093e0ccc608416989ba13fc4098767147a0a340b4431980ee0c645668c1d0676304424c8c0904f6035460f935b17d10cee2398c09093e0cce1e78c00863301dc566866d17e90ab603b913683eb137479d41e7829a1a7c2c28302832f00bc22140c3a67e083203bc0770186065c0c28bd0832f0614519843d032e2fe45fa81e7001605f407c8be10b6a0ab20f3c19717f2136c519843d24562dda0b4d21916fd01de0b480c3066606140b480c3186a4d2c18c800b02d2030c0c28c39186248e461a84ed186e17641b583810d8a252412087090dba30bc75686350c8a475424c844d087a02c4735873303ea204440988150f82178c2f0866f0ce219d408880dd0e9e10241198c2308ca03f40a2830303ce0ee403b8b28863305a40618319066706145224319863205a40618185170a4d348e78c36863306140b480c318720c645c242d9902647520b4c19702d109ee37c87d482d3030c0b4818514da32941c082d9001609ec33787510d010b6621e84db24562e9a0b4c18502d10ac624c923684f710f49174169818609ec16c933f05b60ac464991d510261d9c0b442d994e22eac1ad8223243202bc3b587a1048e067c3d48c9314e248643b3881323aa03e42788ca705ea18d416b94250a6e3fda13dc0c304f6002c0be80f905620ccc53382d914a90cce158933f02fa13b419942b186ce048498c865b263a4abc97184c5066a0a9422282b08667317464882d98cea126475b427b818609ec50f83330e120b62199ca1f05ce19543ea8cf91cca02fc533912114ca02dc34a42e7943e0b669488a6e84f709ec38482e684f70ccc07c838104f613b45d4820d172610f4156427b8702136c90c827b05b10cce27882e785ce0c6626d829685cf13b45d442d9844648ac46e833a852f10f4915410389b612bc27f403987021b14111835b1af639ac75b80391022204c40d85e10cea171c3de8767077a15ec081816a84b70d3c3ca40c38186096c5ed82970186096c51e42978186096c0cb8319183d030e12d80c32666293a061d333052e096c199839900160b6436382e7018603e41b983510b910cce1b983a51ce10b9e145851c852f096c9998a9706e60a5c16d84d904af0d4c12b83a0852f2a5c1b9835307421f2c3b383a5254109ce90c8bcc84b7096c14b827305ce4cfc51742e786a2096c14b8273267e0dcc16d84d9048225bc5244273852e0b6c12d9333267e09043848bd504e612645ef8d2326450a5e12d8399052e0b9c517820d020a1c242788347146229043ea80f90cea28dc24c873285cf0a5c12d82e71d2a286a173c35107320834082870909e21f5407c83730b910ab633a922e852f096c9998297055a2dca14bc39909e20a5c07c4299a432)) (q (ReplayFast.packedGroup 6 0x15426c84ff10261d9c06a80ad00d201dc02c8339007248dc4fe40ad855e002403b84f7031601a4157800900ee27a4018805506c2040c55f8703071602e455e80ad093a12645598169156902b6157800900ee01a41af86c30062015426c805909fe204c3b390df1f9e36a49558dfb0302349431a854705262abc05680a9021a0de416b879b0456041407a8ab50c6e04440eb903e820b084c377410380d20abc018800900aa01dc02c8319156a12640818eb7157a19bc0ff4069855e002403482ac81eb4be4635406981920abc00482ad00d2041415780310012015402c814902e612641b082a1263a042454280f5150d05ce1c282a106c20abc02c805509b22c7427f8811102635a49558a9a829301a401882af0012015402c814909320c640848a8726b629620a4c069020a0abc004805906fe015458e824f0262298401c8a6280d30abc004805906fe00c402a84d9090201a40a4861d0d16049c1278175093a43643e48173266208d45cf827918d505ce2ae8703037e08649624149855e00240348149055905a632d92c918d505261508105055e00c4004805509020d8498e81491af6475413380f5177105261c28361054220440a4881280d30414157800900b20dfc018805509b212040b486330dfe03240c9849d093208d45d68bb906a2399403486e082d30abc004807709ee062c157800900b20dfc018805509020c640bb827d163a2872082c0d500620abc004805900aa05a41c38105041a1ee48ea8e9502e6315a0b4c0310caa0abc004805502d2127424c83870e1239945d64177890209cc1334169855e002402c837f006201541278131020a07fc106866f1d6e2e7206ac03101731c346878655045100c601880d5055e002403b8177017100c601880d5055e002403b805902d218ac57840dfa8222ac205cc2af0172035606a82af0012015402c80df0212114206fc18d14510356157800900b200c402a86611f6616fc06f81f501aa01240cf878681ab035462d82c722dd07d6157800900aa00c406a8b9b26b609ec5e6419386fe136458e84ff049e206c09887350c5e504450e40df8c5600c203ed41119ca096a018c2af0012015426c848100ee00c4583807d055e02e60048077157500c601882af00120154240807700b20dfc05c82a101be04249f18d7b049e204c40d81270ece1cd4a1b9411021a29b41b0843082130c9497040df8902037c58e8a2881730dfc24080b927c6093c0988a5e8173120405c810880630abc004805509b2120403b8031160e2aec03ed23713f500c60c9807d055e002402a848100b200c4084845b03ea29b20c9c2af00120154240807703262c1c19d8d7a83270abc004805509b2120402c837f032600c408493e31af6093c40d81310e6a5044317410982122c72018c71101920abc004803100b102e62408b1d019202e20c9c37f0902037c58e824f026228720bbd291162501a642b886121b21db40ba90d90d8605dc0c98068859310f4516417386f64d6c0988173192509f69ad813104ce093a139c49926b62e5a133cbbb09322f0a11acba109322e8a114c6150d7d07fe1b487090caa1b7c25986dd0d6e4a9441f41c5944628a450f8499080600320c1c3771e7505269558d69179d048e1d183a0823b1a44256411989ba0eb206fc0df177d04260e7883c81cb137414b40df89322eda05cc89b160e12649ad8c6e80b7016c2658e9680b7016c8b38fea80b708146739014809b4fe42d54009851213dc0c5804d1a560022026c009009a061427b80eb262d01360048f49050e002406f872b02b2013402d80b90a6a0e4c9168605067a0cbc0e285190b02048a06fc0df01ca046422c40b9854205140a4872b08b2037c08c405b89ea44e2004d2bf050e0022026c147023a060a004c04d1b1e4b9c0ae800900b61afc35c86cd03fd016e05c8d8f02ba0024973931109ee013463584d50cb2192402d8109081607442cb85810d7907fe1c9845902c248b4306827c809b02fc0c28d8f26224b9c3d5815d01f214cc26c81ff05ae013423282670a0107fe0c2931125ce03ac1c9823505aa07fc69b8ff083ff061498882350c9e198c07c84d91b1e050c05c84f70e320e4c0b18001059a0b2417b83d1240e20940ff9405045108d607c846508b611ca0c1c2a3030508a6139850083d702340b040b98d8e0da405c82a1028a05243839189046a07ac08c82288173121432a836901d6110c38485fd0171121614381852622121423287d50c323eca232c0f909b2116c27f843d08c912160c29311090a116c090866125711216988818501f211ce281826790261d9c408886504ce368462d941f1735119640888651532368452f427390261d9c40888650cf609ca22dc0f909ee226c41e849906ee14848678bb68887188c30d86dc875f3f0c851848521290ce666a89fe849b0d6c1268cbe86674b4c40942d58cc6193c1314123a13e048c19c410982c60422139ca071b42285a114c39302c63cbc11482d484cf09cc54c40b58a56149c355405585b602d402a815500ee003408bc0c916be063414b8ab6816b015403b8155066602d4064800b06fe13740c68443145628b41af800f21b221940bb81751b72217413381270cde045c1d74443831a03241bf84dd08863b3486c886502ee05d46dc885d018a049c33785df08a21c5435e86211015) (ReplayFast.packedGroup 6 0x28d40bbcd3b1e16088c1bf82b282e719f48dd416981561c5405f80b71e45052608c89ec827f47549cc8812826b04d487d8728826b1374316410589ba0ccc27f4103862a2bea07fc2bf048d037621c857881a710e41da849f01a6204c27d84a9094e0c4a069c7e101ba12da05ccadb03422a9a055c017226d028e84b906f08363c5a046c13f01a501a626e8049887a02e200cc371003100ce556929115b500c6398900880330d4414a8048802f061400c934d269600c4004836d020600cc00b83cf2831005e9a583970c7605e407380e104aa005c0f5833f1d0e034c15583d10d4d005e9a583970c7603ac07380e104aa4d34364816327ea49a4034918f002e4f42019c00900620064081934b072e18ec9a680eb02f201dc07380e104aa17e497f8171020a052414086071cea1a4c046833f01fe00cc051918d073a0a440fb80bf074a3b5c78c8f171df24fcc78640a3801202fc23e8ddd000a0e940b44033817e3c547cb8fbf206a00cc0308191026a1d6c0558388811b0024018801902064d2c1cb863b269a0db4075814905020f3c30380e701c209543648163002e18c41a480a30a52023422c41699dae0af478d414989b2140440983a502871d9c2a24105801200c400c8429020717e41cb863b269a4d2c27a93950f6a1cac9348159231e0f6c9ed408da31e487c23e407d85ba1bfc36040698a6a18c41374019830a01a400c803101f213bc0a391c1262201f421e866f09b61404935922f102616d43b3869124c501f6018801901f213bc0a391c1262201dc1e7866f00d201f4046869127ed023626d85b508961b9c434886f0ece1cd43b886a880fb00c400c80f902c613bc0a391c10b020f6403e866f00d249ac1734069830a01a400c80f9262202345d59333170502360b18031003203e42778147238216041ec807d262201a490c876f10c60d14999857e80fb113c0ea847880d300240818a2c8033006403482c9087a194c0c280310012286c50f8039015a2872034c019087a06140828019086e00c40048439028602346ff807d0ece1f2c5368a5f257e01a2046c439252237fc3b2876710ca1f2c6d08149028a0e3c9ca80d301c2039c1b1825502c24944046856714c9052652a8a610e76506a0a1c077148e03ac2fe84f31b1e4a4421a827507a2050c0ea8a50820b006421e80090207294c0c28a711bfe3a543b38a410f964afc3b88a62815b05149ca80d301c2039c12a81bc8033061408284d90012042400c8b8d0be228a200cc4d9006200240a4835700325074056401986ae287c93585010cde204c40d80190205052650d8b8509da49ac39d8b8e8213002451680b91721041626c881e82071cd451590d705f503d615c8a3481bf29bc01c8a6081ab088c15940b98bce1402056c0090be22e1203eca99007229b202cc49d14f1015604785a91cea0882024c3090ad500c6024805500620614647405580aa01240188a8300b24ccc5bc4059a1a23022018d34b00610156024805900aa06145d04055815a012402c829900a90166024805915062edc8678371257e31ba02ccd2b006101260188049030a016403e90fb105a4d346514059809200c41a8805900ee20b48dd90fb0ece1f2c415934d183901a651e941114510166988804980920a0426c91d510261d9c8dd8058809301241cc80f906624752024c009001a47544098767009206143234049801a47544098767001219948dd884b02d900c60248185017201dc01885f100d2324a018c0b900ee0d5c0188185009228dc5118a8714ce0e04a08822304ee1b1426d87cb1e761e6c52c8293071e0f3c93d93e481734c44018c031009202e40c28009192617c461740b98062012402ac18514cd00c6024839906a203e426c805500ee00c403483771cda00e45bc8b97105605141c787c9285650d43f38865021a10fc070941b02c22eb43378467035501a65dd90d1181900c602a807706a2012451b85b114462a1ca08822300621b143e487bd028a0e3c9ca87a503950156024800900aa01a47368b8900724afc5cb40699776433c1b892bf18e101560248009150e292401c92bf14b10126024805509b601a48dd87671026475427f8501093e0a040c2843d079e2992056d311050101a602a806900fb4c4403b406989b601660c2800901f229141588b8480ab002402a876b0ece1d3c40991d500d2016414081851ada29c45d580c5015e455202cc00900aa1d9c409805906ae1d940c28bf914e22eac62f8223052a0de43de84ab0a9901a6988800900aa1d9c40991d5050101660c28c388093012403b8115265e0e6403b91bb0ece204c8ea80f90f961dc408a835106b235b4062805910562e0c21e882080b316c4a1540498732012400484d9093247544098767030601568dd8a5324322e42024d31101f100e66d090d30ee100c65438a59053e162200fc3430b79002603482af0012015403b8059015a00e405c849901be0abc004805501aa00e402c80ad044601a401884d900ee1ea40cf801f06e60d3c8a58049083201f200fc01f15e5037e74a8aea81ab01a415780310012015403b86550172127424c8709070e399457a40b9855e00e405680690012015426c807700b213fc409881b0ece1cd406f4039819200c418c82af0012015401c8499093a03540568069006201dc4fa8af509762c0a01cc2af0012)))) (q (q (q (ReplayFast.packedGroup 6 0x60c03b810303022a5c2ec82a706d6134c371865d0466064c6c383d100b1064e1a6838122910606537824114d9040e00482db03020364081813f1509040e38485d91d5a1cfc322836f0466165c31284370331036600482db027e299a069c33f008a11f2005c18300ee0364367800b025613640c680d302e6040c53840d9830601dc00482db09b2067c0d480d902e62a6c1208192835313640d480d9887a03620d4c173027e2a1a0cfc17300120b6c26c818300ee067c0c2810382e64a240818488833f0614538419582e60d1c610419382e62a620c6c28d0011060e3a4800882ff4fb44f8417382fe4d2c0b94181950610b43b382d882e705fc9a6817282ff032489b400b801600220b9c17302f30a0c004417382e605e40648009001603e426c834702f20324004800b01f213640698a3c82e703240bc8009001603e40b98a6c82f300240bc817f152e4ccc1178c1c82ff05e454b81cf162505e60648ca282ef0b6c004417389b20d1a0b4c1a11a6a091c2df8327058a43b20aac1cb2729052614a8116826b097c35e4119a18e122208bc223062104261a68f50820f0cb45d941058616041202ac22300a904161bf845281cb345c0bf40dd84820022069c37304ad02e62da8bf906f2317a055c35710264e3440d408986122d02034c34d2255016e1ab82ee80ab0d6c17440318b3a00c2024c37905a500ce0aa8bd88063182c215401786d60652004c0330156005c024800900aa137400790d910ca016c1a3806910c2437c3e3850109fe10dc06481090b3200c2034cfcf0c6a4194514405b806602ac00b805509ba012400486530a02204c3b390df26ee3f3c510863514521c54350405581920152004c009157a28ac0348b8e809300cc0558049002e3d74269872700aa0a24082405580122ab455f85f113d100ce01984dd052e015402d845080ab02ac024805506ca134c38886df2392192c1e8824480b74a4405580c90066137414b80ab00aa2d4c337803300923d740d48a9a80ab00cc26e80490156015402d8297023237fc02c8765001a03241798a7c80b700cc055804900aa3d74948805a806300c4095405b89ba29eca06922a80ab4a4402a805b0066137425c8a9700b600cc26e84b90156012400483650e22134c8c380bf149e284c1d2857c80b702ac147803309ba12e4004804901563d745288715142a02ec0d08133201a298424e847f0255015614780aa806702ac06480ab051e034c019801700aa2c542f889fa80ab005c055804900aa002405d80b90e2a41942d18b530c6a3f3c430876d2432279c011805b0b06022414481f0817308fc5898aa701721c542d18ef316a6008c352828905f100ce00b80090065034e055828f0156012400b80b7017e0154388817309a60d9400491871de606844f385f11551015605580d3051e0152069c0c90155015600b80d313f62be402a8b1481a7002402480bb0156005c7ae871501ba0a2406989f323262a8457e8ac5015e0684823822305663faa069c009002e02ac02480dd05123d7438a83550d4218d406988610f46378411f80b90f2a2b3a069c0170eda1f1c069882e81bb2b74569805513d9034e26d833880ab10fc0f2404980aa005c0698ab51446137400480491711034e02a80d301ba041c072849f093204ac87d83cf17610396072810789ba02ac0048a1b171e041c1a0828902a90416514818d16fd037602a80d309ba041406e8a29074a400c081c43d2451037602a80d301561c4426e80e50932040c08481170be2037432080dd143a46ec73282950eca18d46c982c2822f17c4006410380aa034c055828901ca12641cc80170806040c08b8b7a82130b240844105815600240bc8a1a82070714072c357020903765108357093e0412069c01700aa2aec00b80ab13d21c540048aad23761d9c40980bf0162037421e86a315650156004805501a6005c09a80aa81a7015454180550156005c00480d30292039456a8b0324320bd43b386350192204c83285af0a0210fc0814149a5222a12069c0550156005c00480d3026b039456a85f101922c12069c0ab0e1a015400b800913ea292414480bf146e02dc0bb405581a60f3c0b480550302002432b405581a602ac83280090c6a005c02a835d0daa21843b680bf24320d7483286350daa21843b68715237605244f6405581a602ac83281690e2a00242d180db0ac214f45a9866f002e060c0c9812b080619040cf81bd051202fc055840307be015428d80af026a3bfc793825d1e1506f62f88b16833f2b6c62986092431064e0048017015605a40698b530cde0ee40c1c9fd14a20d6c08291bb09321d940068865080636e454d4181877204aa0b4c0d3030202ac05780bf0e2205a20c0c0d3030240143b3881323aa0f3c0064181815602fc3888017001205cc072814882f30a240c941498292126405b8dff149e00343b284030c823c2c5298d93148505ce05f800913da02bc0b4c445087a3c72069c169002e034c929849f15f21374a0c922a81a7005c00480d302e610f4335417393e6291c1ad810481a705cc00b800901a60522082c1150209034e05b811501a505ce21f866a82d302ac004801702d21c5424f828902f20604201818309ba064c0b982cb2455064e0c6815483072b4c2f88afc8303005c24c80ab022e12ba0bcc0bf002e00242ed8a4724ea) (ReplayFast.packedGroup 6 0xaaa00bc3cf028e005c085d13f20ba0f1a00bc187002e1c2426a83cf004205ac0238177028e06140b182450986103491183d90d624fc42118ff700f6054c19a815f067e042c0458026848b061c00b870909aa09141e78021048e187c35d424782c647aa122c3cf002e1c240c3816b105a0614123415382a6412482583ed2099054e0a9905707c6417a0a9c3e707c2416200bc3cf030e05ac1eb882d2622061412285a50b3a005c0a986350d721a0c12b4017a622061412285a504ee005c1484277a62206142d2859d07ae191412bc233052109161e7816b030e051c1eb882d030a216c35f8257048a19440e8836f2532189419b84290fcd095e35f82478c6a054e12b804702a609f4123827a84af0b1c15f92810585054e02391bb022a1dac3b487670fca1fbc3e581530ee2091c16c415382a60a9a123d28102f105ae12383cf02d5091e988818701021a743ac8709059a0a5c87d820e82d7061c0df9311105a061417a8351062607540a384ef062a05ac16691c1098a19bc14b81810ee20a54123416ba62220b40c3831303aa061417a816b09e21c2414b827709f21fc413a416b830e4c44416818505ea0d4418985b1041e43ec14b93df0d42095c086816b0ece4d1a12bd3790546051c0b082d70d9a00c40218363066a0cac2dc4031a4461aec01886b8821343dc084424b852e004416642478dca1f2211cc2f5052e0c4c18a8219069a09fc3e682ea844f001411c92f51d05089620c84151dee3b9c0fc8f008437413c82d84171e11069e79490bf078d06361bb8d2121ce1f2c31a90df031a1afa0b4c37723bd016e184829500b6086c3b8415388760ed4058841d08d504ce0a99387004d0396023827481770b6c185817280bb0a24146831100ba03240e7405d81ca0eac1d4828f062602bc189804700660d548b08313030a0c04023803306aa2264023803306aa095c0d08247044e089419384e3070608f42df82f90eca1dac3b490d910ca1d3c3d790091ebe049c02e80c50266043408a841f058a02ec16086350dba0bec2418db90ade1ba205dc0470066095c18581ff05e61a740b080bb00ea42e404d41338ed21ebc023803306aa095c0b485cb05f503fe3b587690f421ebc07f40e5830a0c041468311051e095c1898047006606841d583a9034e0bec8cd813301660bcc12580e50f3d069e676831080b30a340d382ab0a76079417a835f00b20da40a2939501c2039c12a816100ea02c4039436986be4b7c1574059818a4e5415780cf05060832004c07700b203740048287266607fa1b0c35106e24bbc0fa435d85424b421acc20d039a0b9a0f5c52d0b2a09920bbc1eb02ee06f21a7c42309990a96152847086930f0c1614347829a184408e934125b507a641d83c31a2d002600481e8868b00242d943418012132219fc00921990cee0048b10867300249c241a580120692199c00926550cc60049278864b002471a4319801222a218ac00914b90c4e0048a3a862300245be430180122b2a17dc00918310be6004893485ef002466c42f5801229aa179c00917cd0bbe0048c2685d3002463242e78012316216dc00918ed0b660048c7885ab002463d42d3801232a2166c00915010b2e0048afe8593002463642c780123232162c009180d0b0e0048cc4857f002466342b980122bda159c00915c10ac60048ad6855f002457742ad801227e2155c009193d0a9e0048c84853f00244ac429980122e2a14bc00914990a4e0048c4285030024624427d801230ca13dc009189909e60048c4e84eb0024513427380122e62137c009178d099e0048ba484bb00245e2425980122cba12bc0091645093e0048b1a847f0024551423580122cfa117c009169508ae0048b68845300245b5421980122842109c00916ad083e0048a92841b00245f941ff8012305a0fac009161d07ae0048cb483cb002465041d7801233720eac0091529073e0048c1a839700245e441c5801232da0dfc00914ed06f60048c3a835300245ff419f80122eba0bac38309c6199c43487731b7205d43378538833319a42ad409d813a4e220cac37716c9021e00d840d010d064e268870b0a1906367d392852689060e9b69376830300245358a5d061229320bcc00919ba31ec6278513198d05de00490fb195105ce0048c4a827f00245d29293193d01ee1dd807b027e162c1f29076827f0fc45da410380122e949e28c3281eb002412c40df80124eda06ec009152103660048cb2815b46bc0e840ab8a462c4a03bc009193901ae00485f4808f002402340598012011c548400f8012083c5cc400b86e243d2004c17902ee063426c80590016003c0048194801701640c1800b00ee03742f8800902e6307a02cc1830016002403b8173146628f45208377007203745188a3f015a02ac07a400b82ee002c0078009030601dc0b9813f1819002e004818300ee04fc51b4009831a002c004400f830617c403b400b830601dc2f8800a8013002c02c80090702136c12b400980b20364005838100120b6c26d818314da003c43286e71b4219bc52a838f272a051404680e701c20c04181833f04aa0cb419e828b02c201ac9c480430db21af206cc18300ee002c1c084db04ae036202cc00b00120b6c26d818300ee040c0c080590482037c9ca8145011a064c07380e10a020954a0681ab02c1016600482db0016)) (q (ReplayFast.packedGroup 6 0x25c38481af22150336195832d042e057417e40bb8e12030404b859d0c42165c2d281d1019a0a4405d834309a216f425e850c819b16742cb87090182074404b900b21da0a241d384b50d5e0bfc19e85bc818319142db84b30db502ee148838d046e16f425a86db22161abc1968e24812f183438486bf10b6025a04fc41b08323e5204bc65106dd02066a283d480d724b418e406980d231540c482e880d30ba4034818715bd01a61ba932d14ad016e1e4854b078d00c6252820123650066023800d801a037200bc0eb22f500360348185001a006417a8315002e0c341458218802f01a400680190062075418a82f506e20d441cf87c910ca005a018c2f5062a0a0c16e86ff051634b410c866f061a4c0411c401980d200c4288800d04620064141824105160202018c01905ea0034034820f028a05f414b803103aa0ddc1458219061e1684873939501c2039c166863504aa0234069816080634cd40344019830a01a2006c27500d2003469582dd0dfe4cd4189831500b61b0c0c282f501824c0414b400d80d20754035818505ea0ddc00c8287043200c400680970ea2030c3379033041d025e13a821906ee043c14b40318eb2025c125401980d201ac0c282f5062a00641868287043100660ea8069030a0bd402d831506ee1b1413a835b006206549dd8e450032090c974401986b600647a892cf052d00c60ea8069030a0bd402d86cf062a0ddc15f827506b60cbc1b6816921ce19bc33a863501f24de40a38030802f368400b80f880d701a4189818500d501a603481d5055a062c04f80bb019a0a3413a40cd841e0c6402d83850186034414b40bb813e062c14684a304e9027e02e818a80d70bd474a827480d3062c381871e803b1c3c231401180d200442ee8375060e0d1400e80690bba0dd40088cc926ee1d9c3e593b480230044034c189068900461a28011003b061c055401198a217741a9837507421f2c3b3816d0162293a007c14d0d2e0aa48e081988017004402d800b001e0a3402d8047003a01261ab835104f9007602d800b008e007402482ef01ca09f2024c05b0022002c0078047003a0a0c19f804905ce4c8c17987670f9601a2024c29511321d943b390d90f621f2c2b1820d1eb619bc02487ad03c90126939867501fe0aba00ec33f04b208d411781091131003e023800f04b2093c059805d049e088c1aa8235030a0de4263823e801f003c148849b008e012419f80b304ce0ce48fd400f808e1b1c3888365051201748cd809f030a0e9c00781ed03de006c00e85310a5e08ea007c0b1017e003c77181cd00aa09ca007c0f5019e003c0e68ef51d8a081410393fb1cba3bec05d85a32609003e00782ee8093037c1ab827c8017002c8a8403382e6035412e400b80b600440358185027e0124005932301621d9c3e5876b0f421d3c3b287f30eda03e42268351269a0ce402381f70516041414c829f05de09e41cd86c509be19d43e08409050e00cc11192170642096c3de8411019a0a6c17080fd0916065a082c339020a0b5413986c50d12088c14382f28017011c149800b059101260c2934d067201243848009256901260c2934d026e002402441378b4a4d5a082c767257501ae02d8011030a04fc07c934d05ce079413b936b0ec9012619c92b48023016c0089151030a01ac13d82d900160aaa008c05b04560bdc024828905b204140fa837b00d609ec18582ab06c204dc0088348820b01ac13d81850301012602d82f7045606c4024818503e9012611582fb066606c416c837900d609ec1858295020a033c09b851b051a36ec13793af0f4e01220d8c2d900d609ec0c0c2ab069a0396993856280b7083c02d828d04ea039414480b70626088c12685bf1a1e0372072c27506ca1c4418a8297017e02dc147821923360c2c0d08ee480b7037418a870900b6060499f86550faa09d473282cd280202fc05b8695037d016e17a870901ca0a5c02d873f036218d427c82cc80b709d43848371017e02dc0878d1f0432016c2d2935705990396384933f01ca19543ea8e65059a02fc05b9401037e0ed478042bf89be04fc0064277808e04ec13e4257827e062a0a9c04702a505be295847681ff04fc07c40b384ae02cc89d827c8167095c89d80b328161e8a059c23d020602cc12b80ff022a0b1c1178d3509ae16fc1558f3700ed03fe1aa80ff02dd095e12b804725860cfa12bc23d0521091e3898d5a809f013c3aa42458ae248f2027c593009e432a0ffc4cf1dd5075e2cd849282ef05ac106838103c905ae1bb8373039d058e36286c303ad04fe0c38185002e01dc00b931103fe005c99980dc8267037407dc0092651020617a85b1059a08640088296802f061c0b58047028e4c4400b838f1ada1a4404092db0d3a0f3c07080e708521c242d2813302ee41ac045807a802f061c0b5814707ae4c440c284ef002e13048e0868301f61b04119813f06624cb207dc14709de005c8e0866f0982061c0b58047105a4c440c280fb041a079413e82e7027e0d5c14a889905161d9419f86e481f70f3c0b58187262203ec99981a881f7061c9888331028e005c1e7802109de470435886ad07b213040b58047030a058c83583c9048a01d40af809107b60a2c30786230a923e941d080c50f9e1d3c21d80fa848b0b3c043816082c711f40af862300f5054e13e82c721f6) (ReplayFast.packedGroup 6 0x113c08f804102c102ae02a8256802319dc00880aa822f182c309817b03ad03ae07581171c2a041467e41178212039c68340eb835e3402064c2a101920534936842f0a160d1c10a8303003a1462064c0d10242113c23d926d0ffe464202cc0691419006618082f3001300240c281328013061400c8009001a016499481e480b3016400c807680b3006400482d1001900660c28019019203ac02c401980320124006809702c64afc0bb80b1022e09ec13782ab056a0bea08bc177028a0e3c6fd87650ece1e943e5815303b208341338155022d054e6fd87670f961dac3d0817704f207940e781cb07360c6c08b40ff879a01ea064c1850073063400580190316032401c827904fa0bbc0ec87c910ca04fc6d080f8807300340c6800b0d9e054c0c6800b0d9e00640c580c902f243ec164803901fd06360c6807701920064006804925860634004817723f5063600c81c5031a03ac13e41c581d60b1a0c6c0c9258605dc00c804923761d9c3e583a1001a025c0a940c98192062c06480190266002c9a586cf00120d1403b89d70319070e85080e1210d070621286f4837f412482b80171d2106f607081191d5d06c607680d3224642920d7ce0f01da38820d4c50b00f506964068ba6826f04dc83c8105210104de09b80172149048e975812281a70464084907880d7086c069806a83430684891819e8343133c12b419f833e41fc84a81191d65067e0cf907502123a820cfc0e1002e3aaa068c4b3029a12c400c84970d22133c08581e701a212d4283819f00f611a40a682a10c1a0684a0385d10656087402641a19e7e3e920cfc0190a120344267814d096612c424b86910542057c28c832b280e36747788d5a82d71a442e940eb834204cc9ca80eb02d6067a0d0c1330676067e996800c826706840cf8132834301dc0cfd335031502ce0598266815b099405641999e2a39840828f16832f3c3478b81271e290656273886722b1063617790fb059103d60f2867505cd01769fd85ea80ab00cc0c4800c806706140c480f5051a02c405f85171de60a3c144828d017e02c407a805d00aa00641d48517019206947ec81c11fde3fd4507919b27f600cc03c8e5d1cbe0804731403382c6006402e828d016202fc2229065006601ba02ac055049d03d606480f5051a0a3c0c4805d049e08fc1149375243103d60c4828d051e017402380f506fe033c0c681fb032a0a6409d87650192436493981ca832b088c1368ae30f4d063602e828d051e011c07a80cf016203dc3a5874d21b21d9c93980c91bfe072a0c1ca2d1482128c54d41819452172c54b417d81c23a4a0b9c17d02e62baa0bec9f502fa17ec582417d93ea0b2c5019333158d05ce0c482ca826304c4975827e82e345f41e5416989ce003203fc4cf00fd051e84180e1214d005e1f48016826f0fac00b412787ce005a03cc079002d047621d801682330f9400b411587c6005a087c3b7002d04261f78016820b0fcc00b40ed87e2005a073c3ed002d00c62b6803080bf017c12240b999b602e2072d157003101960fb8064813f3e6c04f8ed681c30f8400b40df8c0205ec07640dd8d061652037c24900de39a476340d996920454594407b80f6101c00b40d388324c3a068c4d10031030e08e92da80df03cc0788e5e80d7086c78084151e0501a61da801781a2005c0348c8b00d60a9a034c0d3002e0344153879901a2005c1538069030e2ba2034c0d301a2005c0348c8300de025c644406f80de005c0688783054d01be00b80d1054e139453284b323424dda034c0d1002e3204061806914ca0374093806f10d21dcc9398bed01a636e43378f75185a025c220406f81a2005c64080c300d229943b39219173e034c00b80d10ece01bc1b382a101b20a9a06ec0d1002e3204061806914ca0a9c80487730ece48640378b9f0542034c1b380d9a2ae36a464440c381a2005c5328171054e4f5461680d322ae030c64440d183120344147821281a306240688341034206fc057835b030a0ae402e83a70a2e1e5411180cf0f3e43641389273038901ae00b806a81a30a340cf401781a6034400b920307e903566e283230721034606880d501ba036406f83771a8a433c48883d481bb037c510929101b3037406c40df8bf6037c06e8a7b002e43ec539879901a5037e06f8069002e037453d80d30e260634145830d1415037e523836701ba29ec1a9837706b90376116801681b30ddc9968a7a81ab0ddc06a932d13e503560c38017837e4cb41b8837706e60dd403481c50352005c15c40d394f2035464380d3275a2be206ac18901b1034e0c380d881a307140c380d119162bf49d68a7c81a306240e240c383062ba2060c4b3249d02ee27282ba812f1b3c04b86b30015025e04b85d50b9e097c38492a2812f025c38480bb1d5a030437d84b5235e07442cb813481771c2405d80c301a2194409a40d1812e1c2405d8625088639949c5925b0d6d030e04b87090176189406884d10186062c214939481871c2489e852901a60f1404b80d1096a16f411b8337067a134400680b10a5e02ec3128437017e030c407805d051e070c35e8691030a037406a935502b207c417e40dd81ba037c08a8119019e0b2a06fc27904b20a04158807909be1e3206ec1bd022a0b4a06aced91db63b4c7688ed5040e0f9c10940d3812e1c2405d85f681a3))) (q (q (ReplayFast.packedGroup 6 0x140d981251f2e04041fe4051806e023c016811d009e10cc051906f1ece4e749c480bf021e01a4049813f02e6014410b903680a3033c065908b20de08f40fb84810322014400281ad0efa43a41fb81db03be04a42b98fc1092a426a028c19120de022c0d99059024a3e640ae8fc10ffa0b8c089404f811e00b40668051011e04749c4804e80a304742068435013a013e05881968087010c87080fe808706e42cf8220807b00f400083c50086012e30f819e808715dc01e821f0b5500f6007803d07fe3d2c0ac861f017500f62a98557284a0512000c0010c3e045a000c00102a6057c03d40018086157c01e80430abe11d422780c3019a05840a58141029a012c000912700a2059c03f84cd07a6103c0e8864f009e071a025c04308ea157c01b804b0c9e34dc1eb836f0a7d012e227804308ea05840a6817d240e0b7c08b80b5003a030c03e8591142602f41e0804b01d617a40378aa5166206240448086817b11d422783cf00fd021e0a88b50809f05f414581c8808703cc07d80cd07b20f3c12a8021010e013a01bc0550b7e033400e818502ba185430c80bb0b02051c901804303d61afc31a8037017a0d7c369886110c61db439a829d0d52076431e40bd94de298451580bd01aa28fc1868287142900de0c2815f006e186430a81470d7e061c0a9801d02ba033406e93c31a6e0a8c2ac80bb0b0207ac05f8055016203dc0a1874c81ef01d405880fd01ee0474062848d0355051e00e818502be00dc0c3815302ba186405d817b05ae185403e83cf0022051a0c4cc7d0612328a040ca05153a2ccc59a8081165105ee2ac910c82a7113c0bd414782a6051c073811520f506160c28187879e448430c811682fb07741104119837e061c08c817c830f3a3c084904a830b01ec30983cf033d0026287800880bb0174004417182e2002203fc07f001105ee8c8800882f3065400441778e5a0022060c0c10011016e02d8008803b0074004404f809e00220bac1ff001102ee05d800882d7091c00441658da200220b1c1930011055618f800882a305d400441498d1e00220a2c31d001104ce31c800882570fd40044121833a002208fc7990011046e5018008822f117400441078c060022081c7830011020e041800881f7164c00440f58a820022079d0cb001103466ad8008819b139400440c989ce0022061c4cf001102e63878008816b1c1400440b389d20022055c7130011026638b800880fb061c0044079888e002203bc70b0011013628680088093142c00440478a12002201cc507001100ce282800880330424852400d836e0022005c82500264462004c00d0066002c0048076801703ec004c00b0e820abc00c8009027e3e1a004c00b0e820abc01c801900fa05740af80090092011c19f8097001208bc09f8d8f02560d6491f80f5203e3e348149021016a0c9401e901a8033013400580970556006421b809880330134024800b0e820abc00480190b0e165c03c80ab050607ba055c22f0c3e0a0c1ac8e8c80f301340058741055e00240248047067e08bc1338103243209a41084019803200e4023800b009208bc03d81e90f020474113401980161d04157800905ce011c13e829500920cfc04b82ab06be08bc00c8038809b002c3a082af00120b9c023827d052a012419f809705560d7c117803900ea01e400cc4450b46101c1df80b3079e0b7444c828302561d941ac80b901ea1ec4178400b8092002c004818a8017002c1a98019008e0cfc8fd401981860dd41b98371003234ac8ae82b28093012437f804d0156030e19d8009067102ae996804d8316012437f81e5012e002417382ab027e04ac9c98da0809300e4798865b009218d43608097050e062c00482dd001602e40b1828b253609f4173820d0292099a021c3cf001d01066ff8a28804f2cc45b690fb16c1003e055844701560534007816b0f05003e013814d01560104026815f008a010c01f80c3019a1c3c00782d701920d9c08d91c71b3a34cc06883a5032d034607380e11e223d8c84080f10301003e0268027011603340618043008a004c02080ab031204fc275814d001e19a4068860f0c32159495985f281a319a41b6860f0c320a441be856503a21124300873c819b187c061c027009a0114055803f02be022c020813f09d6053428680bb09a2034434f81450b561544334812103860044844841b1e59013601380ab031213ac0a6804d0a1a41ac08f404d804e053430f804c811b023406190ad020a4262061c10901e63daa046ceb11d72039c754404da0d601ea013c3d902660134055808d08ae009c0608455022e030c0af80cd0191030e15080ab018201040a681a9091e041c0d3404d8266079c150808d0082053404880c302c244fc03d804d091e041a099c0ab011a0304387808d01560304389808d0156030430f8041078e19dc020813f0cd2004408e8152811b0f64099808d02ce05940134133815613ac0a684970d2201040c4850d078e034408f815f026605420a9d09920e6049c848415189d614341e384d1028b19dc08e8f9d212a41d4192909c826702ac0c484eb0a1a01041e3811f07b2087c04841219e4602c433b411f834201ea046c0ab09d6053424b83d90082142401091eb078e1034013815102be187c0d44041815602341ec80210082009c0b3840d03fd010605584cf029a) (ReplayFast.packedGroup 6 0xc004883b04a6006c0cc911d00090026000800301f204ac00488250aee01c42d5816f0c3e0eba004c83b00f6065c73b8005837602c45094003800246c41ee88250a4e47dc03d809d007e05e2000c005002a0f3c0008017005a0e548908003002200240074011a24200b400180b9001f06040a78676800300141e7800f0002042c1e78005000200b4891851f00f204fc00a839501721244009808d28020042009c07901d6008401c40018132005403c8000801f00f400283cf072a448400483c50a4e0f1c0099123005a447400a800f00520e940a7828b00fa07cc0088203004d00a61e780050a3e448c0168079023a0662002c00500f20f3c0cf804700f20524002861f00f5005e03c80550001005608f83cf002a0e548918016802b01e41e780290156003c0668055006e013400284b500f616942cb859d023200ac9bc80148057108452a8a0906162912014c0ab079e047c03c800500523cc42d2839500f500a600283cf00f2047c055802900f60e5435f402982060f3c007920700aa01e41eb8005096a00dc09f811f019a167489180150c1a1a0c06e937902d638640ac802925e63fbc14193fa805301e4062800300521f6c0158225041500ae015811d03a500ae06c811d013d00a60748283017e014a00ec0b11401006605a8ffa802f02ac35f40158c1a169400e80ad0521000e00a800300923afa001c00300920052001c003002e42ba00ac003076606f401480171d4d000e01580151c6e38042aa8002802b014401580350032108c214802f009e01141eb817500ae147c89f9123214a00540e08f251f423dbc85b803301de118435a8a82808b00d4027911d0852109c41d875d001604bc022805880af00d4027911d0852108c0ba851f227e448c8528f251f42403c7b790b71f8e04040c78057057a1012017c0190092421a00cc0510032034c838401980a200ac01a802f003205d48919097021206c200cc00b003101668078f6f216a410485b8fa100be43ac1fd402f896a0144015802f0033006484b402f819200ba028c02b006a3a7c75a8d0d0aaa0f141e480c3002620940668eeb084600be30f804c805700ac017404f872a0324211846c808b0324211846e805f3abc07380791d4d00ae02280ed020a161c846804f10760ec481e8429084e3da488e90a9200e1e2c3c4878f0f0a00bc8d68757005608f405f8f20809f0414076908d1c4e00d4066911d200e082402780c3089e0d3a027d11d200e147c7908429227e3da41ca8f9f0056066c85540458b0e04da01ec0c3029100e602385e8806300c481680171d0500c607081091d0100a683c81bd2119007e78781151e3d00760e88263003d001600e8005003701140338f34802b00e4339400580f200dc0028015271234ca00ac01d079e0052002c01d02ba057c03383cf001e39dc0489207005200fc00280311e023e4c7dc8fdd203604040c78061007a3d5c04a83890e861e240279051084e006a027c09500be09ac0fe80d7209a03c43109048807b00741e78005006205747dc800f240e406c240807d02be3e4c01e82ed20a637646eb93f1008e415201ec0611cee3f740c7810100ce024401f8f01005247c43ad876107121e3c04a8f5726ca10cc130804f20a100c60028067003a0f3c048803f0052003c9038e7702be057403e8481007a00c47e68fa91dce0644030810105c604e43ad876107121e3c04a8f3d26ca10cc1308ff3009f15c40f1403180aa01f40af815d003a054c1e7800f1cee481c0338091007e001401e8029009e2a94018846100a2284c5a0811100b20b8c0588ede80b3063c7da8ef7025a02a405783f70efa0282028c20703f240bc81885772401013e0a98e77240e019c048803f007a033490180dd009e081c0fc902f0aee185403c859d0c1a074406f8448809f0adc0338091007e00a473b804f00b22cb45068b4905ae039431a805080b3019c0488029009e0adc0c7807508c2016450480d9153e0c5c07281110f6e1eec5a78785018e018c0504059a40e019c048805900b628544f38a1706be1a6202dd20700b200fc028405980ee3ef2028c3a300a24a6c5b84051a40e4a0455384e300a20b8c0588ef680a30d4455383a30245013e15b8b27166e1e745a280e5168500f67bb8f7d1f1e3b540fc82e30162281a018cc8f16c20c34637400580620f3c0708067003a024401f800f240e39dc0af815302ba01e401b8005013e038422f803d1df2106c81c403d83f2016459d80b105c63b82018c3cf00ce0074048803f00f2006e01b806a802b005400d8090803b01e40af808f0116016c0a9804f006200dc0af808f0116016c02a8051003a34cc14580be803b00740a98677006e00f414580bf00dd01460af8153011e003c0ae805120923eec52f82e3042e40b2018c03702be023c045805b02a605740668163015616941458069042e036c05f853d1a6601ac037805101463eec018902c80df0384073908108323c42034c037015616942eb8f3080a3013c047802d00d2087c14580bf144602dc0cb404f843e023c016803700a2013c699812700fd013e047804f005a014409f843300de01fe10b808f023a07dc240902d0ada41240af815d1f2a1d7c7dd406f817e08f49c48093273a023c08e808b03ee043c034812702e63d9406580cf042e40d40c8856d03be1e243c28389035a)) (q (ReplayFast.packedGroup 5 0x5c00cc00f0236002c00380b125421d9486c916f25c205545f44017801e046c03e80550016001c00b83510b8a2b3405892a1010a1d9c55d87cb073605541458aa4802f01f402a8af0802b000c02a817717ee36e4434876705061512009c00300aa05dc653400f801e001602a800b000e00146518011a6ee01540028ca300fa2bc400580070eca1dbc86c886325c22fd414181a4801f003c1ba800b265a001a007c07d0016001c2fd8b148017000402a80f8800f015400280070016003c008801302360a2c5148a6d010a28f2009c005000e003c54c80118006169c222808f00f600040558f3100fa0a2c143855f0a9e060c0b0808302ae05c2007c00b0006001c2d38055001e02ac35e828b0cde0a1c8198a330946287a007c00b000e4a441458a288017001c0028a970013000c2d38445011e01ec0558f3100fa1af401d8287020e17bc02e8b20800f001402a800914de28541a8807d13fa13841ba80071536046c51f813102aa2982003c009000a01545378a1500fa27f4459800b000e28fa005c00500122a5c055807d13fa002c7af80c50bfa0342005c7730ece37fc1418a2a80130024509800f06a6002c0088009102e1d9c02086c306ee0ef4003828314790026007800900150046007800b00fa00244fd400b8022002c007801309c247f48b780c5002a285c5318003020e034454385ef0a4a2a6452993010b4604d200ac4e123fa031400184450166013425a8ec0802701f4001844513fe046c4f5808513d206d44fd400b80fa003c1a990d90f92002c4ff89e7023627ac4fd827f010627ba005c00b002302ac05a8a98801713843b9800f0006041c0088a87089a002c54c86350265004627090d90f921dcc3b383530236055400c866f002600448614013941a28dc13f8a5880231dd43978773089a002c2308486801f000c2228055001e29c403e80110ee61d9c35481b514d900460aa817e801f000c02a8169088a137c53680ab0b4601f4090804d13e2299c1c1844d02661af431a866f001621a43b983f904a23d7a005c35f0ece437c25f816d08261b4a004c00305ca04ca002c177000701e400080030156001400483050d79002600280011f0d00160018001000a01b4306816a800b000c055800100f60524061875c800701540008005000620ec88e800b22660882001c0050002000c004828b074a065c00f80e701c23c42004cf87009500160018001000a003c41d800900263e1c2bb8011023216ac018810901c2155c0fc8e72802720ec03d8e770046186411284008013002400240119f0e067c30c8d32801f001400d8253000220ec88e82df0013047450940058002) (q (ReplayFast.packedGroup 4 0x2c00380010fb23b0c0d58093002219642b081a30bfa10cc7788291013602940c780a70026005410381f91f223edc817903b1b5a3d3a00ad35f002a40cc59280cf1551004e032808106ae4d7c0098015953e033c58f40138b82056c1cd4011800a02ac00184450b461af42c0885b001a002402a836f0466200c071829080130024002400f8016001c0588003000a168c04b80ab0016001c02a8011001e1dcc3b3813b113204f42a28c370696043498082a50d7a1604119400f800601540028097001e168c055800b000e00049708fd30106004c35e866f0029004600783750006001404b80ab0016001c95087650ece43643e592e1240a4ed406280d1026617f41948bdc801f01f4002809700222b3c001805515e6003c58b83770016001c05892a10ece1f2c3b587a106a2168c0558445050e17f41418aa702d618941cd8abd018a16fc83e80728023001404b807d00060154579800f162e0ddc00584df000e02c4950876b0f421d9443283510b4602ac222800d02661af442d84b50cde0f4437585df0346189405685bf22d22af2007c00300aa002c003807d000a025c57980b125421d9c3e583510b4602ac22280b30236020c0b28ae50ac61dc45538adb011e39d4021400580fa000c222800f01ea004458980190009004600580070022) (ReplayFast.packedGroup 2 0x2c00280ab0006047c004800f0b46111400081330d7a216c31a8581000e153c01282850abe05841b7823303c2189416f85bf003a0a72005c009000a000c2228055023606d414840078006001422285a3080e05740af807501561af42c0866f0266003425a8009001e030404b807d00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30787 : (runProg 6 (evenMask 217) (s30787,get4 s30787 0) p30787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h60 h64 h72 h76 h80 h88 h92 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7544,(R u1 Z3 1)⟩,⟨Z998,(R Z4784 u72 72),Z998,Z998⟩,⟨Z1857,(R Z5548 u60 60),Z1857,Z1857⟩,⟨(R u103 Z2829 103),Z6552,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z165 u12 12),(R Z3983 u72 72),Z7754,(R Z165 u12 12)⟩,⟨(R u88 Z1229 88),(R Z4884 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2189,Z5710,Z2189,Z2189⟩,⟨Z3026,Z6808,Z3026,Z3026⟩⟩,⟨⟨(R u1 Z408 1),Z4307,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1409 u92 92),(R Z5295 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6002 u108 108),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3296,(R Z6982 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z760 80),Z4507,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1568 29),Z5429,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6268 u108 108),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3493,(R Z7208 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,(R Z7582 u92 92),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),(R Z4803 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5586,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6630 u108 108),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4023 u72 72),(R Z7811 u64 64),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5198,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5746,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3046,(R Z6847 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z501 76),Z4367,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1473 29),Z5330,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2501 49),(R Z6060 u92 92),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3321,(R Z7017 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4562,Z894,Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5457,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2669,(R Z6374 u108 108),Z2669,Z2669⟩,⟨Z3531,Z7278,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,Z7618,(R u65 Z63 65)⟩,⟨Z1102,(R Z4825 u72 72),Z1102,Z1102⟩,⟨(R (R Z2055 u39 39) u56 56),Z5616,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2968 u60 60),Z6674,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4195,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1329,Z5222,Z1329,Z1329⟩,⟨(R u109 Z2321 109),Z5842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z6884,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z542 76),Z4418,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),(R Z5360 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R Z7088 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z930,Z4671,Z930,Z930⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨(R u38 Z2742 38),Z6420,(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3594,Z7371,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R (R Z7714 u92 92) u108 108),(R u1 Z102 1)⟩,⟨Z1148,(R Z4847 u72 72),Z1148,Z1148⟩,⟨Z2152,Z5665,Z2152,Z2152⟩,⟨Z2991,Z6723,Z2991,Z2991⟩⟩,⟨⟨(R u103 Z341 103),(R Z4242 u60 60),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1363,Z5253,Z1363,Z1363⟩,⟨(R u45 Z2395 45),Z5954,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3208,Z6924,Z3208,Z3208⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4459 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),(R Z5400 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R Z6190 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3428,(R (R Z7127 u64 64) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z960,(R Z4727 u60 60),Z960,Z960⟩,⟨Z1829,Z5521,Z1829,Z1829⟩,⟨Z2802,(R Z6510 u92 92),Z2802,Z2802⟩,⟨Z3672,(R (R Z7515 u92 92) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R Z7548 u108 108),(R u1 Z8 1)⟩,⟨Z1005,(R Z4788 u72 72),Z1005,Z1005⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z5569 u60 60),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6564,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u76 Z176 76),(R Z3994 u72 72),(R Z7767 u64 64),(R u76 Z176 76)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4889 u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z2211 u35 35),Z5715,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3031,Z6813,Z3031,Z3031⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5301,Z1414,Z1414⟩,⟨(R u80 Z2477 80),Z6008,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u120 Z3301 120),(R Z6987 u92 92),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4526,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1582 93),Z5436,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2644,Z6284,Z2644,Z2644⟩,⟨Z3500,Z7213,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7586 u92 92),Z35⟩,⟨(R u29 Z1056 29),(R (R Z4810 u60 60) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5596,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u49 Z2908 49),(R Z6640 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4029 u72 72),(R Z7823 u108 108),(R u14 Z249 14)⟩,⟨(R u93 Z1293 93),Z5207,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),Z5769,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3050,Z6860,Z3050,Z3050⟩⟩,⟨⟨Z524,Z4378,Z524,Z524⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5341,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2507 113),(R Z6074 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3327,Z7029,Z3327,Z3327⟩⟩,⟨⟨Z900,(R Z4578 u60 60),Z900,Z900⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5462,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2674,Z6382,Z2674,Z2674⟩,⟨Z3540,Z7310,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7689 u92 92),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),(R Z4831 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u120 Z2073 120),Z5638,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2976,Z6682,Z2976,Z2976⟩⟩,⟨⟨Z303,Z4203,Z303,Z303⟩,⟨Z1342,Z5229,Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R Z5850 u60 60),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6891,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4425,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),Z5366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),Z6138,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3390,Z7097,Z3390,Z3390⟩⟩,⟨⟨Z934,Z4686,Z934,Z934⟩,⟨(R (R Z1761 u97 97) u102 102),Z5502,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u38 Z2753 38),Z6430,(R u38 Z2753 38),(R u38 Z2753 38)⟩,⟨Z3614,Z7390,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R Z7725 u92 92),(R u65 Z125 65)⟩,⟨Z1165,(R Z4853 u72 72),Z1165,Z1165⟩,⟨(R Z2159 u46 46),Z5670,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2995,(R Z6737 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u103 Z345 103),Z4250,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1374,Z5258,Z1374,Z1374⟩,⟨(R u109 Z2411 109),Z5964,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),Z6951,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4467,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1533 93),Z5410,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),Z6210,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R Z7153 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z979,(R Z4769 u72 72),Z979,Z979⟩,⟨Z1833,(R Z5529 u60 60),Z1833,Z1833⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6520 u92 92),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩,⟨Z3691,(R Z7520 u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7554,(R u1 Z18 1)⟩,⟨(R Z1015 u24 24),(R Z4794 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u38 Z1927 38),(R Z5574 u60 60),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z6603 u108 108),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4002 u72 72),(R Z7800 u108 108),(R Z190 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4895 u60 60) u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u99 Z2230 99),Z5736,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3035,(R Z6831 u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u14 Z466 14),Z4329,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5306,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u49 Z2491 49),Z6020,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u120 Z3305 120),Z6995,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4534,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5442,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2652 u60 60),Z6352,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3506,Z7221,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7594,(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R Z4814 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5602,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u113 Z2934 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R (R Z4039 u60 60) u72 72),(R (R Z7831 u64 64) u108 108),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1309,Z5211,Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R Z5776 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3083,(R Z6866 u108 108),Z3083,Z3083⟩⟩,⟨⟨Z531,Z4394,Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5349 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z6082,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,Z7040,Z3335,Z3335⟩⟩,⟨⟨Z908,Z4650,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5471,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2693 49),Z6392,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3572,Z7316,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7693 u92 92),(R u65 Z71 65)⟩,⟨(R u88 Z1122 88),(R Z4836 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2115 109),(R Z5650 u60 60),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2983,Z6696,Z2983,Z2983⟩⟩,⟨⟨Z314,Z4211,Z314,Z314⟩,⟨(R Z1354 u92 92),Z5234,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2358 109),Z5856,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,Z6903,Z3176,Z3176⟩⟩,⟨⟨Z554,Z4442,Z554,Z554⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5372,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2549 113),Z6160,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,Z7102,Z3397,Z3397⟩⟩,⟨⟨Z943,(R Z4699 u60 60),Z943,Z943⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5510,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u120 Z2764 120),Z6444,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3618,(R Z7494 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3915,Z7743,(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1172 u24 24),(R Z4858 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2179,Z5692,Z2179,Z2179⟩,⟨Z3011,(R Z6795 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z357,Z4262,Z357,Z357⟩,⟨Z1382,(R Z5265 u60 60),Z1382,Z1382⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5978,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,Z6957,Z3260,Z3260⟩⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5417,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,(R Z7162 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z985,(R Z4773 u72 72),Z985,Z985⟩,⟨Z1837,Z5536,Z1837,Z1837⟩,⟨(R u120 Z2817 120),(R (R Z6531 u64 64) u92 92),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3715,Z7525,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7562,(R u65 Z22 65)⟩,⟨(R u88 Z1022 88),(R Z4799 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u38 Z1940 38),Z5579,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6610,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4009 u72 72),Z7805,(R u1 Z206 1)⟩,⟨(R u29 Z1261 29),(R (R Z4902 u60 60) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2243,Z5741,Z2243,Z2243⟩,⟨Z3042,Z6840,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z488 76),(R Z4358 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1468 29),Z5314,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z6036,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3313,Z7012,Z3313,Z3313⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R u120 Z2660 120),Z6362,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3521,Z7266,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,Z7607,(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R Z4820 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2041 38),Z5607,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2953,Z6660,Z2953,Z2953⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4046 u72 72),Z7835,(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R Z5786 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6871,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R Z536 u12 12),Z4403,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z5353,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),(R Z6098 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,Z7082,Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4662 u60 60),Z924,Z924⟩,⟨(R u38 Z1729 38),Z5492,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2719 113),(R Z6406 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3585,(R Z7343 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7706 u92 92),(R u1 Z90 1)⟩,⟨(R u88 Z1135 88),(R Z4842 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2133 u97 97),Z5658,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2987,(R Z6711 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z324 u39 39),Z4227,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1358,(R Z5244 u60 60),Z1358,Z1358⟩,⟨(R u45 Z2383 45),(R Z5866 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,(R Z6910 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4449,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5379 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),Z6172,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3422,(R Z7120 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z954,Z4707,Z954,Z954⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5516,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u120 Z2775 120),(R Z6496 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3633,Z7499,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3947,(R Z7749 u108 108),Z160⟩,⟨(R u88 Z1181 88),(R (R Z4865 u60 60) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2184 u108 108),Z5700,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3021 u60 60),Z6801,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4286,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1404,(R Z5274 u60 60),Z1404,Z1404⟩,⟨Z2440,Z5990,Z2440,Z2440⟩,⟨(R u120 Z3292 120),Z6963,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4495,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5424,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7202,Z3465,Z3465⟩⟩,⟨⟨Z991,(R Z4779 u72 72),Z991,Z991⟩,⟨(R u99 Z1848 99),Z5541,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6544 u108 108),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩,⟨Z3724,Z7540,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R Z7545 u64 64),(R u1 Z4 1)⟩,⟨Z999,(R Z4785 u72 72),Z999,Z999⟩,⟨Z1860,Z5550,Z1860,Z1860⟩,⟨(R u103 Z2830 103),Z6556,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z166 u12 12),(R Z3986 u72 72),Z7756,(R Z166 u12 12)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4886 u60 60) u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2193,Z5711,Z2193,Z2193⟩,⟨Z3028,Z6810,Z3028,Z3028⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),Z5296,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6003 u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3297,(R Z6984 u92 92),Z3297,Z3297⟩⟩,⟨⟨Z776,Z4510,Z776,Z776⟩,⟨(R u29 Z1569 29),Z5430,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2616 113),Z6270,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,Z7209,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R Z7583 u92 92),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R Z4806 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5587,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z6632 u108 108),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4025 u72 72),(R Z7817 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5203,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5750 u60 60),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3047,(R Z6856 u108 108),Z3047,Z3047⟩⟩,⟨⟨Z505,Z4371,Z505,Z505⟩,⟨(R u29 Z1474 29),Z5335,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),Z6064,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3323,(R (R Z7021 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z895,Z4563,Z895,Z895⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5458,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u120 Z2671 120),(R Z6376 u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3533,Z7285,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,Z7620,(R u65 Z64 65)⟩,⟨Z1105,(R Z4826 u72 72),Z1105,Z1105⟩,⟨(R u103 Z2061 103),Z5633,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2970 u60 60),Z6676,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4198,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1330,Z5223,Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R Z5844 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6887,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z543 76),Z4419,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),Z5361,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R Z6126 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩,⟨⟨Z931,Z4675,Z931,Z931⟩,⟨Z1758,Z5498,Z1758,Z1758⟩,⟨Z2743,(R Z6424 u108 108),Z2743,Z2743⟩,⟨Z3595,(R Z7376 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z7718 u92 92),(R u65 Z115 65)⟩,⟨Z1160,(R Z4848 u72 72),Z1160,Z1160⟩,⟨Z2156,Z5666,Z2156,Z2156⟩,⟨Z2992,Z6725,Z2992,Z2992⟩⟩,⟨⟨(R u103 Z342 103),(R Z4243 u60 60),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1368,(R Z5255 u60 60),Z1368,Z1368⟩,⟨(R u45 Z2398 45),Z5956,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z6946,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4462,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5403,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),(R Z6192 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3430,Z7131,Z3430,Z3430⟩⟩,⟨⟨Z962,Z4730,Z962,Z962⟩,⟨Z1830,Z5522,Z1830,Z1830⟩,⟨Z2805,(R Z6512 u92 92),Z2805,Z2805⟩,⟨Z3674,(R Z7516 u92 92),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R Z7550 u108 108),(R u1 Z9 1)⟩,⟨Z1009,(R Z4789 u72 72),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5570,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2871 120),(R Z6567 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z181 76),(R Z3997 u72 72),(R Z7797 u108 108),(R u76 Z181 76)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z4891 u60 60) u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2212,Z5716,Z2212,Z2212⟩,⟨Z3032,Z6815,Z3032,Z3032⟩⟩,⟨⟨Z455,Z4319,Z455,Z455⟩,⟨Z1415,Z5302,Z1415,Z1415⟩,⟨(R u80 Z2481 80),Z6010,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3302,(R (R Z6991 u64 64) u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4527,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1583 93),Z5438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6288,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3501,(R Z7214 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R (R Z7587 u64 64) u92 92),(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),(R Z4811 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5597,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u113 Z2921 113),(R Z6643 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),(R Z4030 u72 72),(R Z7824 u108 108),(R u38 (R u14 Z256 14) 38)⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2304 45),(R Z5771 u60 60),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3051,(R Z6862 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z525,Z4381,Z525,Z525⟩,⟨(R u93 Z1484 93),Z5342,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z6076 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3328,(R Z7030 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z904,(R Z4579 u60 60),Z904,Z904⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5463,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2678,Z6384,Z2678,Z2678⟩,⟨Z3542,Z7312,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R (R Z7690 u92 92) u108 108),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),(R Z4832 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2083,(R Z5644 u60 60),Z2083,Z2083⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩,⟨⟨Z305,Z4206,Z305,Z305⟩,⟨Z1350,Z5230,Z1350,Z1350⟩,⟨(R u109 Z2326 109),(R Z5851 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6894 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z547 76),Z4426,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7099,Z3392,Z3392⟩⟩,⟨⟨Z936,Z4687,Z936,Z936⟩,⟨(R Z1762 u97 97),(R Z5506 u60 60),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u38 Z2754 38),Z6432,(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3615,(R Z7490 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R (R Z7726 u64 64) u92 92),(R u65 Z126 65)⟩,⟨Z1167,(R Z4854 u72 72),Z1167,Z1167⟩,⟨(R Z2161 u46 46),Z5671,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2997,Z6742,Z2997,Z2997⟩⟩,⟨⟨(R u103 Z346 103),Z4251,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5968,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,(R Z6952 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4470,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1535 93),Z5411,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),Z6212,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,(R Z7155 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z980,(R Z4770 u72 72),Z980,Z980⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R Z2813 u39 39),(R Z6524 u92 92),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3707,(R (R Z7521 u64 64) u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7555,(R u65 Z19 65)⟩,⟨(R u88 Z1016 88),(R (R Z4796 u60 60) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u38 Z1934 38),Z5575,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 Z2877 120),(R Z6604 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z194,(R Z4003 u72 72),(R Z7801 u108 108),Z194⟩,⟨Z1254,(R Z4896 u72 72),Z1254,Z1254⟩,⟨(R u99 Z2232 99),Z5737,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3037,(R (R Z6832 u92 92) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u14 Z476 14),Z4342,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5310 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2492 49),Z6024,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u120 Z3307 120),(R Z7000 u64 64),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4535,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5443,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6358 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3512,(R Z7238 u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R Z7596 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4815 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5603,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2942,(R (R Z6652 u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u38 Z263 38),(R Z4041 u72 72),(R (R Z7832 u64 64) u108 108),(R u38 Z263 38)⟩,⟨Z1310,Z5212,Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R Z5780 u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3089,(R (R Z6868 u64 64) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z533 u12 12),Z4398,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),Z5350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6084,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z7042 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z920,Z4651,Z920,Z920⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R u49 Z2694 49),(R Z6398 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3575,Z7318,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R Z7695 u92 92),Z87⟩,⟨(R u88 Z1124 88),(R Z4837 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z2116 109),Z5652,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2984,(R Z6700 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z317,Z4214,Z317,Z317⟩,⟨(R Z1355 u92 92),Z5237,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2361 109),(R Z5860 u60 60),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3180 u64 64),(R Z6906 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z555,Z4443,Z555,Z555⟩,⟨(R u29 Z1504 29),Z5375,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2550 113),Z6164,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,Z7105,Z3413,Z3413⟩⟩,⟨⟨Z944,Z4702,Z944,Z944⟩,⟨(R u99 Z1799 99),Z5511,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2769,(R Z6447 u64 64),Z2769,Z2769⟩,⟨Z3619,Z7495,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3919,Z7745,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1175 88),(R Z4861 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨Z3016,Z6796,Z3016,Z3016⟩⟩,⟨⟨Z360,Z4266,Z360,Z360⟩,⟨Z1383,Z5266,Z1383,Z1383⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5980,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,(R Z6958 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4487,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5418,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),Z6224,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3462,Z7165,Z3462,Z3462⟩⟩,⟨⟨Z986,(R Z4774 u72 72),Z986,Z986⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨(R u120 Z2818 120),(R (R Z6532 u64 64) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3716,Z7527,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7578 u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),(R Z4800 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u38 Z1943 38),Z5580,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6612,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4010 u72 72),Z7806,(R u1 Z207 1)⟩,⟨(R u29 Z1266 29),(R Z4903 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2244,Z5742,Z2244,Z2244⟩,⟨Z3043,(R Z6841 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z489 76),Z4362,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1469 29),Z5322,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2496 49),Z6048,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z7013,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5451 u60 60),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u120 Z2661 120),Z6364,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3524,Z7267,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7612 u108 108),(R u1 Z44 1)⟩,⟨Z1091,(R Z4821 u72 72),Z1091,Z1091⟩,⟨(R u38 Z2043 38),Z5612,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2964,Z6664,Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4047 u72 72),Z7844,(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1323,(R Z5219 u60 60),Z1323,Z1323⟩,⟨(R u109 Z2318 109),(R Z5787 u60 60),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6873 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4410 u60 60),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),Z5356,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6099 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3355,(R Z7084 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z926,(R Z4663 u60 60),Z926,Z926⟩,⟨(R u38 Z1730 38),Z5493,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2726 113),(R Z6407 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3586,Z7354,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7707 u92 92),(R u1 Z91 1)⟩,⟨(R u88 Z1137 88),(R Z4843 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2136,(R Z5660 u60 60),Z2136,Z2136⟩,⟨Z2988,(R Z6712 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R Z325 u39 39),Z4231,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1359 u92 92),Z5245,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2385 45),(R Z5867 u60 60),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3205,Z6911,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5380,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2554 113),Z6178,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3424,(R (R Z7121 u92 92) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z957,(R Z4722 u60 60),Z957,Z957⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5518 u60 60),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2778,(R Z6504 u92 92),Z2778,Z2778⟩,⟨Z3637,(R Z7500 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3951,(R Z7751 u108 108),(R Z162 u12 12)⟩,⟨Z1193,(R Z4866 u72 72),Z1193,Z1193⟩,⟨(R Z2185 u108 108),Z5701,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3022 u60 60),Z6803,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4294,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1406,Z5275,Z1406,Z1406⟩,⟨(R (R Z2456 u46 46) u64 64),Z5992,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3293,Z6965,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z756 80),(R Z4502 u60 60),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),Z5425,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2612 113),(R Z6250 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R Z7204 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z992,(R (R Z4781 u60 60) u72 72),Z992,Z992⟩,⟨(R u99 Z1850 99),Z5544,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u120 Z2822 120),Z6546,(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3725,Z7541,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7546 u108 108),(R u1 Z5 1)⟩,⟨Z1003,(R Z4786 u72 72),Z1003,Z1003⟩,⟨Z1863,Z5566,Z1863,Z1863⟩,⟨(R u103 Z2833 103),Z6560,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z167 u12 12),(R Z3990 u72 72),Z7761,(R Z167 u12 12)⟩,⟨(R u88 Z1232 88),(R Z4887 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2199,Z5712,Z2199,Z2199⟩,⟨Z3029,(R Z6811 u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z434 65),Z4311,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z5297,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2475,(R Z6004 u108 108),Z2475,Z2475⟩,⟨(R u120 Z3298 120),(R (R Z6985 u92 92) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4511,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6272,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3496,Z7210,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R Z7584 u92 92),(R u65 Z31 65)⟩,⟨(R u29 Z1050 29),(R Z4807 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5588,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u120 Z2887 120),(R Z6634 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z244,(R Z4026 u72 72),(R Z7818 u108 108),Z244⟩,⟨(R u93 Z1287 93),(R Z5205 u60 60),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5751 u60 60),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3048,Z6857,Z3048,Z3048⟩⟩,⟨⟨(R Z510 u78 78),Z4374,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),Z5339,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z6070,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z7022,Z3325,Z3325⟩⟩,⟨⟨Z896,Z4567,Z896,Z896⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5459,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u120 Z2672 120),Z6378,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3536,Z7307,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3850,(R Z7622 u64 64),(R u65 Z65 65)⟩,⟨Z1114,(R Z4827 u72 72),Z1114,Z1114⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5635 u60 60),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2973,Z6678,Z2973,Z2973⟩⟩,⟨⟨Z300,Z4199,Z300,Z300⟩,⟨Z1332,Z5225,Z1332,Z1332⟩,⟨(R u109 Z2323 109),Z5845,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6888,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z544 76),Z4422,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),Z5362,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R Z6128 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,(R Z7094 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z932,(R Z4682 u60 60),Z932,Z932⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z5500 u60 60),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u38 Z2751 38),Z6426,(R u38 Z2751 38),(R u38 Z2751 38)⟩,⟨Z3596,(R (R Z7382 u64 64) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7719 u92 92),(R u65 Z117 65)⟩,⟨Z1161,(R Z4849 u72 72),Z1161,Z1161⟩,⟨(R Z2157 u46 46),Z5667,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2993,Z6726,Z2993,Z2993⟩⟩,⟨⟨Z343,Z4246,Z343,Z343⟩,⟨Z1369,Z5256,Z1369,Z1369⟩,⟨(R u109 Z2409 109),Z5958,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),(R Z6948 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4463,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5405 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2574,Z6196,Z2574,Z2574⟩,⟨Z3451,(R Z7145 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z967,Z4731,Z967,Z967⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6514 u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3675,(R Z7517 u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R (R Z7551 u64 64) u108 108),(R u1 Z11 1)⟩,⟨(R Z1010 u24 24),(R Z4792 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5571,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6568 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u76 Z182 76),(R Z3998 u72 72),(R Z7798 u108 108),(R u76 Z182 76)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4892 u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z2215 u35 35),Z5733,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3033,(R Z6817 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1418,(R Z5304 u60 60),Z1418,Z1418⟩,⟨(R Z2482 u108 108),Z6012,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3303,Z6993,Z3303,Z3303⟩⟩,⟨⟨Z830,Z4530,Z830,Z830⟩,⟨(R u93 Z1590 93),(R Z5440 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6292 u64 64),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3503,(R Z7216 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3797,Z7589,(R u1 Z37 1)⟩,⟨Z1065,(R Z4812 u72 72),Z1065,Z1065⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5598,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u113 Z2927 113),(R Z6644 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4031 u72 72),(R Z7825 u108 108),(R u14 Z258 14)⟩,⟨Z1304,Z5209,Z1304,Z1304⟩,⟨(R u45 Z2306 45),Z5773,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3079,(R Z6863 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z529,Z4382,Z529,Z529⟩,⟨(R u93 Z1485 93),Z5345,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3331,(R Z7035 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5466,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,(R Z7313 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R Z7691 u92 92),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),(R Z4833 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,(R Z6688 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z306,Z4207,Z306,Z306⟩,⟨Z1351,(R Z5232 u60 60),Z1351,Z1351⟩,⟨(R u109 Z2328 109),(R Z5854 u60 60),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6895,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z4430,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R Z5370 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2531 49),Z6150,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,(R Z7100 u108 108),Z3393,Z3393⟩⟩,⟨⟨Z941,Z4690,Z941,Z941⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5507 u60 60),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2756 u56 56),Z6436,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3616,Z7491,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3885,(R Z7741 u108 108),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1169 u24 24),(R (R Z4856 u60 60) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨Z2998,(R Z6747 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R Z347 u72 72),Z4254,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨(R u109 Z2420 109),Z5974,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,Z6953,Z3258,Z3258⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4471,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1552 u78 78),(R Z5415 u60 60),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2579 49),Z6214,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R (R Z7157 u64 64) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z983,(R Z4771 u72 72),Z983,Z983⟩,⟨Z1835,Z5532,Z1835,Z1835⟩,⟨(R u120 Z2815 120),(R Z6528 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3708,Z7523,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨Z1018,(R Z4797 u72 72),Z1018,Z1018⟩,⟨(R u38 Z1936 38),Z5576,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6606,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4006 u72 72),(R (R Z7802 u64 64) u108 108),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z4897 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2235 99),Z5738,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3038,(R Z6833 u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z478 14),Z4350,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5311 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u49 Z2493 49),(R Z6028 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u120 Z3308 120),(R Z7009 u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4542 u60 60),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5444,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6359 u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3514,Z7249,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R Z7605 u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4816 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2027 103),(R Z5605 u60 60),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4042 u72 72),Z7833,(R u38 (R u14 Z265 14) 38)⟩,⟨Z1317,Z5215,Z1317,Z1317⟩,⟨(R u109 Z2315 109),Z5781,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u108 108),Z6869,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z534 u12 12),Z4401,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),Z5351,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,Z7054,Z3339,Z3339⟩⟩,⟨⟨Z922,Z4654,Z922,Z922⟩,⟨(R u38 Z1723 38),Z5489,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2708 113),(R Z6399 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3581,Z7322,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R (R Z7696 u64 64) u92 92),Z88⟩,⟨(R u88 Z1133 88),(R Z4838 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2121 109),Z5653,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,Z6704,Z2985,Z2985⟩⟩,⟨⟨Z321,Z4215,Z321,Z321⟩,⟨(R Z1356 u92 92),Z5240,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z5861 u60 60),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6907,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z557,Z4446,Z557,Z557⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R Z6166 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z7106 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z946,Z4703,Z946,Z946⟩,⟨(R u99 Z1800 99),Z5514,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u120 Z2771 120),(R Z6448 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3620,Z7496,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R Z7747 u64 64),Z141⟩,⟨(R u88 Z1179 88),(R Z4862 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2182,Z5697,Z2182,Z2182⟩,⟨Z3018,Z6798,Z3018,Z3018⟩⟩,⟨⟨Z366,Z4270,Z366,Z366⟩,⟨Z1386,Z5270,Z1386,Z1386⟩,⟨(R u109 Z2424 109),(R Z5986 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,(R Z6960 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4491,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z5419,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2603 113),Z6228,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z7174,Z3463,Z3463⟩⟩,⟨⟨Z988,(R Z4777 u72 72),Z988,Z988⟩,⟨(R u99 Z1845 99),(R Z5539 u60 60),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6540,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,⟨Z3718,Z7529,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7580 u92 92),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),(R Z4801 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5584 u60 60),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2883 120),(R Z6627 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4011 u72 72),(R Z7807 u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),Z5195,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2247,(R Z5744 u60 60),Z2247,Z2247⟩,⟨Z3044,Z6842,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z499 76),Z4363,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1470 29),(R Z5324 u60 60),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2497 49),Z6052,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,(R Z7015 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4550,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5453,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u120 Z2665 120),Z6370,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3525,(R Z7271 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7613 u108 108),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z4823 u60 60) u72 72),Z1095,Z1095⟩,⟨(R u38 Z2045 38),(R Z5614 u60 60),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,Z6668,Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4191,Z7846,(R (R Z296 u72 72) u102 102)⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z5788,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6876,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z539 76),Z4414,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),Z5357,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,(R Z6100 u64 64),Z2522,Z2522⟩,⟨Z3357,Z7085,Z3357,Z3357⟩⟩,⟨⟨Z927,Z4666,Z927,Z927⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨Z2731,(R Z6408 u92 92),Z2731,Z2731⟩,⟨Z3589,(R Z7361 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R (R Z7711 u64 64) u92 92),(R u1 Z99 1)⟩,⟨Z1140,(R Z4844 u72 72),Z1140,Z1140⟩,⟨Z2150,Z5661,Z2150,Z2150⟩,⟨Z2989,Z6718,Z2989,Z2989⟩⟩,⟨⟨(R Z326 u39 39),Z4234,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨(R u45 Z2386 45),Z5868,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3206,Z6914,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4451,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1509 29),Z5381,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z6180,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3425,(R Z7122 u92 92),Z3425,Z3425⟩⟩,⟨⟨Z958,(R Z4723 u60 60),Z958,Z958⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5519,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2785 u102 102),(R (R Z6506 u92 92) u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3639,(R Z7512 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3963 u60 60),(R Z7752 u108 108),(R Z163 u12 12)⟩,⟨Z1200,(R Z4867 u72 72),Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R Z5705 u60 60),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6805 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4302 u60 60),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1407 u92 92),Z5276,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5998,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3294,Z6966,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z757 80),(R Z4503 u60 60),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),Z5426,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6252 u92 92),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3488,Z7205,Z3488,Z3488⟩⟩,⟨⟨Z993,(R Z4782 u72 72),Z993,Z993⟩,⟨(R u99 Z1851 99),Z5545,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6548,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,⟨Z3726,Z7542,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7547 u108 108),(R u1 Z7 1)⟩,⟨Z1004,(R Z4787 u72 72),Z1004,Z1004⟩,⟨(R Z1870 u108 108),Z5567,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2868 120),Z6563,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z175 76),(R Z3991 u72 72),(R Z7762 u64 64),(R u76 Z175 76)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4888 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2210 u35 35),(R Z5714 u60 60),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3030,Z6812,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R Z5300 u60 60),Z1412,Z1412⟩,⟨(R u80 Z2476 80),Z6006,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u120 Z3299 120),(R Z6986 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4515,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z6274,Z2628,Z2628⟩,⟨Z3498,Z7211,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3793,(R Z7585 u92 92),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1051 29),(R Z4808 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5593,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u49 Z2895 49),(R Z6636 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z247,(R Z4027 u72 72),(R Z7820 u108 108),Z247⟩,⟨(R u93 Z1292 93),Z5206,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2302 45),Z5752,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3049,Z6858,Z3049,Z3049⟩⟩,⟨⟨Z512,Z4375,Z512,Z512⟩,⟨(R u29 Z1477 29),Z5340,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6072,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,(R Z7026 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z898,Z4570,Z898,Z898⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5461 u60 60),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u120 Z2673 120),Z6380,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3538,(R Z7309 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,Z7625,(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),(R Z4828 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5636,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2975,Z6680,Z2975,Z2975⟩⟩,⟨⟨Z302,Z4202,Z302,Z302⟩,⟨Z1341,Z5228,Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z5846,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6890 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z545 76),Z4423,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1498 93),Z5363,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),Z6132,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3386,(R Z7096 u92 92),Z3386,Z3386⟩⟩,⟨⟨Z933,(R Z4683 u60 60),Z933,Z933⟩,⟨(R (R Z1760 u97 97) u102 102),Z5501,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2752,Z6428,Z2752,Z2752⟩,⟨Z3613,Z7383,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3881,(R (R Z7722 u64 64) u92 92),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1164,(R Z4852 u72 72),Z1164,Z1164⟩,⟨(R Z2158 u46 46),(R Z5669 u60 60),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2994,Z6735,Z2994,Z2994⟩⟩,⟨⟨(R u103 Z344 103),Z4247,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1370,Z5257,Z1370,Z1370⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5960,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),Z6949,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5409 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R Z6208 u108 108),Z2575,Z2575⟩,⟨Z3452,Z7146,Z3452,Z3452⟩⟩,⟨⟨Z971,(R Z4768 u72 72),Z971,Z971⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6516 u92 92),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩,⟨Z3689,(R Z7519 u92 92),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7552,(R u1 Z16 1)⟩,⟨(R Z1011 u24 24),(R Z4793 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 Z1917 109),Z5572,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6602 u108 108),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z3999 u72 72),(R Z7799 u108 108),(R u76 Z187 76)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4893 u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u99 Z2229 99),(R Z5735 u60 60),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3034,(R Z6829 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u14 Z465 14),Z4326,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1424,Z5305,Z1424,Z1424⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u120 Z3304 120),(R Z6994 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5441,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2651 u56 56),Z6350,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3505,Z7217,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7591,(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R Z4813 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5601,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u113 Z2933 113),(R Z6648 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4038 u60 60) u72 72),(R (R Z7826 u64 64) u108 108),(R u14 Z261 14)⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5774,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3080,(R Z6864 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z530,Z4393,Z530,Z530⟩,⟨(R u93 Z1486 93),Z5347,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z6080,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3333,Z7039,Z3333,Z3333⟩⟩,⟨⟨Z907,Z4587,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5468,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2688 49),Z6388,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3566,Z7314,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R Z7692 u92 92),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),(R (R Z4835 u60 60) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2110 109),Z5646,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩,⟨⟨Z308,Z4210,Z308,Z308⟩,⟨Z1353,Z5233,Z1353,Z1353⟩,⟨(R u109 Z2356 109),Z5855,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,(R Z6900 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z550,Z4431,Z550,Z550⟩,⟨(R u29 Z1502 29),Z5371,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2532 49),Z6152,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,Z7101,Z3395,Z3395⟩⟩,⟨⟨Z942,Z4691,Z942,Z942⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5508,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u120 Z2762 120),Z6440,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3617,Z7493,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,Z7742,(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),(R Z4857 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2171,(R Z5690 u60 60),Z2171,Z2171⟩,⟨Z2999,Z6793,Z2999,Z2999⟩⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨Z1381,Z5263,Z1381,Z1381⟩,⟨(R u109 Z2421 109),Z5976,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,Z6954,Z3259,Z3259⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4474,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1553,(R Z5416 u60 60),Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z6216,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨Z984,(R Z4772 u72 72),Z984,Z984⟩,⟨Z1836,Z5535,Z1836,Z1836⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6530 u64 64) u92 92),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,⟨Z3710,(R Z7524 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7559,(R u65 Z21 65)⟩,⟨(R u88 Z1021 88),(R Z4798 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u38 Z1937 38),(R Z5578 u60 60),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2880 120),Z6608,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4007 u72 72),Z7803,(R u1 Z200 1)⟩,⟨(R u29 Z1260 29),(R (R Z4901 u60 60) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2238 u108 108),(R Z5740 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R (R Z6838 u64 64) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),Z4351,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5312,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u49 Z2494 49),Z6030,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u120 Z3310 120),Z7010,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4543 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z5447,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 Z2659 120),(R Z6360 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3519,(R Z7265 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,Z7606,(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4819 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨Z2952,Z6656,Z2952,Z2952⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4043 u72 72),Z7834,(R u38 (R u14 Z267 14) 38)⟩,⟨Z1321,Z5216,Z1321,Z1321⟩,⟨(R u109 Z2316 109),Z5782,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u92 92),Z6870,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z535 u12 12),Z4402,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1490 93),Z5352,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),Z6096,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,Z7055,Z3351,Z3351⟩⟩,⟨⟨Z923,Z4655,Z923,Z923⟩,⟨(R u38 Z1725 38),(R Z5491 u60 60),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2713 113),(R Z6400 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3582,Z7326,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R (R Z7705 u92 92) u108 108),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),(R Z4839 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2122 109),Z5656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2986,(R Z6708 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R Z323 u39 39),Z4226,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1357 u92 92),Z5242,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2382,Z5862,Z2382,Z2382⟩,⟨(R (R Z3182 u46 46) u64 64),Z6909,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z564,Z4447,Z564,Z564⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5377,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2552 113),(R Z6168 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3418,(R Z7118 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z953,Z4706,Z953,Z953⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5515,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u120 Z2773 120),(R Z6494 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3632,Z7498,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3931,(R Z7748 u108 108),Z147⟩,⟨(R u88 Z1180 88),(R Z4863 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2183 u108 108),(R Z5699 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3020 u60 60),Z6800,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4274,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1401,Z5272,Z1401,Z1401⟩,⟨Z2435,(R Z5988 u92 92),Z2435,Z2435⟩,⟨Z3291,Z6961,Z3291,Z3291⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4494,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5420,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6232 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3464,Z7178,Z3464,Z3464⟩⟩,⟨⟨Z989,(R Z4778 u72 72),Z989,Z989⟩,⟨(R u99 Z1847 99),Z5540,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 Z2820 120),(R Z6543 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3719,(R Z7539 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R (R Z7581 u92 92) u108 108),(R u65 Z26 65)⟩,⟨(R u88 Z1034 88),(R Z4802 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5585 u60 60),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6628 u64 64),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4022 u72 72),Z7810,(R u65 Z226 65)⟩,⟨Z1278,Z5197,Z1278,Z1278⟩,⟨Z2253,Z5745,Z2253,Z2253⟩,⟨Z3045,Z6843,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z500 76),Z4366,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1472 29),Z5329,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2499 49),(R Z6059 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,(R Z7016 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z883,Z4551,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5454,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2667 120),Z6372,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3527,(R Z7273 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R (R Z7617 u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z1101,(R Z4824 u72 72),Z1101,Z1101⟩,⟨Z2048,Z5615,Z2048,Z2048⟩,⟨(R Z2967 u60 60),(R Z6672 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4194,(R Z7848 u64 64),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1328,Z5221,Z1328,Z1328⟩,⟨(R u109 Z2320 109),Z5841,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6877 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z541 76),Z4415,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),Z5358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),Z6116,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩,⟨⟨Z929,Z4667,Z929,Z929⟩,⟨Z1752,(R Z5496 u60 60),Z1752,Z1752⟩,⟨Z2734,Z6412,Z2734,Z2734⟩,⟨Z3591,(R Z7370 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R (R Z7712 u92 92) u108 108),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z4846 u60 60) u72 72),Z1146,Z1146⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨Z2990,(R Z6720 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z340,Z4235,Z340,Z340⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R u45 Z2394 45),Z5935,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3207,Z6922,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4458 u60 60),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5397,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,(R Z7123 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z959,(R Z4726 u60 60),Z959,Z959⟩,⟨Z1818,Z5520,Z1818,Z1818⟩,⟨Z2787,(R (R Z6508 u92 92) u108 108),Z2787,Z2787⟩,⟨Z3641,(R Z7514 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,(R Z3982 u72 72),(R (R Z7753 u64 64) u108 108),Z164⟩,⟨(R u88 Z1228 88),(R Z4883 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2188 u108 108),Z5707,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3024 u60 60),(R Z6807 u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨(R Z1408 u92 92),Z5293,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6000,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u120 Z3295 120),(R Z6970 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 Z758 80),Z4506,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),(R Z5428 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),Z6256,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z7207,Z3489,Z3489⟩⟩,⟨⟨Z997,(R Z4783 u72 72),Z997,Z997⟩,⟨(R u99 Z1854 99),Z5546,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u103 Z2827 103),Z6550,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3729,Z7543,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30787 ok30787)
